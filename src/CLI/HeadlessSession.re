/* A small, process-scoped protocol for agents.  One invocation consumes an
 * NDJSON command stream while retaining the structural zipper between edits.
 * It deliberately reuses the public agent tool names and action parser. */
open Core;
open Util;

let field = (name, json) => API.Json.dot(name, json);

let string_field = (name, json) =>
  switch (field(name, json)) {
  | Some(`String(value)) => Some(value)
  | _ => None
  };

let int_field = (name, json) =>
  switch (field(name, json)) {
  | Some(`Int(value)) => Some(value)
  | _ => None
  };

/* Flush after every row: an interactive client (commands on stdin) reads
 * each reply before sending the next command, so a buffered stdout would
 * deadlock the pair. */
let emit = json => {
  Stdlib.print_endline(Yojson.Safe.to_string(json));
  Stdlib.flush(Stdlib.stdout);
};

let program_of = zipper =>
  Haz3lcore.Printer.of_zipper(
    ~holes=Haz3lcore.MarkerParse.default_implicit_hole,
    ~concave_holes=Haz3lcore.Token.concave_hole_marker,
    zipper,
  );

/* `open`: the name paths of let bindings whose right-hand side is an
 * empty hole, at any nesting the structural tools can address (a hole
 * in a nested let is reported as `outer/inner`, the path
 * update_definition resolves).  Computed from the HighLevelNodeMap —
 * the same binding tree CompositionGo resolves tool paths against —
 * never from the printed text. */
let open_let_holes = zipper => {
  Haz3lcore.(
    Language.(
      switch (
        HighLevelNodeMap.Public.build(
          zipper,
          CompositionGo.Public.mk_statics(zipper),
        )
      ) {
      | None => []
      | Some(node_map) =>
        let open_bindings =
          Util.Id.Map.fold(
            node_map,
            ~init=[],
            ~f=(~key as id, ~data as node: HighLevelNodeMap.node, acc) =>
            switch (node.info) {
            | Statics.Info.InfoExp({ user_term, _ }) =>
              switch (Exp.term_of(user_term)) {
              | Let(_, def, _) =>
                switch (Exp.term_of(def)) {
                | EmptyHole =>
                  let names =
                    List.map(node.path, ~f=id =>
                      switch (Util.Id.Map.find(node_map, id)) {
                      | Some(n) => n.name
                      | None => "?"
                      }
                    );
                  [(id, String.concat(~sep="/", names)), ...acc];
                | _ => acc
                }
              | _ => acc
              }
            | _ => acc
            }
          );
        /* Shadowed names need the resolver's occurrence form `base#k`
           (split_disambiguator, k from 1), numbered over ALL bindings of
           base in program order — open or not — or update_definition
           refuses the bare name as ambiguous.  Probe path_to_id_opt with
           `base#1`, `base#2`, ... so the numbering IS the resolver's. */
        let occurrence_ids = base => {
          let rec probe = k =>
            switch (
              HighLevelNodeMap.Public.path_to_id_opt(
                node_map,
                base ++ "#" ++ string_of_int(k),
              )
            ) {
            | Some(id) => [id, ...probe(k + 1)]
            | None => []
            };
          probe(1);
        };
        List.filter_map(open_bindings, ~f=((id, base)) =>
          switch (occurrence_ids(base)) {
          | [_] => Some(base)
          | ids =>
            List.findi(ids, ~f=(_, other) => Util.Id.equal(other, id))
            |> Option.map(~f=((k, _)) =>
                 base ++ "#" ++ string_of_int(k + 1)
               )
          }
        )
        |> List.sort(~compare=String.compare);
      }
    )
  );
};

/* `open_holes`: true iff the program has a structural hole — convex
 * grout (empty holes) or concave grout (operator holes) anywhere in
 * the zipped segment, or an explicit `?` hole tile, which FastParse
 * keeps as a tile (and MakeTerm maps to a hole) rather than grout.
 * Grout and the explicit tile are syntax, so hole markers inside string
 * literals or comments never count. */
let rec segment_has_explicit_hole = segment =>
  List.exists(segment, ~f=piece =>
    switch (piece) {
    | Haz3lcore.Piece.Tile(t) =>
      Haz3lcore.Tile.is_explicit_hole(t)
      || List.exists(t.children, ~f=segment_has_explicit_hole)
    | _ => false
    }
  );

let has_open_holes = zipper => {
  let segment = Haz3lcore.Zipper.unselect_and_zip(~erase_buffer=true, zipper);
  !List.is_empty(Haz3lcore.Segment.holes(segment))
  || segment_has_explicit_hole(segment);
};

/* Observations are bounded: an interactive session must keep answering even
 * when the program does not terminate.  Uses Hazel's own bound,
 * Evaluator.evaluate_and_limit (a trampoline step budget), as Grade.re and
 * GradeExercise.re do; the web worker's runaway backstop lands on the same
 * StepLimitExceeded constructor.  1M steps matches the grading bound;
 * a positive HAZEL_SESSION_STEP_LIMIT overrides it; anything else (zero,
 * negative, not a number) falls back to the default. */
let default_step_limit = 1000000;

let step_limit = () =>
  switch (Sys.getenv("HAZEL_SESSION_STEP_LIMIT")) {
  | Some(s) =>
    switch (int_of_string_opt(s)) {
    | Some(n) when n > 0 => n
    | _ => default_step_limit
    }
  | None => default_step_limit
  };

/* The marker the web UI shows for the same condition (EvalResult.re). */
let timeout_marker = "Evaluation timed out";

let bounded_value = term =>
  switch (
    Language.Evaluator.evaluate_and_limit(
      ~step_limit=step_limit(),
      ~env=Language.Builtins.env_init,
      Run.elaborate(term),
    )
  ) {
  | StepLimitExceeded => timeout_marker
  | LimitedCompleted((value, _)) => Print.print(value)
  };

/* Every hole Hazel's statics sees, in printed (row, column) order, with
 * the expected type and the user-bound variables in scope.  Ids are not
 * reported: they are regenerated on every reparse, so a replay in another
 * process would not reproduce them.  The ordinal at a revision is the
 * address; the revision check refuses it once the program has changed. */
let holes_of = zipper => {
  open Language;
  let info_map = Haz3lcore.CompositionGo.Public.mk_statics(zipper);
  let segment = Haz3lcore.Zipper.unselect_and_zip(~erase_buffer=true, zipper);
  let measured =
    Haz3lcore.Measured.of_segment(
      segment,
      Haz3lcore.ProjectorCore.Shape.Map.empty,
      Util.Id.Map.empty,
    );
  let user_bound = (entry_id: Util.Id.t) =>
    Option.is_some(Util.Id.Map.find(info_map, entry_id));
  /* Innermost binding first in ctx.entries; keep only that one per name
   * (shadowed bindings are not in scope), then list outermost first. */
  let scope = (ctx: Ctx.t) =>
    List.filter_map(ctx.entries, ~f=entry =>
      switch (entry) {
      | Ctx.VarEntry({ name, id, typ, _ }) when user_bound(id) =>
        Some((name, typ))
      | _ => None
      }
    )
    |> List.fold(~init=[], ~f=(kept, (name, typ)) =>
         List.Assoc.mem(kept, ~equal=String.equal, name)
           ? kept : kept @ [(name, typ)]
       )
    |> List.rev
    |> List.map(~f=((name, typ)) =>
         `Assoc([
           ("name", `String(name)),
           ("type", `String(Typ.pretty_print(typ))),
         ])
       );
  let holes =
    Util.Id.Map.to_alist(info_map)
    |> List.filter_map(~f=((key, info)) => {
         let id = Info.id_of(info);
         if (!Util.Id.equal(key, id)) {
           None;
         } else {
           let found =
             switch (info) {
             | Info.InfoExp({ user_term, ana, ctx, _ }) =>
               switch (Exp.term_of(user_term)) {
               | EmptyHole =>
                 Some(("expression", Some(Typ.pretty_print(ana)), ctx))
               | _ => None
               }
             | Info.InfoPat({ user_term, ana, ctx, _ }) =>
               switch (Pat.term_of(user_term)) {
               | EmptyHole =>
                 Some(("pattern", Some(Typ.pretty_print(ana)), ctx))
               | _ => None
               }
             | Info.InfoTyp({ user_term, ctx, _ }) =>
               switch (Typ.term_of(user_term)) {
               | Unknown(Hole(EmptyHole)) => Some(("type", None, ctx))
               | _ => None
               }
             | _ => None
             };
           switch (found, Haz3lcore.Measured.find_by_id(id, measured)) {
           | (Some((sort, expected, ctx)), Some({ origin, _ })) =>
             Some((
               (origin.row, origin.col),
               sort,
               expected,
               scope(ctx),
               id,
             ))
           | _ => None
           };
         };
       })
    |> List.sort(~compare=((a, _, _, _, _), (b, _, _, _, _)) =>
         Tuple2.compare(~cmp1=Int.compare, ~cmp2=Int.compare, a, b)
       );
  holes;
};

let hole_infos = zipper =>
  List.mapi(
    holes_of(zipper),
    ~f=(ordinal, ((row, col), sort, expected, scope, _id)) =>
    `Assoc([
      ("ordinal", `Int(ordinal)),
      ("sort", `String(sort)),
      ("line", `Int(row + 1)),
      ("column", `Int(col + 1)),
      (
        "expected",
        switch (expected) {
        | Some(ty) => `String(ty)
        | None => `Null
        },
      ),
      ("scope", `List(scope)),
    ])
  );

let observation = (~revision, ~status, zipper) => {
  let program = program_of(zipper);
  let open_names = open_let_holes(zipper);
  let term = Haz3lcore.MakeTerm.from_zip_for_sem(zipper, ~root=Exp).term;
  let value = bounded_value(term);
  `Assoc([
    ("status", `String(status)),
    ("revision", `Int(revision)),
    ("program", `String(program)),
    ("value", `String(value)),
    ("open", `List(List.map(open_names, ~f=name => `String(name)))),
    ("holes", `List(hole_infos(zipper))),
    ("open_holes", `Bool(has_open_holes(zipper))),
  ]);
};

let refusal = (~revision, ~code, ~message) =>
  `Assoc([
    ("status", `String("refused")),
    ("revision", `Int(revision)),
    ("code", `String(code)),
    ("message", `String(message)),
  ]);

let tool = (~name, ~args, ~effect, ~example) =>
  `Assoc([
    ("name", `String(name)),
    ("args", `List(List.map(args, ~f=arg => `String(arg)))),
    ("effect", `String(effect)),
    ("example", `String(example)),
  ]);

/* Keep this catalog deliberately smaller than CompositionUtils.Public.tools:
 * apply_tool accepts structural editor actions only.  The descriptions record
 * the named-let behavior that otherwise has to be learned by destructive
 * experiments. */
let tool_catalog = revision =>
  `Assoc([
    ("status", `String("tools")),
    ("revision", `Int(revision)),
    (
      "path_semantics",
      `String(
        "A path may be a named let binding. update_definition replaces that binding's right-hand-side expression; update_body replaces its continuation after `in`. Use update_definition to fill `let hole_id = ¿ in ...`.",
      ),
    ),
    (
      "tools",
      `List([
        tool(
          ~name="fill_hole",
          ~args=["hole", "code"],
          ~effect=
            "Fill any hole by its ordinal in the observation's `holes` list (expression, pattern or type; nested or unnamed). The ordinal is valid only at the revision it was observed at. New holes and type errors in the code are allowed; code that is not a whole term is refused with incomplete_fill.",
          ~example=
            "{\"op\":\"step\",\"expected_revision\":0,\"tool\":\"fill_hole\",\"args\":{\"hole\":1,\"code\":\"x + 1\"}}",
        ),
        tool(
          ~name="update_definition",
          ~args=["path", "code"],
          ~effect=
            "Replace a named binding's definition/RHS; this is the supported way to fill a named let-hole.",
          ~example=
            "{\"op\":\"step\",\"expected_revision\":\"next\",\"tool\":\"update_definition\",\"args\":{\"path\":\"r2_certificate\",\"code\":\"\\\"cert-id\\\"\"}}",
        ),
        tool(
          ~name="update_body",
          ~args=["path", "code"],
          ~effect=
            "Replace the continuation/body after the named binding; it does not fill that binding's RHS hole.",
          ~example=
            "{\"op\":\"step\",\"expected_revision\":0,\"tool\":\"update_body\",\"args\":{\"path\":\"binding_name\",\"code\":\"result\"}}",
        ),
        tool(
          ~name="update_pattern",
          ~args=["path", "code"],
          ~effect="Replace a structural pattern.",
          ~example="step with path and code",
        ),
        tool(
          ~name="update_binding_clause",
          ~args=["path", "code"],
          ~effect="Replace a complete binding clause.",
          ~example="step with path and code",
        ),
        tool(
          ~name="insert_before",
          ~args=["path", "code"],
          ~effect="Insert code before the binding at a path.",
          ~example="step with path and code",
        ),
        tool(
          ~name="insert_after",
          ~args=["path", "code"],
          ~effect="Insert code after the binding at a path.",
          ~example="step with path and code",
        ),
        tool(
          ~name="delete_body",
          ~args=["path"],
          ~effect="Delete a structural body.",
          ~example="step with path",
        ),
        tool(
          ~name="delete_binding_clause",
          ~args=["path"],
          ~effect="Delete a complete binding clause.",
          ~example="step with path",
        ),
      ]),
    ),
  ]);

/* Fill the ordinal-th hole (in `holes` order) with code: move the caret to
 * that hole with Hazel's own TileId goal, then paste, as a user would.
 * Hazel keeps incomplete and ill-typed programs, so a fill may leave new
 * holes or type errors; those are reported in the observation.  A fill
 * whose code is not a whole term (an unmatched delimiter or a stray `in`)
 * would reshape the program around the hole instead, so it is refused. */
let rec incomplete_tiles = (segment: Haz3lcore.Segment.t) =>
  List.fold(segment, ~init=0, ~f=(n, piece) =>
    switch (piece) {
    | Haz3lcore.Piece.Tile(t) =>
      n
      + (Haz3lcore.Tile.is_complete(t) ? 0 : 1)
      + List.sum((module Int), t.children, ~f=incomplete_tiles)
    | _ => n
    }
  );

let incomplete_tiles_of = zipper =>
  incomplete_tiles(
    Haz3lcore.Zipper.unselect_and_zip(~erase_buffer=true, zipper),
  );

let perform = (zipper, action: Haz3lcore.Action.t) => {
  let settings = Language.CoreSettings.on;
  let term = Haz3lcore.MakeTerm.from_zip_for_sem(zipper, ~root=Exp).term;
  let statics =
    Haz3lcore.CachedStatics.init_from_term(
      ~settings,
      ~is_dynamic_term=true,
      term,
    );
  Haz3lcore.Perform.go(
    ~settings,
    ~statics,
    ~syntax=Haz3lcore.CachedSyntax.init(zipper),
    ~root=Exp,
    action,
    {
      zipper,
      col_target: None,
    },
  );
};

let fill_hole = (~revision, ~args, zipper) => {
  let ordinal = int_field("hole", args);
  let code = string_field("code", args);
  switch (ordinal, code) {
  | (Some(k), Some(code)) =>
    switch (List.nth(holes_of(zipper), k)) {
    | None =>
      `Refused(
        refusal(
          ~revision,
          ~code="no_such_hole",
          ~message="no hole with that ordinal at this revision",
        ),
      )
    | Some((_, _, _, _, id)) =>
      switch (perform(zipper, Move(Goal(TileId(id))))) {
      | Error(_) =>
        `Refused(
          refusal(
            ~revision,
            ~code="edit_rejected",
            ~message="Hazel could not move to that hole",
          ),
        )
      | Ok(at_hole) =>
        switch (perform(at_hole, Paste(code))) {
        | Ok(next)
            when incomplete_tiles_of(next) > incomplete_tiles_of(zipper) =>
          `Refused(
            refusal(
              ~revision,
              ~code="incomplete_fill",
              ~message=
                "the code is not a whole term (unmatched delimiter or keyword)",
            ),
          )
        | Ok(next) => `Accepted(next)
        | Error(_) =>
          `Refused(
            refusal(
              ~revision,
              ~code="edit_rejected",
              ~message="Hazel rejected the code for that hole",
            ),
          )
        }
      }
    }
  | _ =>
    `Refused(
      refusal(
        ~revision,
        ~code="invalid_tool_call",
        ~message="fill_hole requires args {hole: int, code: string}",
      ),
    )
  };
};

let apply_tool = (~revision, ~tool, ~args, zipper) => {
  Haz3lcore.CompositionUtils.(
    Haz3lcore.CompositionActions.(
      switch (Public.action_of(~tool_name=tool, ~args)) {
      | Action(EditorAction(structural)) =>
        let info_map = Haz3lcore.CompositionGo.Public.mk_statics(zipper);
        let syntax =
          Haz3lcore.CachedSyntax.mk(
            zipper,
            ~info_map,
            ~dyn_map=Language.Id.Map.empty,
          );
        switch (
          Haz3lcore.CompositionGo.Public.go(~syntax, ~z=zipper, ~a=structural)
        ) {
        | Ok(next) => `Accepted(next)
        | Error(_) =>
          `Refused(
            refusal(
              ~revision,
              ~code="edit_rejected",
              ~message="Hazel rejected the structural edit",
            ),
          )
        };
      | Action(InsertAtProgramBoundary(_, _)) =>
        /* CompositionUtils maps a missing path to this action, whose only
           implementation lives in the web agent handler (caret to the
           program boundary, then paste); CompositionGo — the headless
           path — has no boundary insertion.  Refuse it explicitly instead
           of falling into unsupported_action. */
        `Refused(
          refusal(
            ~revision,
            ~code="invalid_tool_call",
            ~message=
              "insert_before and insert_after require a `path` (a binding's name path); the headless session has no program-boundary insertion",
          ),
        )
      | Failure(message) =>
        `Refused(refusal(~revision, ~code="invalid_tool_call", ~message))
      | _ =>
        `Refused(
          refusal(
            ~revision,
            ~code="unsupported_action",
            ~message=
              "The headless session currently accepts structural editor tools only",
          ),
        )
      }
    )
  );
};

let process_command_line = ((revision, zipper), line) =>
  try({
    let command = Yojson.Safe.from_string(line);
    switch (string_field("op", command)) {
    | Some("observe") =>
      emit(observation(~revision, ~status="observed", zipper));
      (revision, zipper);
    | Some("look") =>
      emit(observation(~revision, ~status="looked", zipper));
      (revision, zipper);
    | Some("snapshot") =>
      emit(observation(~revision, ~status="snapshot", zipper));
      (revision, zipper);
    | Some("tools")
    | Some("help") =>
      emit(tool_catalog(revision));
      (revision, zipper);
    | Some("step") =>
      let expected = field("expected_revision", command);
      switch (expected) {
      | Some(`Int(value)) when value != revision =>
        emit(
          refusal(
            ~revision,
            ~code="revision_conflict",
            ~message="expected_revision does not match the live session",
          ),
        );
        (revision, zipper);
      | Some(`String("next"))
      | Some(`Int(_)) =>
        switch (string_field("tool", command), field("args", command)) {
        | (Some(tool), Some(args)) =>
          switch (
            String.equal(tool, "fill_hole")
              ? fill_hole(~revision, ~args, zipper)
              : apply_tool(~revision, ~tool, ~args, zipper)
          ) {
          | `Accepted(next) =>
            let next_revision = revision + 1;
            emit(
              observation(~revision=next_revision, ~status="accepted", next),
            );
            (next_revision, next);
          | `Refused(json) =>
            emit(json);
            (revision, zipper);
          }
        | _ =>
          emit(
            refusal(
              ~revision,
              ~code="invalid_command",
              ~message="step requires tool and args",
            ),
          );
          (revision, zipper);
        }
      | None =>
        emit(
          refusal(
            ~revision,
            ~code="invalid_command",
            ~message=
              "step requires expected_revision (an integer or \"next\")",
          ),
        );
        (revision, zipper);
      | Some(_) =>
        emit(
          refusal(
            ~revision,
            ~code="invalid_command",
            ~message="expected_revision must be an integer or \"next\"",
          ),
        );
        (revision, zipper);
      };
    | _ =>
      emit(
        refusal(
          ~revision,
          ~code="invalid_command",
          ~message="op must be look, observe, snapshot, tools, help, or step",
        ),
      );
      (revision, zipper);
    };
  }) {
  | _ =>
    emit(
      refusal(
        ~revision,
        ~code="invalid_json",
        ~message="Could not decode command",
      ),
    );
    (revision, zipper);
  };

let run = (source_path, commands_path) => {
  let source =
    String.equal(source_path, "-")
      ? In_channel.input_all(In_channel.stdin)
      : In_channel.read_all(source_path);
  switch (
    Haz3lcore.PersistentZipper.parse_text(
      ~source=source_path,
      ~root=Exp,
      source,
    )
  ) {
  | None =>
    emit(
      refusal(
        ~revision=0,
        ~code="parse_error",
        ~message="Could not parse the initial Hazel program",
      ),
    )
  | Some(initial) =>
    /* One command line at a time, for both stdin and a commands file: read
       a line, write its JSON reply (emit flushes), read the next, until
       EOF.  An editor can therefore keep one session open and converse. */
    let commands_in =
      String.equal(commands_path, "-")
        ? In_channel.stdin : In_channel.create(commands_path);
    let rec loop = state =>
      switch (In_channel.input_line(commands_in)) {
      | None => ()
      | Some(line) =>
        if (String.is_empty(String.strip(line))) {
          loop(state);
        } else {
          loop(process_command_line(state, line));
        }
      };
    loop((0, initial));
  };
};
