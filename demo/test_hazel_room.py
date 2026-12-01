import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).with_name("hazel_room.py")


class HazelRoomTest(unittest.TestCase):
    def run_tool(self, *args, ok=True):
        result = subprocess.run([sys.executable, str(TOOL), *map(str, args)],
                                capture_output=True, text=True)
        if ok and result.returncode:
            self.fail(result.stderr)
        return result

    def test_generate_fill_validate_and_index(self):
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            room = root / "room-one"
            self.run_tool("new", room, "--id", "room-one", "--anchor", "cap-K11",
                          "--source", "fixture", "--hole", "decision:choice_made")
            program = (room / "room.hz").read_text()
            self.assertIn("let choice_made = ¿", program)
            self.assertIn("let choice_made_evidence = ¿", program)
            self.assertNotIn("_state = fun", program)

            evidence = root / "decision.md"
            evidence.write_text("decided\n")
            self.run_tool("fill", room, "choice_made", "true",
                          "--evidence", "path:" + str(evidence),
                          "--by", "test-seat", "--job", "job-1")
            ops = [json.loads(x) for x in (room / "ops.ndjson").read_text().splitlines()]
            self.assertEqual("next", ops[1]["expected_revision"])
            self.assertEqual("choice_made_evidence", ops[2]["args"]["path"])
            fill = json.loads((room / "fills.jsonl").read_text())
            self.assertEqual("test-seat", fill["by"])
            self.assertEqual("job-1", fill["job"])
            self.assertEqual(0, self.run_tool("check-evidence", room).returncode)

            write = {"schema": "hazel-room-status-v1", "state": "partly-filled"}
            (room / "status.json").write_text(json.dumps(write))
            legacy = root / "legacy-room"
            legacy.mkdir()
            (legacy / "manifest.json").write_text(json.dumps({
                "schema": "hazel-literature-closure-room-v1", "id": "legacy-room",
                "page_anchor": "wm-limit-fixture"
            }))
            self.run_tool("index", root)
            index = json.loads((root / "rooms.json").read_text())
            self.assertEqual("hazel-room-index-v1", index["schema"])
            by_id = {room["id"]: room for room in index["rooms"]}
            self.assertEqual("partly-filled", by_id["room-one"]["status"]["state"])
            self.assertEqual("hazel-literature-closure-room-v1", by_id["legacy-room"]["manifest_schema"])

    def test_refuses_uncheckable_evidence(self):
        with tempfile.TemporaryDirectory() as raw:
            room = Path(raw) / "room-two"
            self.run_tool("new", room, "--id", "room-two", "--anchor", "cap-K11",
                          "--source", "fixture", "--hole", "decision:choice_made")
            result = self.run_tool("fill", room, "choice_made", "true",
                                   "--evidence", "~/decision.md", ok=False)
            self.assertEqual(2, result.returncode)
            self.assertIn("path:, certificate:, or git:", result.stderr)


if __name__ == "__main__":
    unittest.main()
