"""Regression tests for hook defects found in the field on 2026-12-26.

In a large folder holding many unrelated projects the hook reported untouched
files as changed on every tool call, wrote contracts for them, read files that
commonly hold credentials, and failed on edits outside the project.
"""
import json
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts
from ap.core import Project
from ap.frontends import adapters


def event(root, kind, tool="Bash", **data):
    return dict(hook_event_name=kind, cwd=str(root), session_id="s", tool_name=tool, tool_input=data)


class HookScope(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name).resolve() / "proj"
        self.root.mkdir()
        self.home = Path(self.tmp.name).resolve() / "home"
        self.env = patch.dict(os.environ, {"ANYPROOF_HOME": str(self.home)})
        self.env.start()
        self.db = Project(str(self.root), adapters())

    def tearDown(self):
        self.env.stop()
        self.tmp.cleanup()

    def test_unhashed_entries_compare_by_size_and_time_only(self):
        old = [10, 111, 222, 333]
        self.assertTrue(automatic.same_content(old, [10, 111, 999, 444, "h"]))
        self.assertTrue(automatic.same_content([10, 111, 222, 333, "h"], [10, 111, 5, 6]))
        self.assertFalse(automatic.same_content(old, [11, 111, 222, 333]))
        self.assertFalse(automatic.same_content(old, [10, 112, 222, 333]))
        self.assertFalse(automatic.same_content([10, 1, 2, 3, "a"], [10, 1, 2, 3, "b"]))
        self.assertTrue(automatic.same_content([10, 1, 2, 3, "a"], [10, 9, 9, 9, "a"]))

    def test_budget_carry_over_reports_nothing(self):
        for i in range(6):
            (self.root / ("f%d.py" % i)).write_text("def f():\n    return %d\n" % i + "#" * 400)
        deadline = time.monotonic() + 10
        with patch.object(automatic, "snapshot", wraps=automatic.snapshot) as snap:
            first = {}
            budget = [700]
            for p in sorted(self.root.iterdir()):
                first[p.name] = automatic.snapshot(p, None, budget)
            self.assertTrue(any(len(v) == 4 for v in first.values()))
            self.assertTrue(any(len(v) == 5 for v in first.values()))
            del snap
        second = automatic.scan(self.db, deadline, first)
        self.assertEqual([n for n in first if not automatic.same_content(first[n], second[n])], [])

    def test_untouched_files_are_never_reported(self):
        (self.root / "a.py").write_text("def f(x: int) -> int:\n    return x\n")
        (self.root / "README.md").write_text("hello\n")
        automatic.handle(self.db, event(self.root, "SessionStart"))
        for _ in range(3):
            self.assertIsNone(automatic.handle(self.db, event(self.root, "PostToolUse", command="ls")))
        self.assertFalse((self.root / ".anyproof" / "contracts").exists())

    def test_folder_of_projects_is_not_scanned(self):
        for name in ("one", "two", "three"):
            (self.root / name / ".git").mkdir(parents=True)
            (self.root / name / "m.py").write_text("def f():\n    return 1\n")
        self.assertTrue(automatic.container(self.root))
        self.assertEqual(automatic.scan(self.db, time.monotonic() + 10), {})
        automatic.handle(self.db, event(self.root, "SessionStart"))
        (self.root / "one" / "m.py").write_text("def f():\n    return 2\n")
        self.assertIsNone(automatic.handle(self.db, event(self.root, "PostToolUse", command="x")))
        self.assertFalse((self.root / ".anyproof" / "contracts").exists())
        (self.root / ".git").mkdir()
        self.assertFalse(automatic.container(self.root))

    def test_credential_files_are_never_opened(self):
        for name in (".env", ".env.local", ".env.example", "id_rsa", "server.pem", "credentials.json"):
            (self.root / name).write_text("SECRET=1\n")
            self.assertFalse(automatic.eligible(name), name)
        (self.root / "ok.py").write_text("x = 1\n")
        seen = automatic.scan(self.db, time.monotonic() + 10)
        self.assertEqual(sorted(seen), ["ok.py"])

    def test_configuration_files_are_not_program_units(self):
        for name in ("Dockerfile", "backend/Dockerfile", ".env.example", "chat_template.jinja",
                     "app.conf", "settings.yaml", "README.md", "Dockerfile.dev"):
            self.assertEqual(contracts.role(name), "data", name)
        for name in ("a.py", "src/lib.rs", "Main.java", "x.c", "run.sh", "Makefile"):
            self.assertEqual(contracts.role(name), "code", name)

    def test_edit_outside_the_project_is_ignored(self):
        outside = Path(self.tmp.name).resolve() / "elsewhere.py"
        outside.write_text("def f():\n    return 1\n")
        automatic.handle(self.db, event(self.root, "SessionStart"))
        self.assertIsNone(automatic.handle(self.db, event(self.root, "PostToolUse", "Write", file_path=str(outside))))

    def test_scan_timeout_does_not_fail_the_tool_call(self):
        (self.root / "a.py").write_text("x = 1\n")
        automatic.handle(self.db, event(self.root, "SessionStart"))
        with patch.object(automatic, "scan", side_effect=TimeoutError("slow")):
            self.assertIsNone(automatic.handle(self.db, event(self.root, "PostToolUse", command="x")))

    def test_a_real_edit_is_still_reported(self):
        automatic.handle(self.db, event(self.root, "SessionStart"))
        (self.root / "a.py").write_text("def f(x: int) -> int:\n    return x + 1\n")
        out = automatic.handle(self.db, event(self.root, "PostToolUse", "Write", file_path="a.py"))
        self.assertIn("a.py", json.dumps(out))
        (self.root / "b.py").write_text("def g(x: int) -> int:\n    return x\n")
        out = automatic.handle(self.db, event(self.root, "PostToolUse", command="touch"))
        self.assertIn("b.py", json.dumps(out))


if __name__ == "__main__":
    unittest.main()
