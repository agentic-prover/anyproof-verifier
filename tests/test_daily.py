import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, daily
from ap.core import Project
from ap.frontends import adapters


class DailyTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Project(temp.name, adapters())
        self.file = self.db.root / "price.py"
        self.file.write_text("def price(x: int) -> int:\n    return x + 1\n")

    def cli(self, *args):
        return subprocess.run([sys.executable, "-I", str(ROOT / "anyproof.py"), *args],
                              cwd=self.db.root, text=True, capture_output=True, timeout=15)

    def test_demo(self):
        result = self.cli("demo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("$50.00 the customer pays $4.99", result.stdout)
        self.assertIn("Z3 proved", result.stdout)
        self.assertEqual(list(self.db.root.iterdir()), [self.file])

    def test_empty_and_explicit(self):
        self.assertEqual(self.cli("status").returncode, 2)
        r = self.cli("status", "--json", "price.py")
        self.assertEqual(json.loads(r.stdout)["items"][0]["state"], "unspecified")
        self.assertFalse(self.db.store.exists())

    def test_evidence(self):
        c, _ = contracts.refresh(self.db, "price.py")
        u = c["units"]["price"]
        cl = contracts.add(u, "ensures", "result == arg0 + 1", "agent")
        for status, code in [("refuted", 3), ("tests_passed", 0), ("proved", 0)]:
            contracts.attach(u, cl, status, "fixture")
            contracts.store(self.db, c)
            rows = daily.review(self.db, [])
            self.assertEqual(daily.verdict(rows), code)
            self.assertEqual(rows[0]["clauses"][0]["evidence"], status + " by fixture")
        cl["origin"] = "name heuristic; confirm intent"
        contracts.store(self.db, c)
        self.assertEqual(daily.review(self.db, [])[0]["state"], "inferred")
        record = contracts.file_for(self.db, "price.py")
        before = record.read_bytes()
        self.file.write_text("def price(x: int) -> int:\n    return x - 1\n")
        self.assertEqual(daily.review(self.db, [])[0]["state"], "stale")
        self.file.write_text("def unrelated(): return 2\n")
        self.assertIn("removed", [r["state"] for r in daily.review(self.db, [])])
        self.file.unlink()
        self.assertEqual(daily.review(self.db, [])[0]["state"], "error")
        self.assertEqual(record.read_bytes(), before)

    def test_unreadable_contract(self):
        folder = contracts.folder(self.db)
        folder.mkdir(parents=True)
        (folder / "bad.json").write_text("{")
        self.assertEqual(daily.review(self.db, [])[0]["state"], "error")

    def test_no_execution(self):
        self.file.write_text("open('secret', 'w').close()\n")
        self.assertEqual(self.cli("status", "price.py").returncode, 2)
        self.assertFalse((self.db.root / "secret").exists())

    def test_no_false_green(self):
        for state in ["inferred", "removed", "waived", "review", "stale", "unknown"]:
            self.assertEqual(daily.verdict([{"state": state}]), 2)
        self.assertEqual(daily.verdict([{"state": "error"}, {"state": "failing"}]), 3)

    def test_confirmation_requires_exact_current_rule(self):
        c, _ = contracts.refresh(self.db, "price.py")
        unit = c["units"]["price"]
        rule = "result == arg0 + 1"
        cl = contracts.add(unit, "ensures", rule, "name heuristic; confirm intent")
        contracts.attach(unit, cl, "proved", "fixture")
        contracts.store(self.db, c)
        self.assertEqual(self.cli("confirm", "price.py", "price", "different").returncode, 2)
        self.assertIn("anyproof confirm", self.cli("status").stdout)
        self.assertEqual(self.cli("confirm", "price.py", "price", rule).returncode, 0)
        self.assertEqual(self.cli("status").returncode, 0)
        fresh = contracts.load(self.db, "price.py")["units"]["price"]["clauses"][0]
        self.assertEqual(fresh["evidence"], cl["evidence"])
        self.assertEqual(self.cli("confirm", "price.py", "price", rule).returncode, 2)

    def test_codex_adapter(self):
        import os
        import shlex
        cfg = subprocess.check_output([sys.executable, "-I", str(ROOT / "codex_hook.py"), "--config"])
        hooks = json.loads(cfg)["hooks"]
        self.assertEqual(set(hooks), {"SessionStart", "UserPromptSubmit", "PostToolUse", "Stop"})
        def fire(event):
            data = dict(session_id="daily", cwd=str(self.db.root), hook_event_name=event,
                        tool_name="apply_patch", stop_hook_active=False)
            command = shlex.split(hooks[event][0]["hooks"][0]["command"])
            command[0] = sys.executable
            return subprocess.check_output(command, input=json.dumps(data), text=True,
                env=dict(os.environ, ANYPROOF_HOME=str(self.db.root / ".cache")))
        self.assertIn("AnyProof", fire("SessionStart"))
        fire("UserPromptSubmit")
        (self.db.root / "counter.py").write_text("def increment(x: int) -> int:\n    return x + 1\n")
        self.assertIn("proved", fire("PostToolUse"))
        # the hook reports what it proved; it does not write an inferred rule into the contract store
        self.assertEqual(daily.review(self.db, ["counter.py"])[0]["state"], "unspecified")
        (self.db.root / "counter.py").write_text(
            "# ensures: result > x\ndef increment(x: int) -> int:\n    return x - 1\n")
        said = fire("PostToolUse")
        self.assertIn("FAILS (input reproduced)", said)
        self.assertIn("result > x", said)
        fire("Stop")
