"""Offer a read-only certificate route before suggesting new native recipes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, kernel, planner
from ap.core import Project
from ap.frontends import adapters


class SourcePlanTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.name = "span.cpp"
        self.claim = "0 <= result <= size"
        self.rules = ["0 <= front", "0 <= back", "front + back <= size"]
        (self.root / self.name).write_text("int span_count(int size,int front,int back){return size-front-back;}")
        contracts.refresh(self.db, self.name)
        contracts.specify(self.db, self.name, "span_count", requires=self.rules, ensures=[self.claim])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_source_plan(self):
        path = contracts.file_for(self.db, self.name)
        before = path.read_bytes()
        with patch.object(kernel, "check_lean_module", side_effect=AssertionError("plan ran a proof")):
            p = planner.plan(self.db, self.name, "span_count", self.claim)
        self.assertEqual(p["status"], "pending")
        self.assertFalse(p["requires_execution"])
        self.assertNotIn("recipe_template", p)
        self.assertEqual(p["certify_args"], dict(path=self.name, symbol="span_count",
                                                claim=self.claim, requires=self.rules))
        proc = subprocess.run([sys.executable, "-I", str(ROOT / "anyproof.py"), "auto", self.name,
                               "span_count", "--claim", self.claim, "--expect-plan", p["plan_id"]],
                              cwd=self.root, capture_output=True, text=True, timeout=40)
        self.assertEqual(proc.returncode, 0, proc.stderr[:300])
        result = json.loads(proc.stdout)
        self.assertEqual(result["certification"]["status"], "kernel_checked")
        self.assertNotIn("theorem", result["certification"]["proof"])
        self.assertEqual(before, path.read_bytes())

    def test_changed_plan(self):
        p = planner.plan(self.db, self.name, "span_count", self.claim)
        contracts.specify(self.db, self.name, "span_count",
                          requires=self.rules + ["size < 10"], ensures=[self.claim])
        with self.assertRaisesRegex(ValueError, "replan"):
            planner.run(self.db, self.name, "span_count", self.claim, expected_plan=p["plan_id"])

    def test_missing_checker(self):
        with patch.object(kernel, "LEAN", self.root / "missing"):
            p = planner.plan(self.db, self.name, "span_count")
            self.assertEqual(p["status"], "unavailable")
            self.assertFalse(p["order"])
            r = planner.run(self.db, self.name, "span_count", self.claim)
            self.assertEqual(r["status"], "proof_withheld")

    def test_only_saved_claims(self):
        self.assertIsNone(planner.source_plan(self.db, self.name, "span_count", "result > 0"))
        (self.root / self.name).write_text("int span_count(int size,int front,int back){return size;}")
        self.assertIsNone(planner.source_plan(self.db, self.name, "span_count", self.claim))

    def test_python_bounds(self):
        name = "count.py"
        (self.root / name).write_text("def count(n: int, used: int): return n-used")
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "count", requires=["0 <= used <= n"], ensures=["0 <= result <= n"])
        p = planner.plan(self.db, name, "count", "0 <= result <= n")
        self.assertEqual(p["origin"], "source_contract")
        self.assertEqual(p["assumptions"], ["0 <= used <= n"])
