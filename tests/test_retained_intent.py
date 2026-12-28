"""An omitted claim must not hide a regression by describing the edited source."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters

RULES = ["0 <= deadline <= 86400", "0 <= now <= 86400"]
EXACT = "result == (0 if now >= deadline else deadline - now)"
BOUND = "0 <= result <= deadline"
SOURCE = "int wait_seconds(int deadline, int now) { if (now >= deadline) return 0; return deadline - now; }"


class RetainedIntentTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.name = "wait.cpp"
        self.file = self.root / self.name
        self.file.write_text(SOURCE)
        contracts.refresh(self.db, self.name)
        contracts.specify(self.db, self.name, "wait_seconds", requires=RULES, ensures=[EXACT])
        self.file.write_text(SOURCE.replace("deadline - now;", "deadline - now - 1;"))
        contracts.refresh(self.db, self.name)
        self.path = contracts.file_for(self.db, self.name)

    def test_retained_intent(self):
        before = self.path.read_bytes()
        for rules in (None, RULES):
            result = verified.check(self.db, self.name, "wait_seconds", requires=rules)
            self.assertEqual(result.get("claim"), EXACT)
            self.assertEqual(result["requires"], RULES)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result.get("claim_source"), "stored")
            self.assertGreater(result["model_witness"]["deadline"], result["model_witness"]["now"])
            self.assertNotIn("proof", result)
        self.assertEqual(before, self.path.read_bytes())

    def test_retained_scope(self):
        with patch.object(verified, "infer", side_effect=AssertionError("re-inferred")):
            for rules in ([], RULES[::-1], RULES + ["deadline == now"]):
                result = verified.check(self.db, self.name, "wait_seconds", requires=rules)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertIn("stored", result["reason"])
            result = verified.check(self.db, self.name, "wait_seconds", replay_path="ignored.json")
            self.assertIn("independently", result["reason"])
            self.file.write_text(SOURCE)
            result = verified.check(self.db, self.name, "wait_seconds")
            self.assertIn("Source changed", result["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_retained_multiple(self):
        contracts.specify(self.db, self.name, "wait_seconds", ensures=[BOUND])
        before = self.path.read_bytes()
        result = verified.check(self.db, self.name, "wait_seconds")
        self.assertEqual(result["status"], "partial")
        rows = {r["claim"]: r for r in result["results"]}
        self.assertEqual(rows[EXACT]["status"], "proof_withheld")
        self.assertIn("model_witness", rows[EXACT])
        self.assertEqual(rows[BOUND]["status"], "kernel_checked")
        self.assertNotIn("proof", result)
        self.assertEqual(before, self.path.read_bytes())

    def test_retained_race(self):
        original = contracts.source_proof
        def edit_after_check(*args, **kwargs):
            answer = original(*args, **kwargs)
            self.file.write_text(SOURCE)
            return answer
        with patch.object(contracts, "source_proof", edit_after_check):
            result = verified.check(self.db, self.name, "wait_seconds")
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("changed during verification", result["reason"])
        self.assertNotIn("model_witness", result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_retained_repair(self):
        self.file.write_text(SOURCE)
        contracts.refresh(self.db, self.name)
        before = self.path.read_bytes()
        with patch.object(verified, "infer", side_effect=AssertionError("re-inferred")):
            checked = verified.check(self.db, self.name, "wait_seconds")
        self.assertEqual(checked["status"], "kernel_checked", checked.get("reason"))
        self.assertEqual(checked["claim_source"], "stored")
        self.assertEqual(checked["claim"], EXACT)
        self.assertEqual(checked["requires"], RULES)
        self.assertEqual(self.path.read_bytes(), before)
