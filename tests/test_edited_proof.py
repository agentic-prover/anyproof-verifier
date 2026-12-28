"""A source change can preserve intent but always requires a new theorem."""
import json
from unittest.mock import patch
import unittest

import test_saved_proof as saved
from ap import contracts, kernel, recheck


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class EditedProof(unittest.TestCase):
    def setUp(self):
        case = saved.SavedProofTests()
        self.addCleanup(case.doCleanups)
        case.setUp()
        case.prepare("tick.c", b"int tick(int n){return n+1;}")
        result = contracts.save_proof(*case.args)
        self.assertTrue(result.get("saved"), result.get("reason"))
        self.old = result["proof"]["theorem_sha256"]
        self.case = case

    def edit(self, formula):
        c = self.case
        c.source.write_text("int tick(int n){ return " + formula + "; }")
        contracts.refresh(c.db, c.name)
        current = c.unit()
        self.assertEqual(current, json.loads(c.path.read_bytes())["units"]["tick"])
        self.assertEqual(contracts.state(current), "stale")
        evidence = current["clauses"][-1]["evidence"]
        self.assertEqual(evidence["fingerprint"], "stale-module")
        self.assertNotIn("certificate", evidence)

    def test_edited_proof_replacement(self):
        c = self.case
        self.edit("1 + n")
        before = c.path.read_bytes()
        self.assertFalse(recheck.renew(c.db, c.name)["saved"])
        result = contracts.source_proof(*c.args)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertIn("save_args", result)
        self.assertEqual(c.path.read_bytes(), before)
        fresh = contracts.save_proof(c.db, **result["save_args"])
        self.assertTrue(fresh.get("saved"), fresh.get("reason"))
        self.assertNotEqual(fresh["proof"]["theorem_sha256"], self.old)
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(c.unit()), "checked")

    def test_edited_proof_wrong_result(self):
        c = self.case
        self.edit("n - 1")
        before = c.path.read_bytes()
        self.assertNotIn("save_args", contracts.source_proof(*c.args))
        self.assertFalse(contracts.save_proof(*c.args).get("saved"))
        self.assertEqual(c.path.read_bytes(), before)

    def test_edited_proof_scope(self):
        c = self.case
        self.edit("1 + n")
        unit = c.unit()
        clause = unit["clauses"][-1]
        record = clause["evidence"]
        self.assertTrue(contracts.same_lean_intent(unit, clause, record))
        for field, value in (("signature", "other"), ("module_context", "changed")):
            with patch.dict(unit, {field: value}):
                self.assertEqual(contracts.same_lean_intent(unit, clause, record), field == "module_context")
        unit["clauses"][0]["text"] = "0 <= n < 25"
        contracts.invalidate_obligations(unit)
        self.assertEqual(record["fingerprint"], "stale-obligation")
        self.assertFalse(contracts.same_lean_intent(unit, clause, record))
