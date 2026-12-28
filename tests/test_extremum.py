"""Read extrema in the original contract independently of the source branches."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import conditional, contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters
from test_piecewise import SOURCES, RULES

MAXIMUM = "result == max(0, deadline - now)"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ExtremumTests(unittest.TestCase):
    def test_extremum_languages(self):
        for lang, raw in SOURCES.items():
            with self.subTest(lang=lang):
                symbol = "Clock.wait_seconds" if lang == "java" else "wait_seconds"
                r = verified.prove(raw, lang, symbol, MAXIMUM, RULES)
                self.assertEqual(r["status"], "kernel_checked")
                self.assertEqual(r["end_to_end"], "not established")
                self.assertIn("extremumContract", r["proof"]["theorem"])
                self.assertEqual("bytecode_proof" in r, lang == "python")
                wrong = verified.prove(raw, lang, symbol, MAXIMUM.replace("max", "min"), RULES)
                self.assertEqual(wrong["status"], "proof_withheld")
                self.assertNotEqual(wrong["model_witness"]["deadline"], wrong["model_witness"]["now"])

    def test_extremum_receipt(self):
        raw = b"int cap(int a, int b) { if (a < b) return a; return b; }"
        claim = "result == min(a, b)"
        result = verified.prove(raw, "c", "cap", claim, [])
        result["proof"] = contracts.compact_proof(result)
        self.assertEqual(verified.prove(raw, "c", "cap", claim, [], replay=result)["status"], "kernel_checked")
        changed = claim.replace("min", "max")
        result["claim"] = changed
        with self.assertRaisesRegex(ValueError, "mismatch"):
            verified.prove(raw, "c", "cap", changed, [], replay=result)

    def test_extremum_drift(self):
        args = SOURCES["c"], "c", "wait_seconds", MAXIMUM, RULES
        names, _, _, _, _, body, lean, post, _ = conditional.prepare(*args)
        self.assertIn("max ", post)
        code, inventory = conditional.module(*args[:3], names, RULES, MAXIMUM, [0,0,0], body, lean,
                                             post.replace("max ", "min "))
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(code, inventory)
        for text in ("min(0)", "max(0, now, deadline)", "obj.max(0, now)", "min(0, key=now)"):
            with self.assertRaises(ValueError):
                conditional.prepare(*args[:3], "result == " + text, RULES)

    def test_extremum_search(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name, symbol, claim = "clock.py", "wait_seconds", "result >= 0"
            (root / name).write_bytes(SOURCES["python"])
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][symbol]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            clause = contracts.add(unit, "ensures", claim, "agent")
            for status in ("no_counterexample_reported", "refuted"):
                contracts.attach(unit, clause, status, "crosshair")
                contracts.store(db, saved)
                before = contracts.file_for(db, name).read_bytes()
                report = contracts.source_proof(db, name, symbol, claim, RULES)
                self.assertEqual(report["status"] == "kernel_checked", status == "no_counterexample_reported")
                self.assertEqual(before, contracts.file_for(db, name).read_bytes())

    def test_extremum_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name, symbol = "clock.py", "wait_seconds"
            (root / name).write_bytes(SOURCES["python"])
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][symbol]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            for claim in ["result >= 0", "result <= deadline", "result <= 86400", "result > -1", MAXIMUM]:
                contracts.add(unit, "ensures", claim, "agent")
            contracts.store(db, saved)
            before = contracts.file_for(db, name).read_bytes()
            with patch.object(contracts, "source_proof", return_value=dict(status="proof_withheld")):
                batch = contracts.certify_file(db, name)
            rows = batch["results"]
            self.assertFalse(any("certify_args" in row for row in rows[:-1]))
            self.assertEqual(rows[-1]["status"], "unchecked")
            args = rows[-1]["certify_args"]
            self.assertEqual(args, dict(path=name, symbol=symbol, claim=MAXIMUM, requires=RULES))
            self.assertEqual(contracts.source_proof(db, **args)["status"], "kernel_checked")
            self.assertEqual(before, contracts.file_for(db, name).read_bytes())
            (root / name).write_text("def wait_seconds(deadline, now): return -1")
            self.assertEqual(contracts.source_proof(db, **args)["status"], "proof_withheld")

    def test_search_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name, symbol = "clock.py", "wait_seconds"
            (root / name).write_bytes(SOURCES["python"])
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][symbol]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            clause = contracts.add(unit, "ensures", MAXIMUM, "agent")
            contracts.attach(unit, clause, "no_counterexample_reported", "crosshair")
            original = dict(clause["evidence"])
            contracts.store(db, saved)
            before = contracts.file_for(db, name).read_bytes()
            report = contracts.certify_file(db, name)
            args = report["results"][0]["save_args"]
            self.assertEqual(before, contracts.file_for(db, name).read_bytes())
            self.assertEqual(args, dict(path=name, symbol=symbol, claim=MAXIMUM, requires=RULES))
            result = contracts.save_proof(db, **args)
            self.assertTrue(result.get("saved"), result.get("reason"))
            self.assertNotIn("save_args", result)
            contracts.replay_lean.cache_clear()
            current = contracts.load(db, name)["units"][symbol]
            self.assertEqual(contracts.state(current), "checked")
            checked = current["clauses"][-1]
            self.assertEqual(checked["secondary"], original)
            self.assertEqual(checked["evidence"]["tool"], "lean-affine")
            self.assertFalse(contracts.eligible_for_receipt(current, checked))
            self.assertTrue(contracts.eligible_for_receipt(current, checked, renew=True))
            checked["secondary"]["status"] = "refuted"
            self.assertFalse(contracts.eligible_for_receipt(current, checked, renew=True))

    def test_replayed_extremum_plan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name, symbol = "clock.py", "wait_seconds"
            (root / name).write_bytes(SOURCES["python"])
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][symbol]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            clause = contracts.add(unit, "ensures", MAXIMUM, "agent")
            contracts.add(unit, "effects", "no mutation", "agent")
            contracts.attach(unit, clause, "no_counterexample_reported", "crosshair")
            contracts.store(db, saved)
            plan = planner.plan(db, name, symbol, MAXIMUM)
            self.assertNotIn("saved_assurance", plan)
            r = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(r.get("saved"), r.get("reason"))
            before = contracts.file_for(db, name).read_bytes()
            contracts.replay_lean.cache_clear()
            current = planner.plan(db, name, symbol, MAXIMUM)
            self.assertEqual(current["certify_args"], plan["certify_args"])
            self.assertEqual(current["status"], "pending")
            self.assertEqual(current["saved_assurance"]["theorem_sha256"], r["proof"]["theorem_sha256"])
            self.assertEqual(current["saved_assurance"]["end_to_end"], "not established")
            self.assertEqual(contracts.state(contracts.load(db, name)["units"][symbol]), "unchecked")
            self.assertEqual(before, contracts.file_for(db, name).read_bytes())
            contracts.replay_lean.cache_clear()
            with patch.object(kernel, "check_lean_module", side_effect=ValueError("checker offline")):
                self.assertIsNone(planner.source_plan(db, name, symbol, MAXIMUM))
            (root / name).write_bytes(SOURCES["python"].replace(b"return 0", b"return 1"))
            self.assertIsNone(planner.source_plan(db, name, symbol, MAXIMUM))
