"""Whole-source direct calls must respect the live helper contract."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, helper_call, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters
from test_helper_binding import SOURCES

CLAIM = "result == 2 * n - 2 * used"
RULES = ["0 <= used <= n <= 100000"]
HELPER = ["0 <= x <= 100000"]


class HelperChecks(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_languages(self):
        for lang, source in SOURCES.items():
            with self.subTest(lang=lang):
                raw = source.encode()
                symbol = "Count.count" if lang == "java" else "count"
                self.assertEqual(verified.infer(raw, lang, symbol, RULES), "result == n * 2 - used * 2")
                result = verified.prove(raw, lang, symbol, CLAIM, RULES, helper_rules=HELPER)
                self.assertEqual(result["status"], "kernel_checked")
                self.assertEqual(result["proof"]["helper_requires"], HELPER)
                self.assertEqual(result["proof"]["helper"], "twice")
                self.assertEqual(result["end_to_end"], "not established")
                self.assertEqual("bytecode_proof" in result, lang == "python")
                with self.assertRaisesRegex(ValueError, "mismatch"):
                    verified.prove(raw, lang, symbol, CLAIM, RULES, replay=result, helper_rules=[])

    def test_helper_mismatch(self):
        for lang, source in SOURCES.items():
            with self.subTest(lang=lang):
                result = verified.prove(source.encode(), lang, "count", CLAIM, RULES, helper_rules=["0 < x"])
                self.assertEqual(result["status"], "proof_withheld")
                self.assertEqual(result["model_witness"]["n"], result["model_witness"]["used"])
                self.assertIn("helper's input", result["reason"])
                self.assertNotIn("proof", result)
        for src, claim, reason in [
            (b"int h(int a,int b){return a;} int f(int n){return h(n,n+1);}", "result == n", "argument"),
            (b"int h(int a){return a+1;} int f(int n){return h(n);}", "result == n+1", "in the helper"),
        ]:
            result = verified.prove(src, "c", "f", claim, [])
            self.assertEqual(result["model_witness"]["n"], verified.HI)
            self.assertIn(reason, result["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_live_rules(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "count.cpp"
            (root / name).write_text(SOURCES["cpp"])
            contracts.refresh(db, name)
            contracts.specify(db, name, "twice", requires=HELPER)
            contracts.specify(db, name, "count", requires=RULES, ensures=[CLAIM])
            plan = planner.source_plan(db, name, "count", CLAIM)
            self.assertEqual(plan["origin"], "source_contract")
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            caller = contracts.load(db, name)["units"]["count"]
            self.assertEqual(contracts.state(caller), "checked")
            contracts.specify(db, name, "twice", requires=["x > 0"])
            caller = contracts.load(db, name)["units"]["count"]
            self.assertNotEqual(contracts.state(caller), "checked")
            before = contracts.file_for(db, name).read_bytes()
            result = verified.check(db, name, "count")
            self.assertEqual(result["status"], "proof_withheld")
            self.assertIn("helper", result["reason"])
            self.assertEqual(before, contracts.file_for(db, name).read_bytes())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_translation_drift(self):
        raw = b"int sub(int a,int b){return a-b;} int count(int n,int used){return sub(used,n);}"
        original = helper_call.parse
        def reverse(*args):
            helper, params, body, names, actuals = original(*args)
            return helper, params, body, names, actuals[::-1]
        with patch.object(helper_call, "parse", reverse), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "c", "count", "result == n - used", RULES)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_bound(self):
        for lang in ("python", "rust"):
            with self.subTest(lang=lang):
                report = verified.prove(SOURCES[lang].encode(), lang, "count", "0 <= result <= 2*n",
                                        RULES, helper_rules=HELPER)
                self.assertEqual(report["status"], "kernel_checked")
                self.assertEqual("bytecode_proof" in report, lang == "python")

class DefinitionChecks(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_definition(self):
        for lang, source in SOURCES.items():
            with self.subTest(lang=lang):
                raw = source.encode()
                unit = "Count.twice" if lang == "java" else "twice"
                claim = verified.infer(raw, lang, unit, HELPER)
                self.assertEqual(claim, "result == x * 2")
                report = verified.prove(raw, lang, unit, claim, HELPER)
                self.assertEqual(report["status"], "kernel_checked")
                self.assertEqual(report["end_to_end"], "not established")
                if lang != "python":
                    self.assertEqual(report["proof"]["format"], "anyproof-lean-helper-definition-v1")

    def test_helper_independent_domain(self):
        raw = b"int h(int x){return x+1;} int f(int n){return h(0);}"
        for claim, rules in [("result == 1", ["0 <= x <= 3"]), ("result == x+1", [])]:
            report = verified.prove(raw, "c", "h", claim, rules)
            self.assertEqual(report["status"], "proof_withheld")
            self.assertNotEqual(report["model_witness"]["x"], 0)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_receipt(self):
        raw = SOURCES["rust"].encode()
        claim = "0 <= result <= 200000"
        report = verified.prove(raw, "rust", "twice", claim, HELPER)
        report["proof"] = contracts.compact_proof(report)
        replay = verified.prove(raw, "rust", "twice", claim, HELPER, replay=report)
        self.assertEqual(replay["status"], "kernel_checked")
        report["proof"]["format"] = helper_call.FORMAT
        with self.assertRaisesRegex(ValueError, "mismatch"):
            verified.prove(raw, "rust", "twice", claim, HELPER, replay=report)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_helper_recovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "count.rs"
            (root / name).write_text(SOURCES["rust"])
            contracts.refresh(db, name)
            claim = "result == 2 * x"
            contracts.specify(db, name, "twice", requires=HELPER, ensures=[claim])
            contracts.specify(db, name, "count", requires=RULES, ensures=[CLAIM])
            for symbol, text, rules in [("twice", claim, HELPER), ("count", CLAIM, RULES)]:
                self.assertTrue(contracts.save_proof(db, name, symbol, text, rules).get("saved"))
            contracts.specify(db, name, "twice", requires=["x > 0"])
            import json
            saved = json.loads(contracts.file_for(db, name).read_bytes())
            for symbol in ("twice", "count"):
                self.assertEqual(contracts.state(saved["units"][symbol]), "stale")
            self.assertEqual(saved, contracts.load(db, name))
            result = contracts.save_proof(db, name, "twice", claim, HELPER + ["x > 0"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            units = contracts.load(db, name)["units"]
            self.assertEqual(contracts.state(units["twice"]), "checked")
            self.assertEqual(contracts.state(units["count"]), "stale")
            result = contracts.save_proof(db, name, "count", CLAIM, RULES)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result["model_witness"]["n"], result["model_witness"]["used"])
