"""Signed multiplication through direct calls, guarded chains and saved contracts."""
from pathlib import Path
import tempfile
import unittest

from test_array_call import CASES, CELL, example
from test_array_chain import chain
from ap import array_call, array_chain, contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


class ScaleCaller(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def direct(self, lang, conditions):
        name, raw, symbol, access, claim = example(lang)
        raw = raw.replace(b"-=", b"*=")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+conditions)
        return name, raw, symbol, access, claim.replace("sub_range", "mul_range")

    def test_scale_call_inference(self):
        for lang in CASES:
            name, raw, symbol, access, claim = self.direct(lang, ["-2 <= value <= 3"])
            saved = contracts.load(self.db, name)
            before = contracts.file_for(self.db, name).read_bytes()
            writes, proposal = native_fill.review(self.db, saved)
            self.assertTrue(writes)
            self.assertEqual(proposal["symbol"], symbol)
            self.assertEqual(proposal["status"], "proposal_only")
            self.assertEqual(proposal["ensures"], [claim])
            self.assertEqual(proposal["additional_conditions"], [f"-715827882 <= {CELL} <= 715827882"])
            self.assertEqual(contracts.file_for(self.db, name).read_bytes(), before)
            for bad in ([f"{CELL} == -2147483648", "value == -1"],
                        [f"{CELL} == 1073741824", "value == 2"],
                        [f"{CELL} <= value", "value == 1"]):
                with self.assertRaises(ValueError):
                    array_call.prepare(raw, lang, symbol, claim, access+bad, [])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_call_languages(self):
        for lang in CASES:
            with self.subTest(lang=lang):
                name, _, symbol, access, claim = self.direct(lang, ["-2 <= value <= 3"])
                rules = access+["-2 <= value <= 3", f"-715827882 <= {CELL} <= 715827882"]
                result = verified.check(self.db, name, symbol, None, rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["claim"], claim)
                self.assertIn("scaleCell", result["proof"]["theorem"])
                self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_call_chain(self):
        for lang in ("java", "rust"):
            name, raw, symbol, access = chain(lang)
            raw = raw.replace(b"-=", b"*=")
            if lang == "rust":
                raw = raw.replace(b"{ fill(", b"{ if lo == hi { return; } fill(")
            (self.db.root / name).write_bytes(raw)
            contracts.refresh(self.db, name)
            contracts.specify(self.db, name, CASES[lang][1], requires=access+["value <= 9"])
            scopes, index = array_chain.resolve(raw, lang, symbol)
            rules = scopes[index][-2][:-1]+["-100 <= each(data, lo, hi) <= 200", "-3 <= bias <= 2"]
            result = verified.check(self.db, name, symbol, None, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn("mul_range", result["claim"])
            self.assertIn("liftEarly" if lang == "rust" else "chainSound", result["proof"]["theorem"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_call_replay(self):
        name, raw, symbol, access, claim = self.direct("cpp", ["value >= 0"])
        rules = access+["0 <= value <= 2", f"-1073741824 <= {CELL} <= 1073741823"]
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, symbol, claim)
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")
        (self.db.root / name).write_bytes(raw.replace(b"*=", b"+="))
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_call_mismatch(self):
        name, raw, symbol, access, claim = self.direct("c", ["value > 0"])
        rules = access+["0 <= value <= 2", f"-100 <= {CELL} <= 100"]
        report = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("reason"))
        self.assertEqual(report["counterexample"]["inputs"]["value"], 0)
        self.assertNotIn("save_args", report)
        prepared = array_call.prepare(raw, "c", symbol, claim, rules, [])
        text, names = array_call.module(raw, "c", symbol, claim, rules, [], prepared)
        for forged in (text.replace("scaleCell (-100) (100)", "scaleCell (-99) (100)"),
                       text.replace("scaleCell (-100) (100)", "scaleCell (-100) (2147483647)")):
            self.assertNotEqual(forged, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(forged, names)
