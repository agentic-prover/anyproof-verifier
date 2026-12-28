"""Early return must skip only the empty half-open slice."""
import json
from pathlib import Path
import tempfile
import unittest

from test_array_call import CASES, example
from test_array_chain import chain
from ap import array_chain, contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class EarlyReturns(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def fixture(self, lang, mode, test, required=0):
        name, raw, symbol, access, claim = example(lang, mode)
        raw = raw.replace(b"{ fill(", b"{ " + test + b" fill(")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+[f"value >= {required}"])
        lo = "start" if mode == "interval" else "0"
        hi = "len(values)" if mode == "whole" else "stop"
        cell = f"each(values, {lo}, {hi})"
        return name, raw, symbol, access+[f"{cell} >= 0", f"{cell} == value"], claim

    def test_early_slice_languages(self):
        for lang, mode, test in [
            ("c", "interval", b"if (start >= stop) return;"),
            ("cpp", "leading", b"if (stop <= 0) { return; }"),
            ("java", "whole", b"if (values.length == 0) return;"),
            ("rust", "whole", b"if 0 == values.len() { return; }"),
        ]:
            with self.subTest(lang=lang):
                name, raw, symbol, rules, claim = self.fixture(lang, mode, test)
                report = verified.check(self.db, name, symbol, None, rules)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["claim"], claim)
                self.assertIn("liftEarly", report["proof"]["theorem"])
                self.assertIn(str(list(raw)), report["proof"]["theorem"])
                self.assertEqual(report["end_to_end"], "not established")

    def test_early_slice_mismatch(self):
        name, _, symbol, rules, claim = self.fixture("java", "leading", b"if (stop == 0) return;", 1)
        report = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("reason"))
        self.assertEqual(report["counterexample"]["inputs"], {"values": [0], "stop": 1, "value": 0})
        self.assertNotIn("save_args", report)
        path = self.db.root / "failure.json"
        path.write_text(json.dumps(report))
        self.assertTrue(verified.check(self.db, name, symbol, claim, rules, path.name).get("replay"))

    def test_early_slice_prior(self):
        name, raw, symbol, access = chain("rust")
        raw = raw.replace(b"{ fill(", b"{ if lo == hi { return; } fill(")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "fill", requires=access+["value >= 0"])
        scopes, index = array_chain.resolve(raw, "rust", symbol)
        bounds = scopes[index][-2][:-1]
        claim = scopes[index][-1]
        rules = bounds+["each(data, lo, hi) >= 0", "each(data, lo, hi) == bias"]
        report = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        contracts.specify(self.db, name, "apply", requires=bounds+["bias >= 0"])
        failure = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(failure.get("counterexample_check"), "kernel_checked", failure.get("reason"))
        self.assertEqual(failure["counterexample"]["helper"], "apply")
        self.assertEqual(failure["counterexample"]["inputs"]["data"], [])

    def test_early_slice_drift(self):
        name, raw, entry, rules, claim = self.fixture("cpp", "interval", b"if (start == stop) return;")
        helpers = array_chain.requirements(raw, "cpp", entry, contracts.load(self.db, name))
        prepared = array_chain.prepare(raw, "cpp", entry, claim, rules, helpers)
        text, names = array_chain.module(raw, "cpp", entry, claim, rules, prepared)
        kernel.check_lean_module(text, names)
        for old, new in [(b" == ", b" != "), (b" == ", b"= = "), (b" == ", b" <= "),
                         (b"return;", b"value++;"), (b"return;", b"return; ++value;")]:
            other = raw.replace(old, new)
            self.assertNotEqual(other, raw)
            with self.assertRaises(ValueError):
                array_chain.resolve(other, "cpp", entry)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(str(list(raw)), str(list(other))), names)
