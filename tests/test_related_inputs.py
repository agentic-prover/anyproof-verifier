"""The two inputs must satisfy every condition together, including on replay."""
import itertools
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import kernel, native_fill, related_inputs, verified
from ap.core import Project
from ap.frontends import adapters

CELL = "each(values, start, stop)"


class RelatedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, sign, *clauses):
        name, symbol = CASES[lang]
        raw = update(lang, sign)
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, claim, domain[:-1]+list(clauses)

    def test_related_projection(self):
        bounds = [(1,0,3), (-1,0,3), (0,1,3), (0,-1,3)]
        pairs = list(itertools.product(range(-3, 4), repeat=2))
        rows = list(itertools.product((-1, 1), (-1, 1), range(-7, 8)))
        for extra in itertools.combinations(rows, 2):
            expected = next(((x,v) for x,v in pairs if all(a*x+b*v <= k for a,b,k in extra)), None)
            self.assertEqual(related_inputs.witness(bounds+list(extra)), expected, extra)

    def test_related_domain(self):
        for lang in CASES:
            args = self.example(lang, "-=", f"{CELL} > value", f"{CELL} <= value")
            with patch.object(kernel, "check_lean_module") as check:
                result = verified.check(self.db, *args)
                self.assertEqual(result.get("category"), "inconsistent_array_range", result)
                check.assert_not_called()
            name, sym, claim, rules = args
            for extra in [f"{CELL} > value + 01", f"{CELL} == value * 2",
                          f"{CELL} - value + 1 < 0", "each(values, 0, stop) == value",
                          f"{CELL} <= value + value", f"{CELL} == value\n"]:
                with self.assertRaises(ValueError):
                    native_fill.prepare(update(lang, "-="), lang, sym, claim, rules[:-2]+[extra])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_related_safe(self):
        for lang, sign, clauses in [
            ("rust", "-=", [f"{CELL} == value"]),
            ("cpp", "= values[i] +", ["value >= 0", f"{CELL} <= 2147483647 - value"]),
            ("c", "+=", [f"-2147483649 < value + {CELL}", f"{CELL} + value < 2147483648"]),
            ("java", "-=", [f"0 <= {CELL} - value", "0 <= value"]),
        ]:
            args = self.example(lang, sign, *clauses)
            result = verified.check(self.db, *args)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["requires"], args[-1])
            self.assertIn("checkedPairs", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_related_fault(self):
        args = self.example("java", "+=", "value >= 0", f"{CELL} <= 2147483648 - value")
        report = verified.check(self.db, *args)
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("counterexample_reason"))
        self.assertEqual(report["arithmetic_example"], dict(element=1, operand=2147483647, result=2147483648))
        report["counterexample_proof"].pop("theorem")
        path = self.db.root / "fault.json"
        path.write_text(json.dumps(report))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        changed = args[-1][:-1]+[f"{CELL} < 2147483648 - value"]
        self.assertNotIn("replay", verified.check(self.db, *args[:-1], changed, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_related_drift(self):
        name, sym, claim, rules = self.example("rust", "-=", f"{CELL} == value")
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", sym)
        problem = related_inputs.analyze(parsed, rules)
        for changed, failure in [(rules, (2147483647, -1, 2147483648)),
                                 (rules[:-1]+[f"{CELL} >= value"], None)]:
            cert = related_inputs.evidence(raw, "rust", sym, claim, changed, parsed, problem, failure)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*cert)
        unsafe = rules[:-1]+[f"{CELL} >= value"]
        forged = related_inputs.analyze(parsed, unsafe)._replace(fault=None)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*related_inputs.evidence(raw, "rust", sym, claim, unsafe, parsed, forged))
