"""Bind explicit additions to the source operand and, on CPython, its instruction slot."""
import unittest

import test_index_step as index
import test_param_loop as param
from ap import kernel, loop, verified
from test_counted_loop import SOURCES


def assigned(case, lang):
    return case.source(lang).replace(b"+=", b"= total +")


class AssignmentChecks(unittest.TestCase):
    def test_assignment_rejections(self):
        for lang in SOURCES:
            symbol = "Count.count" if lang == "java" else "count"
            for invalid in (b"total = total - i", b"total = used + i", b"total = total + total",
                            b"used = total + i", b"total = total + i + used"):
                with self.subTest(lang=lang, invalid=invalid), self.assertRaises(ValueError):
                    loop.parse(assigned(index, lang).replace(b"total = total + i", invalid), lang, symbol)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_assignment_languages(self):
        for case, reader in [(index, "readAssignedIndex"), (param, "readAssignedParam")]:
            for lang in SOURCES:
                with self.subTest(lang=lang, reader=reader):
                    symbol = "Count.count" if lang == "java" else "count"
                    raw = assigned(case, lang)
                    self.assertEqual(verified.infer(raw, lang, symbol, case.RULES), case.CLAIM)
                    r = verified.prove(raw, lang, symbol, case.CLAIM, case.RULES)
                    self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
                    self.assertIn(reader + " ." + lang, r["proof"]["theorem"])
                    self.assertEqual("bytecode_proof" in r, lang == "python")
                    self.assertEqual(r["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_assignment_drift(self):
        raw = assigned(index, "python")
        result = verified.prove(raw, "python", "count", index.CLAIM, index.RULES)
        code = result["proof"]["theorem"]
        inventory = {line.split()[-1] for line in code.splitlines() if line.startswith("#print axioms")}
        old = "(124, 3), (122, 0)"
        for before, after in [(old, "(124, 1), (122, 0)"), (old, "(124, 3), (122, 10)"),
                              (old, "(124, 3), (122, 13)"),
                              (str(list(raw)), str(list(raw.replace(b"+ i", b"+ used")))),
                              (str(list(raw)), str(list(raw.replace(b"+ i", b"- i"))))]:
            self.assertEqual(code.count(before), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(code.replace(before, after), inventory)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_assignment_overflow(self):
        result = verified.prove(assigned(index, "java"), "java", "Count.count",
                                index.CLAIM, ["0 <= n <= 65537"])
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertEqual(result["counterexample"]["inputs"]["n"], 65537)
        self.assertNotIn("proof", result)
