"""Check downward folds against the supplied CPython 3.12 instruction stream."""
from itertools import product
import re
import sys
import unittest

from test_sequence import source, CLAIM
from ap import kernel, sequence, verified


def reverse_source(truth, sub, add):
    test = "i" if truth else "i > 0"
    dec = "i = i - 1" if sub else "i -= 1"
    update = "total = total +" if add else "total +="
    return source(f"i = len(prices)\n    while {test}:\n        {dec}\n        {update} prices[i]")


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires CPython 3.12 and Lean")
class PythonReverseTests(unittest.TestCase):
    def test_python_reverse_words(self):
        for flags in product((False, True), repeat=3):
            with self.subTest(flags=flags):
                raw = reverse_source(*flags)
                self.assertEqual(verified.infer(raw, "python", "sum_cart"), CLAIM)
                code, mode, _, _ = sequence.inspect_loop(raw, "sum_cart")
                self.assertEqual(mode, flags)
                report = verified.prove(raw, "python", "sum_cart", CLAIM, [sequence.domain("prices")])
                self.assertEqual(report["status"], "kernel_checked")
                self.assertEqual(report["end_to_end"], "not established")
                proof = report["proof"]["theorem"]
                self.assertIn("downSimulation", proof)
                self.assertIn(str(list(zip(code.co_code[::2], code.co_code[1::2]))), proof)
                scope = {}
                exec(compile(raw, "<known fixture>", "exec"), scope)
                for items in ([], [-1], [2**200, 1, -2**200], list(range(1001))):
                    expected = items.copy()
                    self.assertEqual(scope["sum_cart"](items), sum(expected))
                    self.assertEqual(items, expected)

    def test_python_reverse_frame(self):
        raw = reverse_source(True, True, False).replace(b"    total = 0", b'    """Read only."""\n    total = 0')
        rules = [sequence.domain("prices")]
        for claim in ["No side effects", "No exceptions for valid inputs", "len(prices) != 0 or result == 0"]:
            result = verified.prove(raw, "python", "sum_cart", claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            self.assertIn("downFrameSound", result["proof"]["theorem"])
            with self.assertRaises(ValueError):
                sequence.prove(raw.rstrip(), "sum_cart", claim, rules, result)
        with self.assertRaises(ValueError):
            verified.prove(raw, "python", "sum_cart", CLAIM, ["isinstance(prices, list)"])

    def test_python_reverse_drift(self):
        raw = reverse_source(False, False, False)
        code, mode, ann, _ = sequence.inspect_loop(raw, "sum_cart")
        for old, new in [(b"i > 0", b"i >= 0"), (b"i -= 1", b"i -= 2"),
                         (b"prices[i]", b"prices[0]"), (b"total +=", b"total -="),
                         (b"i -= 1\n        total += prices[i]", b"total += prices[i]\n        i -= 1")]:
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                sequence.inspect_loop(raw.replace(old, new), "sum_cart")
        # Bypass the proposer. The Lean source reader must still reject a different guard.
        text, names = sequence.module(raw.replace(b"i > 0", b"i >= 0"), "sum_cart", CLAIM, code, mode, ann)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text, names)
        text, names = sequence.module(raw, "sum_cart", CLAIM, code, mode, ann)
        for word in ("(122, 23)", "(114, 19)", "(140, 19)", "(25, 0)"):
            self.assertIn(word, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(word, "(9, 0)"), names)

    def test_python_reverse_binding(self):
        raw = reverse_source(True, True, True).replace(b"total", b"result")
        rules = ["prices is a built-in list whose elements are all exact built-in integers",
                 "prices is not modified by anything else during the call"]
        report = verified.prove(raw, "python", "sum_cart", CLAIM, rules)
        self.assertEqual(report["status"], "kernel_checked")
        code, mode, ann, _ = sequence.inspect_loop(raw, "sum_cart")
        for changed in [rules[:1], rules[::-1], [rules[0].replace("exact ", ""), rules[1]],
                        [rules[0], rules[1].replace("prices", "other")]]:
            with self.assertRaises(ValueError):
                sequence.validate("prices", CLAIM, changed, mode)
        text, names = sequence.module(raw, "sum_cart", CLAIM, code, mode, ann, rules[:1])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text, names)
        for name in (b"prices", b"sum_cart", b"i"):
            changed = reverse_source(True, False, False)
            changed = re.sub(rb"\b" + name + rb"\b", b"result", changed)
            with self.assertRaises(ValueError):
                sequence.inspect_loop(changed, "result" if name == b"sum_cart" else "sum_cart")
