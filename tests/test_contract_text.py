"""Check the agreement of user contract bytes and generated arithmetic."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import kernel, verified


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ContractTextTests(unittest.TestCase):
    def test_strengthened_precondition(self):
        # A stricter domain would lose the counterexample x = 0.
        raw = b"int count(int x) { return x; }"
        rules = ["0 <= x"]
        original = verified.obligation

        def drift(data, lang, symbol, eq, guards):
            guards[0] = "0 < x"
            return original(data, lang, symbol, eq, guards)

        with patch.object(verified, "obligation", drift), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "c", "count", "result > 0", rules)
        self.assertEqual(rules, ["0 <= x"])
        r = verified.prove(raw, "c", "count", "result > 0", rules)
        self.assertEqual(r["model_witness"], {"x": 0})

    def test_rewritten_equation(self):
        original = verified.obligation

        def drift(raw, lang, symbol, equation, guards):
            return original(raw, lang, symbol, equation.replace("+ 1", "- 1"), guards)

        with patch.object(verified, "obligation", drift), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(b"def count(x: int): return x - 1", "python", "count", "result == x + 1", [])

    def test_mixed_guards(self):
        raw = b"pub fn count(x:i32,y:i32)->i32{x-y}"
        rules = ["0 <= y < x <= 100", "x != y", "2 * y == 4", "x >= y", "100 > y"]
        r = verified.prove(raw, "rust", "count", "result == x - y", rules)
        self.assertEqual(r["status"], "kernel_checked")
        theorem = r["proof"]["theorem"]
        self.assertIn("theorem textInhabited", theorem)
        self.assertIn("theorem requirementAgreement", theorem)
        self.assertIn("theorem equationAgreement", theorem)
        self.assertIn(f"def requirementBytes : Words := {[list(g.encode()) for g in rules]}", theorem)

    def test_contract_grammar(self):
        root = Path(verified.__file__).parent
        text = "".join((root / file).read_text() for file in ("Affine.lean", "Syntax.lean", "ContractText.lean"))
        text += "\nopen AffineVC\nset_option maxRecDepth 4096\n"
        names = set()
        cases = [(b"x == 1", True), (b"-1 < x <= 2 != 3 < 4", True), (b"x = 1", False),
                 (b"0 < x <= 5 < 6 < 7 < 8", False), (b"x >= 0 # skip", False),
                 (b"x!=1!=2!=", False), (b"0 < y", False), (b"x", False), (b"", False)]
        for i, (raw, expected) in enumerate(cases):
            names.add(f"grammar{i}")
            text += (f"theorem grammar{i} : (readGuard [[120]] {list(raw)}).isSome = "
                     f"{str(expected).lower()} := by rfl\n#print axioms grammar{i}\n")
        kernel.check_lean_module(text, names)
