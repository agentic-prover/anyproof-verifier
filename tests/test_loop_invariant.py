"""The general loop proof requires safe progress and correct exits."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel

MODULE = "\n".join((ROOT / "ap" / f"{part}.lean").read_text()
                   for part in ("Invariant", "SequenceLoop"))
NAMES = {"AnyProof.Flow." + n for n in ("invariantSound", "indexedSound", "sumFold", "sumSound")}


def check(source):
    return kernel.check_lean_module(source + "".join("#print axioms " + n + "\n" for n in sorted(NAMES)), NAMES)


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class InvariantTests(unittest.TestCase):
    def test_invariant_sequence(self):
        check(MODULE)

    def test_invariant_mistranslation(self):
        for old, new in (("let item ← xs[s.1]?", "let item ← xs[s.1+1]?"),
                         ("return .inl (s.1+1, acc)", "return .inl (s.1, acc)"),
                         ("fun a b => some (a + b)", "fun a b => some (a - b)"),
                         ("if s.1 < xs.length then", "if s.1 ≤ xs.length then")):
            changed = MODULE.replace(old, new, 1)
            self.assertNotEqual(changed, MODULE)
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, "Lean rejected"):
                check(changed)
