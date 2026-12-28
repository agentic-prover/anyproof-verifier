"""Exercise the source semantics independently from the five concrete parsers."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class IndexedTests(unittest.TestCase):
    def setUp(self):
        core = (ROOT / "ap/Fill.lean").read_text().split("def changedOnly")[0]
        self.core = (ROOT / "ap/Invariant.lean").read_text() + "\n" + core + "\nend AnyProof.Flow\n"
        self.names = {"AnyProof.Flow.indexedTranslation", "AnyProof.Flow.fillLowering"}

    def check(self, code, extra=()):
        names = self.names.union(extra)
        kernel.check_lean_module(code + "".join(f"\n#print axioms {n}" for n in sorted(names)), names)

    def test_indexed_semantics(self):
        # Two locals, non-unit stride, read-modify-write, and a Boolean element type.
        self.check(self.core + """
open AnyProof.Flow
def alternate : IndexedBody (Nat × Nat) Bool :=
  ⟨fun s _ => decide (s.2 > 0), Prod.fst, fun _ x => !x, fun s => (s.1+2,s.2-1)⟩

theorem flipTwo : IndexedExec alternate (0,2) [false,false,true] [true,false,false] := by
  apply (indexedTranslation alternate ((0,2),[false,false,true]) _).mpr
  exact .more (t := ((2,1),[true,false,true])) rfl
    (.more (t := ((4,0),[true,false,false])) rfl (.exit rfl))

theorem fault (out : List Bool) : ¬IndexedExec alternate (0,2) [false] out := by
  intro source
  have run := (indexedTranslation alternate ((0,2),[false]) out).mp source
  cases run with
  | exit h => cases h
  | more step tail =>
    change some (Sum.inl ((2,1),[true])) = _ at step
    cases step
    cases tail with
    | exit h => cases h
    | more h _ => cases h
""", {"flipTwo", "fault"})

    def test_indexed_translation_drift(self):
        for old, new in [
            (",xs.set (b.index s)", ",xs.set (b.index s + 1)"),
            ("if b.guard s xs then", "if !(b.guard s xs) then"),
            ("return .inl (b.advance s,", "return .inl (s,"),
            ("fun _ _ => v, Nat.succ", "fun _ _ => v + 1, Nat.succ"),
        ]:
            with self.subTest(change=new):
                self.assertEqual(self.core.count(old), 1)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.check(self.core.replace(old, new))
