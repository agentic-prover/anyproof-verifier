"""Check the instruction interpretation independently of whole-image matching."""
import shutil
import unittest

from test_arm_adjust import OBJECTS, arm_object, kernel, native_fill, update
import test_jvm_adjust


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class CompiledWords(unittest.TestCase):
    def test_word_registers(self):
        raw = update("c", "+=", "leading")
        *_, rules, claim = native_fill.inspect_fill(raw, "c", "fill")
        text, names = arm_object.write_module(raw, OBJECTS["c-leading-f+"], "c", "fill", claim, rules)
        self.assertIn("AnyProof.Flow.decodedRegisters", names)
        self.assertIn("AnyProof.Flow.adjustmentLaws", names)
        # Changing even one bit must not preserve the original operation.
        text += """
def unpack (word : Nat) : Option Nat :=
  (decodeWordOp 0xb9400009 word 0xb8004409 2).map (fun op => op.selectWord 1 2 3)

theorem checkedEncoding :
    [(0x0b020129,1),(0x4b020129,2),(0x1b027d29,3)].all (fun (w,k) =>
      unpack w == some k && (List.range 32).all (fun bit => unpack (w ^^^ (2^bit)) != some k)) = true ∧
    unpack (0x0b020129 + 2^32) = none ∧
    decodeWordOp 0xb9400008 0x0b020129 0xb8004409 2 = none ∧
    decodeWordOp 0xb9400009 0x0b020129 0xb8004408 2 = none ∧
    decodeWordOp 0xb9400009 0x0b020129 0xb8004409 3 = none := by
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩
#print axioms checkedEncoding
"""
        kernel.check_lean_module(text, names | {"checkedEncoding"})

    @unittest.skipUnless(shutil.which("javac"), "Requires javac")
    def test_word_stack(self):
        compiler = test_jvm_adjust.AdjustClassTests()
        compiler.setUp()
        self.addCleanup(compiler.doCleanups)
        raw = test_jvm_adjust.example("interval", True, True)
        image = compiler.compile(raw)
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        text, names = test_jvm_adjust.jvm_array.fill_module(raw, image, "Fills.fill", claim, rules)
        self.assertIn("AnyProof.Flow.wordAdjustment", names)
        self.assertIn("applyWords .sub", text)
        kernel.check_lean_module(text, names)
        old = "100,val y::val x::tail"
        self.assertEqual(text.count(old), 1)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace(old, "100,val x::val y::tail"), names)
