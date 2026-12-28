"""Frozen macOS arm64 objects compiled from test_array_sum.CASES. Never execute them."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import arm_object, kernel
from ap.core import Project, digest
from ap.frontends import adapters
from test_array_sum import CASES

# Apple clang -O1 -fno-vectorize -fno-unroll-loops -c
# rustc --crate-type lib -C opt-level=1 -C no-vectorize-loops -C no-vectorize-slp --emit obj
IMAGES = {
    "total.c": bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000005800000000000000880100000000000058000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
340000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000038000000000000002000000000000000c001000003000000
e0010000010000000000000200000000000000000000000032000000180000000100000000001a0000051a0000000000
0200000018000000e80100000300000018020000180000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000003f0400712b010054080080d2e903012a0a4480b808010a8b290500f1a1ffff54e00308aac0035fd6
080080d2e00308aac0035fd6000000000000000000000000340000000000000200000000000000000000000000000000
00000000010000060e0000000e0100000000000000000000080000000e0200003800000000000000010000000f010000
0000000000000000005f746f74616c006c746d7031006c746d70300000000000
"""),
    "total.cpp": bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000005800000000000000880100000000000058000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
340000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000038000000000000002000000000000000c001000003000000
e0010000010000000000000200000000000000000000000032000000180000000100000000001a0000051a0000000000
0200000018000000e80100000300000018020000200000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000003f0400712b010054080080d2e903012a0a4480b808010a8b290500f1a1ffff54e00308aac0035fd6
080080d2e00308aac0035fd6000000000000000000000000340000000000000200000000000000000000000000000000
0000000001000006150000000e01000000000000000000000f0000000e0200003800000000000000010000000f010000
0000000000000000005f5f5a35746f74616c504b6969006c746d7031006c746d7030000000000000
"""),
    "total.rs": bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000005000000000000000880100000000000050000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
2c0000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000030000000000000002000000000000000b801000003000000
d8010000010000000000000200000000000000000000000032000000180000000100000000000b000000000000000000
0200000018000000e00100000300000010020000380000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000210100b4e80300aa000080d229f47ed30a4580b800000a8b291100f1a1ffff54c0035fd6000080d2
c0035fd60000000000000000000000002c00000000000002000000000000000000000000000000000000000001000006
2c0000000e0100000000000000000000260000000e0200003000000000000000010000000f0100000000000000000000
005f5f5a4e35746f74616c35746f74616c3137683730646237646465666432646133666245006c746d7031006c746d70
3000000000000000
"""),
}


class ArmChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.db = Project(self.root, adapters())
        self.binary = self.root / "total.o"

    def check(self, case, image):
        path, raw, symbol, rules, claim = case
        (self.root / path).write_bytes(raw)
        self.binary.write_bytes(image)
        return arm_object.check(self.db, path, "total.o", symbol, claim, rules)

    def test_arm_total(self):
        for case in (CASES[0], CASES[1], CASES[3]):
            image = IMAGES[case[0]]
            report = self.check(case, image)
            self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
            self.assertEqual(report["object_sha256"], digest(image))
            self.assertEqual(report["sha256"], digest(case[1]))
            self.assertEqual(report["end_to_end"], "not established")
            self.assertEqual(report["proof"]["format"], "anyproof-arm64-mach-fold-v2")
            self.assertIn("armAgreement", report["proof"]["theorem"])
        self.assertFalse((self.root / ".anyproof/contracts").exists())

    def test_arm_mismatch(self):
        _, raw, symbol, rules, claim = CASES[0]
        image = IMAGES["total.c"]
        # CPU, text offset, signed load, branch, relocation, symbol value and name.
        for i in (4, 152, 411, 420, 484, 528, image.index(b"_total")+1):
            changed = image[:i] + bytes([image[i] ^ 1]) + image[i+1:]
            text, names = arm_object.module(raw, changed, "c", symbol, claim, rules)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)
        for wrong in (image + b"extra", IMAGES["total.cpp"]):
            self.assertEqual(self.check(CASES[0], wrong)["status"], "proof_withheld")
        bad = ("total.c", raw.replace(b"+=", b"-="), symbol, rules, claim)
        self.assertEqual(self.check(bad, image)["status"], "proof_withheld")

    def test_arm_semantics(self):
        _, raw, symbol, rules, claim = CASES[0]
        text, names = arm_object.module(raw, IMAGES["total.c"], "c", symbol, claim, rules)
        for old, new in (("armPlus r8 r10", "armPlus r8 (-r10)"),
                         ("armPlus r0 4,r8,r9", "armPlus r0 8,r8,r9"), ("armMinus r9 4", "armMinus r9 1")):
            self.assertEqual(text.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), names)

    def test_arm_word_widths(self):
        _, raw, symbol, rules, claim = CASES[3]
        text, names = arm_object.module(raw, IMAGES["total.rs"], "rust", symbol, claim, rules)
        # These checks exercise wraparound outside the sum contract as well as
        # the extreme signed elements and the greatest supported slice length.
        text += """
theorem armWidths :
    armWiden (-2147483648) = -2147483648 ∧ armWiden 2147483647 = 2147483647 ∧
    armWiden 4294967295 = -1 ∧ armPlus 9223372036854775807 1 = -9223372036854775808 ∧
    armMinus 0 1 = 18446744073709551615 ∧ armBytes 4294967295 = 17179869180 := by decide
#print axioms armWidths
"""
        kernel.check_lean_module(text, names | {"armWidths"})
        for old, new in ((".signExtend 64", ".zeroExtend 64"),
                         ("BitVec.ofNat 64 n * BitVec.ofNat 64 4", "BitVec.ofNat 64 n * BitVec.ofNat 64 8"),
                         ("BitVec.ofInt 64 a + BitVec.ofInt 64 b", "BitVec.ofInt 32 a + BitVec.ofInt 32 b")):
            # Remove the concrete examples so only the universal proof can reject the mutation.
            model = text.split("theorem armWidths")[0]
            self.assertEqual(model.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(model.replace(old, new), names)

    def test_arm_freshness(self):
        check = kernel.check_lean_module
        def change(text, inventory):
            result = check(text, inventory)
            if "checkedArmObject" in inventory:
                self.binary.write_bytes(b"changed")
            return result
        with patch.object(kernel, "check_lean_module", side_effect=change):
            report = self.check(CASES[0], IMAGES["total.c"])
        self.assertEqual(report["status"], "proof_withheld")
        self.assertIn("changed during checking", report["reason"])
