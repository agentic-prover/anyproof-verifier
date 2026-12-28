"""Check reverse traversal induction and failures at the source boundary."""
from pathlib import Path
import unittest

from test_array_sum import CASES
from ap import array_sum, kernel, verified
from ap.core import digest


def backward(lang, post=False, explicit=False):
    update = "acc = acc +" if explicit else "acc +="
    if lang == "rust":
        return ("pub fn total(values: &[i32]) -> i64 { let mut acc: i64 = 0; "
                "let mut i = values.len(); while i > 0 { i -= 1; "
                f"{update} values[i] as i64; }} acc }}").encode()
    java = lang == "java"
    head = ("class Totals { public static long total(int[] values) { long acc = 0; int i = values.length;"
            if java else "long long total(const int *values, int n) { long long acc = 0; int i = n;")
    dec = "i--" if post else "--i"
    return (head + f" while (i > 0) {{ {dec}; {update} values[i]; }} return acc; }}" +
            (" }" if java else "")).encode()


class ReverseTests(unittest.TestCase):
    def test_reverse_domain(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            for post in (True, False):
                for explicit in (True, False):
                    raw = backward(lang, post, explicit)
                    self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                    with self.assertRaises(ValueError):
                        array_sum.prepare(raw, lang, symbol, claim, [])
            dec = b"i -= 1;" if lang == "rust" else b"--i;"
            raw = backward(lang)
            read = b"acc += values[i]" + (b" as i64;" if lang == "rust" else b";")
            for old, new in ((b"> 0", b">= 0"), (b"[i]", b"[0]"), (dec, b""),
                             (dec + b" " + read, read + b" " + dec)):
                self.assertIn(old, raw)
                with self.assertRaises(ValueError):
                    array_sum.recognize(raw.replace(old, new), lang, symbol)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_reverse_proof(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            raw = backward(lang, lang == "java", lang in ("cpp", "rust"))
            with self.subTest(lang=lang):
                result = verified.prove(raw, lang, symbol, claim, rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertIn("reverseContract", result["proof"]["theorem"])
                self.assertEqual(result["end_to_end"], "not established")
                with self.assertRaises(ValueError):
                    array_sum.prove(raw + b" ", lang, symbol, claim, rules, result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_reverse_reader(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            raw = backward(lang)
            fields, modifier, _ = array_sum.prepare(raw, lang, symbol, claim, rules)
            broken = raw.replace(b"-=", b"- =") if lang == "rust" else raw.replace(b"--", b"- -")
            text, names = array_sum.module(broken, lang, symbol, claim, rules, fields, modifier)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_reverse_arm(self):
        from test_arm_object import ArmChecks, IMAGES
        case = ArmChecks()
        case.setUp()
        self.addCleanup(case.doCleanups)
        for path, _, symbol, rules, claim in CASES:
            if path not in BACK_IMAGES:
                continue
            lang = verified.LANG[Path(path).suffix]
            raw = backward(lang, True, True)
            fixture = (path, raw, symbol, rules, claim)
            image = BACK_IMAGES[path]
            with self.subTest(path=path):
                report = case.check(fixture, image)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["object_sha256"], digest(image))
                self.assertEqual(report["sha256"], digest(raw))
                self.assertIn("backSimulation", report["proof"]["theorem"])
                self.assertEqual(report["end_to_end"], "not established")
                self.assertEqual(case.check(fixture, IMAGES[path])["status"], "proof_withheld")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_reverse_arm_drift(self):
        from test_arm_object import ArmChecks
        case = ArmChecks()
        case.setUp()
        self.addCleanup(case.doCleanups)
        # Reverse the writeback, replace add with sub, or change b.ne to b.eq.
        mutations = {"total.c": (0xb89fc50a, 0xb880450a), "total.cpp": (0x8b0a0000, 0xcb0a0000),
                     "total.rs": (0x54ffffa1, 0x54ffffa0)}
        for path, _, symbol, rules, claim in CASES:
            if path not in mutations:
                continue
            lang = verified.LANG[Path(path).suffix]
            raw = backward(lang)
            image = BACK_IMAGES[path]
            old, new = (word.to_bytes(4, "little") for word in mutations[path])
            self.assertEqual(image.count(old), 1)
            report = case.check((path, raw, symbol, rules, claim), image.replace(old, new))
            self.assertEqual(report["status"], "proof_withheld")
            self.assertIn("Lean rejected", report["reason"])
            self.assertNotIn("proof", report)


# Inert Mach-O bytes from clang -O1 -fno-vectorize -fno-unroll-loops and
# rustc -C opt-level=1 -C no-vectorize-loops -C no-vectorize-slp on arm64 macOS.
BACK_IMAGES = {
    "total.c": bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000006000000000000000880100000000000060000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
400000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000040000000000000002000000000000000c801000003000000
e8010000010000000000000200000000000000000000000032000000180000000100000000001a0000051a0000000000
0200000018000000f00100000300000020020000180000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000003f040071ab010054e80300aa000080d2e903012a290500910849218b081100d10ac59fb800000a8b
290500d13f0500f18cffff54c0035fd6000080d2c0035fd6000000000000000040000000000000020000000000000000
000000000000000000000000010000060e0000000e0100000000000000000000080000000e0200004000000000000000
010000000f0100000000000000000000005f746f74616c006c746d7031006c746d70300000000000
"""),
    "total.cpp": bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000006000000000000000880100000000000060000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
400000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000040000000000000002000000000000000c801000003000000
e8010000010000000000000200000000000000000000000032000000180000000100000000001a0000051a0000000000
0200000018000000f00100000300000020020000200000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000003f040071ab010054e80300aa000080d2e903012a290500910849218b081100d10ac59fb800000a8b
290500d13f0500f18cffff54c0035fd6000080d2c0035fd6000000000000000040000000000000020000000000000000
00000000000000000000000001000006150000000e01000000000000000000000f0000000e0200004000000000000000
010000000f0100000000000000000000005f5f5a35746f74616c504b6969006c746d7031006c746d7030000000000000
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
0000000000000000210100b4e80300aa000080d2081100d10979a1b80000098b210400f1a1ffff54c0035fd6000080d2
c0035fd60000000000000000000000002c00000000000002000000000000000000000000000000000000000001000006
2c0000000e0100000000000000000000260000000e0200003000000000000000010000000f0100000000000000000000
005f5f5a4e35746f74616c35746f74616c3137683730646237646465666432646133666245006c746d7031006c746d70
3000000000000000
"""),
}
