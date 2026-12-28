"""Native indexed traversal, including overflow and rejected source mutations."""
from pathlib import Path
import unittest

from test_array_sum import CASES
from ap import array_sum, kernel, verified


def traversal(lang, condition=False, explicit=False, narrow=False):
    update = "acc = acc +" if explicit else "acc +="
    if lang == "rust":
        head = "let mut i = 0; while i < values.len()" if condition else "for i in 0..values.len()"
        ty, cast, result = ("i32", "", "acc as i64") if narrow else ("i64", " as i64", "acc")
        inc = " i += 1;" if condition else ""
        return (f"pub fn total(values: &[i32]) -> i64 {{ let mut acc: {ty} = 0; "
                f"{head} {{ {update} values[i]{cast};{inc} }} {result} }}").encode()
    java = lang == "java"
    ty = "int" if narrow else "long" if java else "long long"
    prefix = ("class Totals { public static long total(int[] values)" if java else
              "long long total(const int *values, int n)")
    bound = "values.length" if java else "n"
    head = f"int i = 0; while (i < {bound})" if condition else f"for (int i = 0; i < {bound}; i++)"
    inc = " ++i;" if condition else ""
    return (f"{prefix} {{ {ty} acc = 0; {head} {{ {update} values[i];{inc} }} return acc; }}" +
            (" }" if java else "")).encode()


class TraversalTests(unittest.TestCase):
    def test_traversal_inference(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            for condition in (True, False):
                for explicit in (True, False):
                    raw = traversal(lang, condition, explicit)
                    with self.subTest(lang=lang, raw=raw):
                        self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                        with self.assertRaises(ValueError):
                            verified.infer(raw, lang, symbol, [])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_traversal_proofs(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            for condition in (True, False):
                raw = traversal(lang, condition, not condition)
                with self.subTest(lang=lang, raw=raw):
                    result = verified.prove(raw, lang, symbol, claim, rules)
                    self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                    self.assertIn("acceptsTraversal", result["proof"]["theorem"])
                    self.assertEqual(result["end_to_end"], "not established")
                    with self.assertRaises(ValueError):
                        verified.prove(traversal(lang, not condition), lang, symbol, claim, rules, replay=result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_traversal_overflow(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            raw = traversal(lang, True, True, True)
            with self.subTest(lang=lang):
                report = verified.prove(raw, lang, symbol, claim, rules)
                self.assertEqual(report["status"], "proof_withheld")
                self.assertEqual(report["counterexample_check"], "kernel_checked")
                self.assertEqual(report["counterexample"]["inputs"]["values"], [2147483647, 1])
                self.assertNotIn("proof", report)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_traversal_binding(self):
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            raw = traversal(lang, True)
            fields, modifier, _ = array_sum.prepare(raw, lang, symbol, claim, rules)
            mutations = [(b"[i]", b"[0]"), (b"i <", b"i <="), (b"acc +=", b"acc -="),
                         (b"i += 1", b"i += 2") if lang == "rust" else (b"++i", b"i += 2")]
            for old, new in mutations:
                self.assertIn(old, raw)
                changed = raw.replace(old, new)
                with self.assertRaises(ValueError):
                    array_sum.recognize(changed, lang, symbol)
            text, names = array_sum.module(raw.replace(b"[i]", b"[0]"), lang, symbol, claim,
                                           rules, fields, modifier)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_traversal_object(self):
        from test_arm_object import ArmChecks, IMAGES
        case = ArmChecks()
        case.setUp()
        self.addCleanup(case.doCleanups)
        for path, _, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            if lang == "java":
                continue
            with self.subTest(lang=lang):
                raw = traversal(lang, True, True)
                result = case.check((path, raw, symbol, rules, claim), IMAGES[path])
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertIn("acceptsTraversal", result["proof"]["theorem"])
                self.assertIn("armAgreement", result["proof"]["theorem"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_traversal_rust_object(self):
        from test_arm_object import ArmChecks
        case = ArmChecks()
        case.setUp()
        self.addCleanup(case.doCleanups)
        # rustc 1.85.0, arm64 macOS, opt-level=1, loop and SLP vectorization disabled.
        # The complete image is checked as data. The tests never load it.
        image = bytes.fromhex("""
cffaedfe0c00000100000000010000000400000068010000002000000000000019000000e80000000000000000000000
000000000000000000000000000000004000000000000000880100000000000040000000000000000700000007000000
02000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
200000000000000088010000020000000000000000000000000400800000000000000000000000005f5f636f6d706163
745f756e77696e645f5f4c4400000000000000000000000020000000000000002000000000000000a801000003000000
c8010000010000000000000200000000000000000000000032000000180000000100000000000b000000000000000000
0200000018000000d00100000300000000020000380000000b0000005000000000000000020000000200000001000000
030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000080080d2a10000b4094480b80801098b210400f1a1ffff54e00308aac0035fd60000000000000000
20000000000000020000000000000000000000000000000000000000010000062c0000000e0100000000000000000000
260000000e0200002000000000000000010000000f0100000000000000000000005f5f5a4e35746f74616c35746f7461
6c3137683730646237646465666432646133666245006c746d7031006c746d703000000000000000
""")
        path, _, symbol, rules, claim = CASES[3]
        args = (path, traversal("rust", True, True), symbol, rules, claim)
        result = case.check(args, image)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertIn("sliceAgreement", result["proof"]["theorem"])
        # Replace the accumulator addition with subtraction.
        altered = image.replace(bytes.fromhex("0801098b"), bytes.fromhex("080109cb"))
        self.assertNotEqual(image, altered)
        rejected = case.check(args, altered)
        self.assertEqual(rejected["status"], "proof_withheld")
        self.assertNotIn("proof", rejected)
