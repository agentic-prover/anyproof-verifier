"""Check signed multiplication contracts against source, JVM and ARM instructions."""
import shutil
import unittest

import test_jvm_adjust
from test_arm_adjust import OBJECTS
from test_guard_adjust import IMAGES
from test_indexed_arithmetic import CASES, update
from ap import arm_object, jvm_array, kernel, native_fill, verified


class ScaleTests(unittest.TestCase):
    def test_scale_domains(self):
        for lang, (_, symbol) in CASES.items():
            for spelling in ("*=", "= values[i] *"):
                for condition in (True, False):
                    raw = update(lang, spelling, "interval", condition)
                    *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
                    self.assertEqual(rules[-1], "fits_mul32(values, start, stop, value)")
                    self.assertEqual(claim, "values == mul_range(old(values), start, stop, value)")
                    self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                    for domain in (rules[:-1], [*rules[:-1], rules[-1].replace("mul", "add")]):
                        with self.assertRaises(ValueError):
                            native_fill.prepare(raw, lang, symbol, claim, domain)
                    with self.assertRaises(ValueError):
                        native_fill.inspect_fill(raw.replace(b"] *", b"] /"), lang, symbol)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_source(self):
        for lang, (_, symbol) in CASES.items():
            raw = update(lang, "= values[i] *", "interval", True)
            parsed = native_fill.inspect_fill(raw, lang, symbol)
            rules, claim = parsed[-2:]
            result = verified.prove(raw, lang, symbol, claim, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["end_to_end"], "not established")
            if lang == "c":
                for src, domain in ((raw, rules[:-1]), (raw.replace(b"] *", b"] +"), rules)):
                    cert = native_fill.module(src, lang, symbol, claim, domain, parsed)
                    with self.assertRaisesRegex(ValueError, "Lean rejected"):
                        kernel.check_lean_module(*cert)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_arm(self):
        # Substitute only the arithmetic word in known compiler fixtures.
        for lang, mode, image, old, new in [
            ("c", "leading", OBJECTS["c-leading-f+"], 0x0B020129, 0x1B027D29),
            ("cpp", "interval", OBJECTS["cpp-interval-f-"], 0x4B03014A, 0x1B037D4A),
            ("rust", "whole", OBJECTS["rust-whole-f-"], 0x4B020129, 0x1B027D29),
            ("rust", "interval", IMAGES["interval-f-"], 0x4B040108, 0x1B047D08),
        ]:
            with self.subTest(lang=lang, mode=mode):
                raw = update(lang, "*=", mode)
                *_, rules, claim = native_fill.inspect_fill(raw, lang, "fill")
                word = old.to_bytes(4, "little")
                self.assertEqual(image.count(word), 1)
                scaled = image.replace(word, new.to_bytes(4, "little"))
                cert = arm_object.write_module(raw, scaled, lang, "fill", claim, rules)
                self.assertNotIn("sorryAx", kernel.check_lean_module(*cert))
                if mode == "whole":
                    original = arm_object.write_module(raw, image, lang, "fill", claim, rules)
                    with self.assertRaisesRegex(ValueError, "Lean rejected"):
                        kernel.check_lean_module(*original)

    @unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
    def test_scale_jvm(self):
        compiler = test_jvm_adjust.AdjustClassTests()
        compiler.setUp()
        self.addCleanup(compiler.doCleanups)
        for compound in (True, False):
            raw = update("java", "*=" if compound else "= values[i] *")
            image = compiler.compile(raw)
            *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
            cert = jvm_array.fill_module(raw, image, "Fills.fill", claim, rules)
            self.assertNotIn("sorryAx", kernel.check_lean_module(*cert))
            if compound:
                changed = compiler.compile(raw.replace(b"*=", b"+="))
                wrong = jvm_array.fill_module(raw, changed, "Fills.fill", claim, rules)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(*wrong)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_scale_literal(self):
        # rustc 1.85, --crate-name axis, scale.rs, opt-level=1 without vectorization.
        raw = b'pub fn scale(points: &mut [i32], start: usize, stop: usize, factor: i32) {\n    for i in start..stop {\n        points[i] = points[i] * factor;\n    }\n}\n'
        image = bytes.fromhex("""
cffaedfe0c00000100000000010000000500000018020000002000000000000019000000880100000000000000000000
000000000000000000000000000000009800000000000000380200000000000098000000000000000700000007000000
04000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000
54000000000000003802000002000000d002000003000000000400800000000000000000000000005f5f6c6974657261
6c380000000000005f5f5445585400000000000000000000540000000000000008000000000000008c02000000000000
0000000000000000040000000000000000000000000000005f5f636f6e73740000000000000000005f5f444154410000
0000000000000000600000000000000018000000000000009802000003000000e8020000010000000000000000000000
00000000000000005f5f636f6d706163745f756e77696e645f5f4c440000000000000000000000007800000000000000
2000000000000000b002000003000000f002000001000000000000020000000000000000000000003200000018000000
0100000000000b0000000000000000002e00000010000000f80200000800000002000000180000000003000008000000
80030000980000000b000000500000000000000006000000060000000100000007000000010000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000005f0003eb82010054
4824829a5f0001eb42010054e90308aa087862b8087d041b087822b828050091e20309aa3f0103ebe3feff54c0035fd6
fd7bbfa9fd0300910800009008010091e00302aae20308aa000000947363616c652e7273000000000000000000000000
080000000000000003000000150000000000000000000000540000000000000400000000000000000000000000000000
500000000700002d440000000100004c400000000100003d000000000300000e00000000010000060702404400000000
8f0000000e0100000000000000000000810000000e03000060000000000000007b0000000e0200005400000000000000
6d0000000e0200005400000000000000670000000e0300006000000000000000610000000e0400007800000000000000
3d0000000f010000000000000000000001000000010000000000000000000000005f5f5a4e34636f72653970616e6963
6b696e67313870616e69635f626f756e64735f636865636b3137683466616466613931626630353662323545005f5f5a
4e3461786973357363616c653137686335386562666366363936363761383245006c746d7033006c746d7032006c5f5f
5f756e6e616d65645f32006c746d7031006c5f5f5f756e6e616d65645f31006c746d703000000000
""")
        *_, rules, claim = native_fill.inspect_fill(raw, "rust", "scale")
        cert = arm_object.write_module(raw, image, "rust", "scale", claim, rules)
        self.assertNotIn("sorryAx", kernel.check_lean_module(*cert))
        for offset in (248, 864):
            # Alter the literal section flags or point the function at the panic name.
            broken = bytearray(image)
            broken[offset] = 1
            cert = arm_object.write_module(raw, bytes(broken), "rust", "scale", claim, rules)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*cert)
