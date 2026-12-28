"""Match package and visibility using the source and class contents alone."""
import shutil
import unittest

from ap import kernel, native_fill
from test_jvm_adjust import example
from test_jvm_debug_store import DebugStores as _Stores
from test_native_fill import fixture


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class JavaPackage(unittest.TestCase):
    setUp = _Stores.setUp
    compile = _Stores.compile
    module = _Stores.module

    def test_package_identity(self):
        for raw, options in [
            (b"package org.cart;\npublic " + example("leading", True, False), ["-g", "-parameters"]),
            (b"package org.cart;\n" + fixture("java"), ["-g:none"]),
            (b"public " + fixture("java", "whole"), []),
            (b"package org.cart;\n" + fixture("java").replace(
                b"class Fills {", b"public final class Fills { private Fills() {}"), ["-g"]),
        ]:
            with self.subTest(raw=raw):
                image = self.compile(raw, *options)
                kernel.check_lean_module(*self.module(raw, image))
                parsed = native_fill.inspect_fill(raw, "java", "Fills.fill")
                kernel.check_lean_module(*native_fill.module(raw, "java", "Fills.fill", parsed[-1], parsed[-2], parsed))

    def test_package_mismatch(self):
        raw = b"package org.cart;\npublic " + fixture("java")
        image = self.compile(raw, "-g")
        descriptor = b"Lorg/cart/Fills;"
        self.assertIn(descriptor, image)
        for wrong in [
            self.compile(raw.replace(b"org.cart", b"org.shop"), "-g"),
            self.compile(raw.replace(b"public class", b"class"), "-g"),
            image.replace(descriptor, b"Lorg/shop/Fills;"),
            image.replace(b"Fills.java", b"Other.java"),
        ]:
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*self.module(raw, wrong))
        text, names = self.module(raw, image)
        # Substitute only the source bytes, leaving the proposed package intact.
        other = raw.replace(b"org.cart", b"org.shop")
        self.assertIn(str(list(raw)), text)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace(str(list(raw)), str(list(other))), names)


del _Stores
