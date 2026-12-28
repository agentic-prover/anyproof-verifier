"""Check javac metadata without loading a class or treating debug names as code."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_jvm_adjust import example
from test_native_fill import fixture
from ap import jvm_array, kernel, native_fill


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class DebugStores(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def compile(self, raw, *options):
        (self.root / "Fills.java").write_bytes(raw)
        subprocess.run(["javac", "--release", "17", "-proc:none", *options, "Fills.java"],
                       cwd=self.root, check=True, timeout=30,
                       env={"PATH": str(Path(shutil.which("javac")).parent)})
        return (self.root / "Fills.class").read_bytes()

    def module(self, raw, image):
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        return jvm_array.fill_module(raw, image, "Fills.fill", claim, rules)

    def test_debug_store_layouts(self):
        utility = fixture("java").replace(b"class Fills {", b"public final class Fills { private Fills() {}")
        for raw, options in [
            (fixture("java", "whole", True), []),
            (utility, ["-g", "-parameters"]),
            (fixture("java", "leading"), ["-g:vars"]),
            (example("cached", True, False), ["-g", "-parameters"]),
            (example("live", False, True), ["-g"]),
            (example("leading", True, True), ["-g:none", "-parameters"]),
            (example("interval", False, False), ["-g", "-parameters"]),
        ]:
            with self.subTest(raw=raw, options=options):
                text, names = self.module(raw, self.compile(raw, *options))
                self.assertIn("storeDebug", text)
                kernel.check_lean_module(text, names)

    def test_debug_store_drift(self):
        raw = example("interval", True, True)
        image = self.compile(raw, "-g", "-parameters")
        kernel.check_lean_module(*self.module(raw, image))
        # A constant pool label with the wrong name, an invalid constructor
        # line offset, and a valid class whose update uses a different opcode.
        for old, new in [(b"Fills.java", b"Other.java"), (b"start", b"other"),
                         (b"LocalVariableTable", b"LocalVariableTablx"),
                         (b"StackMapTable", b"StackMapTablx"),
                         (bytes([0,0,0,6,0,1,0,0,0,1]), bytes([0,0,0,6,0,1,0,2,0,1]))]:
            with self.subTest(old=old):
                self.assertIn(old, image)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(*self.module(raw, image.replace(old, new, 1)))
        other = self.compile(raw.replace(b"-=", b"+="), "-g", "-parameters")
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*self.module(raw, other))
