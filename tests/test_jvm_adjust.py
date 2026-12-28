"""Compare Java source semantics with exact javac images, without loading classes."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_indexed_arithmetic import update
from ap import jvm_array, kernel, native_fill
from ap.core import Project, digest
from ap.frontends import adapters


def example(layout, compound, subtract):
    sign = "-" if subtract else "+"
    spelling = sign + "=" if compound else "= values[i] " + sign
    mode = "whole" if layout in ("live", "cached") else layout
    raw = update("java", spelling, mode, not compound and layout != "cached")
    if layout == "cached":
        raw = raw.replace(b"i = 0;", b"i = 0, n = values.length;").replace(b"< values.length", b"< n")
    return raw


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class AdjustClassTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.source = self.root / "Fills.java"
        self.binary = self.root / "Fills.class"
        self.db = Project(self.root, adapters())

    def compile(self, raw):
        self.source.write_bytes(raw)
        subprocess.run(["javac", "--release", "17", "-proc:none", "-g:none", self.source.name],
                       cwd=self.root, check=True, timeout=30,
                       env={"PATH": str(Path(shutil.which("javac")).parent)})
        return self.binary.read_bytes()

    def test_jvm_adjust_layouts(self):
        for layout in ("leading", "interval", "live", "cached"):
            for compound in (True, False):
                with self.subTest(layout=layout, compound=compound):
                    raw = example(layout, compound, compound == (layout in ("leading", "live")))
                    image = self.compile(raw)
                    fields, *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
                    self.assertEqual("cache" in fields, layout == "cached")
                    text, names = jvm_array.fill_module(raw, image, "Fills.fill", claim, rules)
                    self.assertIn("JAdjustMeaning", text)
                    self.assertNotIn("sorryAx", kernel.check_lean_module(text, names))

    def test_jvm_adjust_drift(self):
        raw = example("leading", True, False)
        image = self.compile(raw)
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        args = self.db, self.source.name, self.binary.name, "Fills.fill", claim, rules
        result = jvm_array.check(*args)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["proof"]["format"], "anyproof-java-class-adjust-v1")
        self.assertEqual(result["end_to_end"], "not established")
        self.assertEqual(result["sha256"], digest(raw))
        self.assertEqual(result["class_sha256"], digest(image))
        self.assertNotIn("save_args", result)
        self.compile(example("leading", True, True))
        self.source.write_bytes(raw)
        self.assertEqual(jvm_array.check(*args)["status"], "proof_withheld")
        self.binary.write_bytes(image)
        self.assertEqual(jvm_array.check(*args[:-1], rules[:-1])["status"], "proof_withheld")
        for old, new in [(bytes([92,46]), bytes([89,46])),
                         (bytes([162,0,16]), bytes([162,0,15])),
                         (bytes([0,4,0,4,0,0,0,21]), bytes([0,3,0,4,0,0,0,21]))]:
            self.assertEqual(image.count(old), 1)
            text, names = jvm_array.fill_module(raw, image.replace(old, new), "Fills.fill", claim, rules)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)
