"""Bind actual javac stores to the checked source post-state."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_native_fill import fixture
from ap import jvm_array, kernel, native_fill
from ap.core import Project, digest
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class FillClassTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.db = Project(self.root, adapters())
        self.source = self.root / "Fills.java"
        self.image = self.root / "Fills.class"

    def compile(self, raw):
        self.source.write_bytes(raw)
        subprocess.run(["javac", "--release", "17", "-proc:none", "-g:none", self.source.name],
                       cwd=self.root, check=True, timeout=30,
                       env={"PATH": str(Path(shutil.which("javac")).parent)})
        return self.image.read_bytes()

    def check(self, raw):
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        return jvm_array.check(self.db, self.source.name, self.image.name, "Fills.fill", claim, rules)

    def test_jvm_fill(self):
        cached = (b"class Fills { public static void fill(int[] a, int value) { "
                  b"for (int i=0, n=a.length; i<n; i++) a[i]=value; } }")
        for raw in [cached, fixture("java", "whole", True), fixture("java", "leading"),
                    fixture("java", "interval", True)]:
            with self.subTest(raw=raw):
                image = self.compile(raw)
                result = self.check(raw)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["class_sha256"], digest(image))
                self.assertEqual(result["sha256"], digest(raw))
                self.assertEqual(result["end_to_end"], "not established")
                self.assertEqual(result["proof"]["format"], "anyproof-java-class-fill-v1")
                self.assertIn("FillClassMeaning layout", result["proof"]["theorem"])

    def test_jvm_utility_fill(self):
        raw = fixture("java").replace(b"class Fills {", b"public final class Fills { "
            b"private Fills() {} /** Update just the selected interval. */")
        self.compile(raw)
        report = self.check(raw)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        for before, after in [(b"() {}", b"() { throw new Error(); }"),
                              (b"Update", br"\u002a\u002f Update"),
                              (b"Update", b"*/ static { int x = 1; } /** Update")]:
            with self.assertRaises(ValueError):
                native_fill.inspect_fill(raw.replace(before, after), "java", "Fills.fill")
        # Even a compromised proposal cannot hide a new executable initializer.
        altered = raw.replace(b"Update", b"*/ static { int x = 1; } /** Update")
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        text, inventory = jvm_array.fill_module(raw, self.image.read_bytes(), "Fills.fill", claim, rules)
        self.assertIn(str(list(raw)), text)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace(str(list(raw)), str(list(altered))), inventory)

    def test_jvm_fill_drift(self):
        raw = fixture("java")
        image = self.compile(raw)
        # Compiles and type-checks, but stores start instead of the requested value.
        other = self.compile(raw.replace(b"[i] = value", b"[i] = start"))
        self.assertNotEqual(image, other)
        self.source.write_bytes(raw)
        result = self.check(raw)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("Lean rejected", result["reason"])
        self.assertNotIn("proof", result)
