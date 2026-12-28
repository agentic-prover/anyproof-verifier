"""Check direct javac array loads, including the actual increment and loop metadata."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_traversal import traversal
from test_reverse_array import backward
from test_jvm_array import CLAIM, RULES
from ap import jvm_array, kernel
from ap.core import Project, digest
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class DirectChecks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.db = Project(self.root, adapters())
        self.source = self.root / "Totals.java"
        self.image = self.root / "Totals.class"

    def compile(self, condition, options, *, reverse=False):
        body = backward("java", condition, not condition) if reverse else traversal("java", condition, not condition)
        self.source.write_bytes(body)
        subprocess.run(["javac", "--release", "17", "-proc:none", *options, self.source.name],
                       cwd=self.root, check=True, timeout=30,
                       env={"PATH": str(Path(shutil.which("javac")).parent)})
        return self.image.read_bytes()

    def check(self):
        return jvm_array.check(self.db, self.source.name, self.image.name, "Totals.total", CLAIM, RULES)

    def test_jvm_direct_array(self):
        for condition in (True, False):
            with self.subTest(condition=condition):
                image = self.compile(condition, ["-g", "-parameters"])
                report = self.check()
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["class_sha256"], digest(image))
                self.assertEqual(report["sha256"], digest(self.source.read_bytes()))
                self.assertIn("DirectCorrespondence", report["proof"]["theorem"])
                self.assertEqual(report["end_to_end"], "not established")

    def test_jvm_direct_drift(self):
        image = self.compile(True, ["-g:none"])
        inc = bytes([132, 3, 1, 167, 255, 240])
        self.assertEqual(image.count(inc), 1)
        self.image.write_bytes(image.replace(inc, bytes([132, 3, 2, 167, 255, 240])))
        report = self.check()
        self.assertEqual(report["status"], "proof_withheld")
        self.assertIn("Lean rejected", report["reason"])
        self.assertNotIn("proof", report)
        self.image.write_bytes(image)
        self.assertEqual(self.check()["status"], "kernel_checked")

    def test_jvm_reverse_array(self):
        for post, flags in [(True, ["-g", "-parameters"]), (False, ["-g:none"])]:
            image = self.compile(post, flags, reverse=True)
            report = self.check()
            self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
            self.assertEqual(report["class_sha256"], digest(image))
            self.assertEqual(report["sha256"], digest(self.source.read_bytes()))
            self.assertEqual(report["end_to_end"], "not established")
            self.assertIn("reverseSimulation", report["proof"]["theorem"])
            self.assertIn("ReverseCorrespondence", report["proof"]["theorem"])

    def test_jvm_reverse_drift(self):
        image = self.compile(True, ["-g"], reverse=True)
        # Change the exit test, decrement, load, back edge or frame independently.
        for old, new in [([158, 0, 16], [155, 0, 16]), ([132, 3, 255], [132, 3, 1]),
                         ([29, 46, 133], [3, 46, 133]), ([167, 255, 242], [167, 255, 243]),
                         ([253, 0, 5, 4, 1, 16], [253, 0, 5, 4, 1, 15])]:
            self.assertEqual(image.count(bytes(old)), 1)
            self.image.write_bytes(image.replace(bytes(old), bytes(new)))
            report = self.check()
            self.assertEqual(report["status"], "proof_withheld")
            self.assertIn("Lean rejected", report["reason"])
            self.assertNotIn("proof", report)
        self.image.write_bytes(image)
        self.source.write_bytes(traversal("java", True))
        self.assertEqual(self.check()["status"], "proof_withheld")
