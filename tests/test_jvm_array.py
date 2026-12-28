"""Exercise javac output without loading supplied classes into the verifier."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import jvm_array, kernel
from ap.core import Project, digest
from ap.frontends import adapters


SOURCE = b"""class Totals {
    public static long total(int[] values) {
        long sum = 0;
        for (int value : values) {
            sum += value;
        }
        return sum;
    }
}
"""
CLAIM = "result == sum(values)"
RULES = ["values != null"]


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Lean and javac 17+ required")
class JavaClassChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "Totals.java").write_bytes(SOURCE)
            subprocess.run(["javac", "--release", "17", "-proc:none", "-g:none", "Totals.java"],
                           cwd=folder, check=True, timeout=30,
                           env={"PATH": str(Path(shutil.which("javac")).parent)})
            cls.image = (folder / "Totals.class").read_bytes()
            cls.variants = []
            for options in ([], ["-g", "-parameters"]):
                subprocess.run(["javac", "--release", "17", "-proc:none", *options, "Totals.java"],
                               cwd=folder, check=True, timeout=30,
                               env={"PATH": str(Path(shutil.which("javac")).parent)})
                cls.variants.append((folder / "Totals.class").read_bytes())

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.db = Project(self.root, adapters())
        self.source = self.root / "Totals.java"
        self.source.write_bytes(SOURCE)
        self.binary = self.root / "Totals.class"
        self.binary.write_bytes(self.image)

    def check(self):
        return jvm_array.check(self.db, "Totals.java", "Totals.class", "Totals.total", CLAIM, RULES)

    def test_jvm_total(self):
        result = self.check()
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["class_sha256"], digest(self.image))
        self.assertEqual(result["sha256"], digest(SOURCE))
        self.assertEqual(result["end_to_end"], "not established")
        self.assertIn("JVMCorrespondence", result["proof"]["theorem"])
        self.assertFalse((self.root / ".anyproof/contracts").exists())

    def test_jvm_metadata(self):
        for image in self.variants:
            self.assertNotEqual(image, self.image)
            self.assertIn(b"LineNumberTable", image)
            self.assertIn(b"SourceFile", image)
            text, names = jvm_array.module(SOURCE, image, "Totals.total", CLAIM, RULES)
            kernel.check_lean_module(text, names)

    def test_jvm_attribute_boundaries(self):
        image = self.variants[1]
        self.assertIn(b"LocalVariableTable", image)
        self.assertIn(b"MethodParameters", image)
        # Prove rejection by the parser itself. A resource limit or an
        # unrelated elaboration failure must never count as a rejection.
        text, _ = jvm_array.module(SOURCE, image, "Totals.total", CLAIM, RULES)
        text = text.split("theorem checkedJavaClass")[0].rsplit("set_option", 1)[0]
        changes = [(b"LineNumberTable", b"FakeNumberTable"),
                   (b"MethodParameters", b"MethodParameterX"),
                   (b"Totals.java", b"OtherS.java"),
                   (b"\x00\x00\x00\x26\x09\x40", b"\x00\x00\x00\x25\x09\x40"),
                   (b"\x1f\xad\x00\x00", b"\x1f\xad\x00\x01"),
                   (b"\x2a\xb7\x00\x01\xb1", b"\x2a\xb7\x00\x02\xb1"),
                   (b"\x00\x00\x00\x15\x00\x02\xff", b"\x00\x00\x00\x16\x00\x02\xff")]
        cases = [image[:-1], image+b"extra"]
        for old, new in changes:
            self.assertEqual(image.count(old), 1)
            cases.append(image.replace(old, new))
        names = set()
        for i, changed in enumerate(cases):
            name = f"invalidImage{i}"
            names.add(name)
            text += (f"set_option maxRecDepth 4096 in\ntheorem {name} : "
                     f"decodeJava {list(changed)} inputNames true = none := by decide\n"
                     f"#print axioms {name}\n")
        kernel.check_lean_module(text, names)

    def test_jvm_mismatch(self):
        for old, new in ((b"Totals", b"OtherS"), (b"([I)J", b"([I)I"),
                         (bytes([133,97,64]), bytes([133,101,64])),
                         (bytes([162,0,21]), bytes([162,0,20])),
                         (bytes([167,255,234]), bytes([167,255,235]))):
            self.assertEqual(self.image.count(old), 1)
            changed = self.image.replace(old, new)
            text, names = jvm_array.module(SOURCE, changed, "Totals.total", CLAIM, RULES)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)
        self.binary.write_bytes(self.image + b"extra")
        self.assertEqual(self.check()["status"], "proof_withheld")
        self.binary.write_bytes(self.image)
        self.source.write_bytes(SOURCE.replace(b"+=", b"-="))
        self.assertEqual(self.check()["status"], "proof_withheld")

    def test_jvm_semantics(self):
        text, names = jvm_array.module(SOURCE, self.image, "Totals.total", CLAIM, RULES)
        for old, new in (("checkedAdd64 b y", "checkedAdd64 b (-y)"),
                         ("if j ≥ n", "if j > n"), ("ys[j]?", "ys[j+1]?")):
            self.assertEqual(text.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), names)

    def test_jvm_freshness(self):
        check = kernel.check_lean_module
        def change(text, inventory):
            result = check(text, inventory)
            if "checkedJavaClass" in inventory:
                self.binary.write_bytes(b"changed")
            return result
        with patch.object(kernel, "check_lean_module", side_effect=change):
            report = self.check()
        self.assertEqual(report["status"], "proof_withheld")
        self.assertIn("changed during checking", report["reason"])
        self.binary.unlink()
        self.binary.symlink_to(self.source)
        self.assertEqual(self.check()["status"], "proof_withheld")
