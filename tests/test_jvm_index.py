"""Check compiled index sums without loading the class in AnyProof."""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import jvm_array, kernel
from ap.core import Project, digest
from ap.frontends import adapters

SOURCE = b"""class Pairs {
    public static int pairCount(int n) {
        int count = 0;
        for (int i = 0; i < n; i++) {
            count += i;
        }
        return count;
    }
}
"""
RULES = ["0 <= n <= 65536"]
CLAIM = "2 * result == n * (n - 1)"


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Lean and javac 17+ required")
class IndexClassChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        cls.db = Project(cls.root, adapters())
        cls.binary = cls.root / "Pairs.class"
        cls.source = cls.root / "Pairs.java"
        cls.source.write_bytes(SOURCE)
        cls.images = []
        for options in (["-g:none"], [], ["-g", "-parameters"]):
            subprocess.run(["javac", "--release", "17", "-proc:none", *options, "Pairs.java"],
                           cwd=cls.root, check=True, timeout=30,
                           env={"PATH": str(Path(shutil.which("javac")).parent)})
            cls.images.append(cls.binary.read_bytes())

    def check(self, image, claim=CLAIM, rules=RULES):
        self.binary.write_bytes(image)
        return jvm_array.check(self.db, "Pairs.java", "Pairs.class", "Pairs.pairCount", claim, rules)

    def test_jvm_assignment(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            path = root / "Pairs.java"
            raw = SOURCE.replace(b"count += i", b"count = count + i")
            path.write_bytes(raw)
            subprocess.run(["javac", "--release", "17", "-proc:none", "-g", "Pairs.java"],
                           cwd=root, check=True, timeout=30,
                           env={"PATH": str(Path(shutil.which("javac")).parent)})
            result = jvm_array.check(db, path.name, "Pairs.class", "Pairs.pairCount", CLAIM, RULES)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["sha256"], digest(raw))
            self.assertIn("readAssignedIndex .java", result["proof"]["theorem"])
            self.assertIn("IndexEquivalent x", result["proof"]["theorem"])
            path.write_bytes(raw.replace(b"+ i", b"- i"))
            bad = jvm_array.check(db, path.name, "Pairs.class", "Pairs.pairCount", CLAIM, RULES)
            self.assertEqual(bad["status"], "proof_withheld")

    def test_jvm_index_sum(self):
        for image, claim in zip(self.images, ("result == n * (n - 1) // 2", "result == n * (n - 1) / 2", CLAIM)):
            result = self.check(image, claim)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["class_sha256"], digest(image))
            self.assertEqual(result["sha256"], digest(SOURCE))
            self.assertEqual(result["end_to_end"], "not established")
            self.assertEqual(result["proof"]["format"], "anyproof-java-class-index-v2")
            statement = result["proof"]["theorem"].split("theorem checkedIndexClass :")[1].split(":= by")[0]
            self.assertIn("IndexEquivalent x", statement)
            self.assertIn(str(list(claim.encode())), statement)
            self.assertIn(str([list(rule.encode()) for rule in RULES]), statement)
            if "//" not in claim:
                self.assertIn("2 * r = x * (x - 1)", statement)
        self.assertFalse((self.root / ".anyproof/contracts").exists())

    def test_jvm_index_drift(self):
        image = self.images[-1]
        result = self.check(image)
        text = result["proof"]["theorem"]
        names = set(re.findall(r"^#print axioms ([\w.]+)$", text, re.M))
        # Reuse the checked source while challenging the class reader directly.
        for k, (before, after) in enumerate([
                (b"(I)I", b"(J)I"), (b"pairCount", b"pairCosts"),
                (bytes([162, 0, 13]), bytes([162, 0, 12])),
                (bytes([27, 28, 96]), bytes([27, 28, 100])),
                (bytes([132, 2, 1]), bytes([132, 1, 1])),
                (bytes([167, 255, 244]), bytes([167, 255, 245])),
                (bytes([253, 0, 4, 1, 1]), bytes([253, 0, 4, 1, 2]))]):
            self.assertEqual(image.count(before), 1)
            self.assertEqual(len(before), len(after))
            changed = "javaImage"
            for j, byte in enumerate(after):
                if byte != before[j]:
                    changed = f"({changed}.set {image.index(before)+j} {byte})"
            name = f"rejectIndex{k}"
            names.add(name)
            text += f"""set_option maxRecDepth 4096 in
theorem {name} : readIndexClass javaSource {changed} {list(b'Pairs')} {list(b'pairCount')}
    ≠ some indexCode := by decide
#print axioms {name}
"""
        kernel.check_lean_module(text, names)

    def test_jvm_index_contract_binding(self):
        result = self.check(self.images[0])
        text = result["proof"]["theorem"]
        names = set(re.findall(r"^#print axioms ([\w.]+)$", text, re.M))
        # Mutate only the compiled conclusion. Keep the source proof unchanged.
        before, statement = text.split("theorem checkedIndexClass :")
        for old, new in [(str(list(CLAIM.encode())), str(list(CLAIM.replace("- 1", "+ 1").encode()))),
                         (str(list(RULES[0].encode())), str(list(b"0 <= n <= 65537"))),
                         ("2 * r = x * (x - 1)", "2 * r = x * (x + 1)")]:
            self.assertEqual(statement.count(old), 1)
            changed = before + "theorem checkedIndexClass :" + statement.replace(old, new)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(changed, names)

    def test_jvm_index_withheld(self):
        image = self.images[0]
        changed = image.replace(bytes([27, 28, 96]), bytes([27, 28, 100]))
        for data, rules in [(changed, RULES), (image, ["0 <= n <= 65537"])]:
            result = self.check(data, rules=rules)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertNotIn("proof", result)
