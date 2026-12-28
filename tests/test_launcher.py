"""Exercise real launcher changes only in a temporary home."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class LauncherTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.cli = self.home / ".local/bin/anyproof"
        self.old = self.home / "old installation"
        self.new = self.home / "next 'version'"
        for root in (self.old, self.new):
            (root / ".venv/bin").mkdir(parents=True)
            (root / ".venv/bin/python").symlink_to(sys.executable)
            for name in ("ap.sh", "link-cli.sh"):
                shutil.copyfile(Path(__file__).resolve().parents[1] / name, root / name)
            (root / "anyproof.py").write_text("import sys\nprint(__file__, sys.argv[1])\n")

    def link(self, root, *args, ok=True):
        result = subprocess.run(["sh", root / "link-cli.sh", *args], cwd=self.home,
                                env=dict(os.environ, HOME=str(self.home)), capture_output=True)
        self.assertEqual(result.returncode == 0, ok, result.stderr)

    def active(self, root):
        result = subprocess.check_output([self.cli, "two words"], text=True)
        self.assertEqual(result.strip(), str(root.resolve() / "anyproof.py") + " two words")

    def test_launcher_lifecycle(self):
        self.link(self.old)
        self.link(self.old)
        self.active(self.old)
        self.link(self.new, ok=False)
        self.link(self.new, "--switch-from", self.old)
        self.active(self.new)
        self.link(self.old, "--remove", ok=False)
        self.link(self.old, "--switch-from", self.new)
        self.active(self.old)
        self.link(self.old, "--remove")
        self.assertFalse(self.cli.exists())
        self.assertTrue((self.new / "anyproof.py").exists())
        self.assertEqual(list(self.cli.parent.iterdir()), [])

    def test_launcher_refusals(self):
        self.link(self.new, "--switch-from", self.old, ok=False)
        self.link(self.old)
        self.link(self.new, "--switch-from", "relative", ok=False)
        self.link(self.new, "--switch-from", self.new, ok=False)
        self.active(self.old)
        original = self.cli.read_bytes()
        other = self.home / "other"
        self.cli.rename(other)
        self.cli.symlink_to(other)
        self.link(self.old, "--remove", ok=False)
        self.link(self.new, "--switch-from", self.old, ok=False)
        self.assertTrue(self.cli.is_symlink())
        self.cli.unlink()
        os.link(other, self.cli)
        self.link(self.old, "--remove", ok=False)
        self.assertEqual(other.read_bytes(), original)
        self.cli.unlink()
        self.cli.write_bytes(original + b"# customized")
        self.link(self.new, "--switch-from", self.old, ok=False)
        self.link(self.old, "--remove", ok=False)
        self.assertEqual(self.cli.read_bytes(), original + b"# customized")
