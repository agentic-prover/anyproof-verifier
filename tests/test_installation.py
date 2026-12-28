"""Check both acceptance and refusal before connecting a proof-enabled install."""
from pathlib import Path
import os
import json
import io
import contextlib
from unittest.mock import patch
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import commands, kernel, diagnostics


class InstallationTests(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_installation_proof(self):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(commands.cli(["doctor", "--proof", "--json"]), 0)
        report = json.loads(output.getvalue())["proof_check"]
        self.assertEqual(report["correct_claim"], "kernel_checked")
        self.assertEqual(report["wrong_claim"], "proof_withheld")
        self.assertEqual(len(report["theorem_sha256"]), 64)

    def test_doctor_withholds(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(kernel, "LEAN", Path(tmp)/"missing"), \
                contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(commands.cli(["doctor", "--json"]), 0)
            self.assertEqual(commands.cli(["doctor", "--proof", "--json"]), 2)
            for line in output.getvalue().splitlines():
                self.assertEqual(json.loads(line)["proof_check"]["status"], "unavailable")
        with patch.object(kernel, "LEAN", Path(__file__)), \
                patch.object(diagnostics, "proof_health", side_effect=ValueError("check failed")), \
                contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(commands.cli(["doctor", "--proof", "--json"]), 2)
            self.assertEqual(json.loads(output.getvalue())["proof_check"]["status"], "failed")

    def test_installation_missing_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            for script in ("install.sh", "setup.sh"):
                shutil.copyfile(ROOT / script, Path(tmp) / script)
            for path in ("relative", str(Path(tmp) / "missing")):
                result = subprocess.run(["sh", Path(tmp) / "setup.sh", "--lean-home", path],
                                        env=dict(os.environ, HOME=tmp, PYTHON="/usr/bin/false", PATH="/usr/bin:/bin"),
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 2)
                self.assertRegex(result.stderr, "absolute Lean|Missing Lean executable")


if __name__ == "__main__":
    if not kernel.LEAN.is_file():
        raise SystemExit("Proof startup check requires Lean.")
    unittest.main(verbosity=2)
