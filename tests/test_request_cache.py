"""Check the lifetime and exact key of request-local checker results."""
from pathlib import Path
import os
import tempfile
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel


class RequestTests(unittest.TestCase):
    def test_checker_content_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "lean"
            lean.write_bytes(b"checker fixture")
            source = root / "rule.lean"
            source.write_bytes(b"old")
            with patch.object(contracts, "__file__", str(root / "contracts.py")), patch.object(kernel, "LEAN", lean):
                start = contracts.checker_revision()
                source.chmod(0o600)
                self.assertEqual(contracts.checker_revision(), start)
                stamp = source.stat()
                source.write_bytes(b"new")
                os.utime(source, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                self.assertNotEqual(contracts.checker_revision(), start)
                source.unlink()
                self.assertNotEqual(contracts.checker_revision(), start)

    def test_request_isolation(self):
        @kernel.proof_request
        def run():
            first = kernel.check_lean_module("A", {"x"})
            first.append("untrusted")
            self.assertEqual(kernel.check_lean_module("A", {"x"}), ["propext"])
            kernel.check_lean_module("A", {"y"})
            kernel.check_lean_module("B", {"x"})

        with patch.object(contracts, "checker_revision", return_value=(1,)), patch.object(
                kernel, "_check_lean_module", side_effect=lambda *_: ["propext"]) as check:
            run()
            self.assertEqual(check.call_count, 3)
            run()
            self.assertEqual(check.call_count, 6)
            kernel.check_lean_module("A", {"x"})
            self.assertEqual(check.call_count, 7)

    def test_request_drift(self):
        @kernel.proof_request
        def run():
            def check():
                return kernel.check_lean_module("A", {"x"})
            with self.assertRaises(ValueError):
                check()
            self.assertEqual(check(), [])
            with self.assertRaises(kernel.CheckerUnavailable):
                check()
            with self.assertRaises(kernel.CheckerUnavailable):
                check()

        with patch.object(contracts, "checker_revision", side_effect=[
                (1,), (1,), (1,), (2,), (3,), FileNotFoundError()]), patch.object(
                    kernel, "_check_lean_module", side_effect=[ValueError("rejected"), [], []]) as lean:
            run()
            self.assertEqual(lean.call_count, 3)
        self.assertIsNone(kernel._request_proofs.get())
