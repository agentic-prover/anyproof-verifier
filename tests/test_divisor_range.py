"""Exercise caller domains independently of the inferred weakest guard."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_python_adjust import update
from ap import fill, kernel, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12),
                     "CPython 3.12 only")
class DivisorTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.raw = update("interval", "//", True)
        (self.root / "scale.py").write_bytes(self.raw)
        self.parsed = fill.inspect_fill(self.raw, "fill")
        self.rules, self.claim = self.parsed[-2:]

    def args(self, guard):
        return "scale.py", "fill", self.claim, self.rules[:-1]+[guard]

    def test_divisor_domains(self):
        for guard in ["value > 0", "value != 0", "0 < value", "value <= -1",
                      "1 <= value <= 9999999999", "value == -1", "10 >= value > 2"]:
            args = self.args(guard)
            self.assertEqual(verified.infer(self.raw, "python", "fill", args[-1]), self.claim)
        for guard in ["value >= 0", "value != 2", "-10 < value <= 1", "0 == value"]:
            with self.assertRaises(fill.MissingDivisor):
                fill.prepare(self.raw, *self.args(guard)[1:])
        for guard in ["value", "start > 0", "value >= 01", "value > 99999999999",
                      "value > 0 or True", "1 < value < 2", "1 == value == 3", "value > -0"]:
            with self.assertRaises(ValueError) as error:
                fill.prepare(self.raw, *self.args(guard)[1:])
            self.assertNotIsInstance(error.exception, fill.MissingDivisor)

    def test_divisor_unavailable(self):
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            result = verified.check(self.db, *self.args("value > 0"))
            self.assertEqual(result["status"], "proof_withheld")
            self.assertIn("offline", result["reason"])
            self.assertNotIn("proposed_requires", result)
            fault = verified.check(self.db, *self.args("value >= 0"))
            self.assertEqual(fault["counterexample_check"], "unchecked")
            self.assertNotIn("counterexample_proof", fault)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_divisor_proof(self):
        args = self.args("-9999999999 <= value < 0")
        result = verified.check(self.db, *args)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["requires"], args[-1])
        result["proof"].pop("theorem")
        path = self.root / "certificate.json"
        path.write_text(json.dumps(result))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        self.assertNotIn("replay", verified.check(self.db, *self.args("value < 0"), replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_divisor_fault(self):
        args = self.args("-3 <= value <= 7")
        result = verified.check(self.db, *args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("counterexample_reason"))
        self.assertNotIn("proposed_requires", result)
        self.assertEqual(result["requires"], args[-1])
        result["counterexample_proof"].pop("theorem")
        path = self.root / "fault.json"
        path.write_text(json.dumps(result))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        self.assertNotIn("replay", verified.check(self.db, *self.args("value > 0"), replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_divisor_drift(self):
        args = self.args("value > 0")
        text, names = fill.module(self.raw, *args[1:], self.parsed)
        for changed in [text.replace("some (.gt, (0))", "some (.ge, (0))"),
                        text.replace(str(list(b"value > 0")), str(list(b"value > 1")))]:
            self.assertNotEqual(text, changed)
            with self.assertRaises(ValueError):
                kernel.check_lean_module(changed, names)
        # A faulty frontend routing a zero-admitting guard to the positive branch
        # must fail even with a valid nonzero witness and matching rendered bytes.
        text, names = fill.module(self.raw, *self.args("value >= 0")[1:], self.parsed)
        with self.assertRaises(ValueError):
            kernel.check_lean_module(text.replace(".holds (0)", ".holds (1)"), names)
