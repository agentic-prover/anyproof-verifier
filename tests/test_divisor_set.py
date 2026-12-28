"""Check exact conjunctions and keep empty assumptions out of positive certificates."""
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
class JointChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.raw = update("leading", "%", False)
        (self.root / "scale.py").write_bytes(self.raw)
        self.parsed = fill.inspect_fill(self.raw, "fill")
        self.rules, self.claim = self.parsed[-2:]

    def args(self, *guards):
        return "scale.py", "fill", self.claim, self.rules[:-1]+list(guards)

    def test_joint_domain(self):
        rules = self.args("-4 <= value < 6", *(f"value != {i}" for i in range(-4, 5)))[-1]
        guard = fill.divisor_guard(self.parsed, rules)
        self.assertEqual(guard.witness, 5)
        self.assertEqual(verified.infer(self.raw, "python", "fill", rules), self.claim)
        for extra in ["stop > 1", "value != 0 or True", "value", "value == 0 and ", "True"]:
            with self.assertRaises(ValueError):
                fill.prepare(self.raw, *self.args("value > 0", extra)[1:])
        with self.assertRaises(ValueError):
            fill.prepare(self.raw, *self.args(*["value > 0"]*13)[1:])
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            unavailable = verified.check(self.db, *self.args("value < 1", "value != 0"))
            self.assertEqual(unavailable["status"], "proof_withheld")
            self.assertNotIn("proposed_requires", unavailable)
            fault = verified.check(self.db, *self.args("value < 1", "value >= 0"))
            self.assertEqual(fault["counterexample_check"], "unchecked")

    def test_joint_empty(self):
        with patch.object(kernel, "check_lean_module") as check:
            for guards in [("value > 0", "value <= 0"), ("value == 5 and value != 5",),
                           ("-1 <= value <= 1", "value != -1", "value != 0", "value != 1")]:
                result = verified.check(self.db, *self.args(*guards))
                self.assertEqual(result["category"], "inconsistent_divisor")
                self.assertEqual(result["status"], "proof_withheld")
                self.assertFalse({"counterexample", "proof", "proposed_requires"} & result.keys())
            check.assert_not_called()

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_joint_safe(self):
        args = self.args("value >= 0", "value <= 60 and value != 0")
        result = verified.check(self.db, *args)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["requires"], args[-1])
        self.assertIn("DivSet.safe", result["proof"].pop("theorem"))
        path = self.root / "saved.json"
        path.write_text(json.dumps(result))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        changed = self.args("value >= 0 and value <= 60", "value != 0")
        self.assertNotIn("replay", verified.check(self.db, *changed, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_joint_fault(self):
        args = self.args("-4 <= value <= 5", "value != 1 and value != -1")
        result = verified.check(self.db, *args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("counterexample_reason"))
        self.assertEqual(result["requires"], args[-1])
        self.assertEqual(result["counterexample"]["inputs"]["value"], 0)
        result["counterexample_proof"].pop("theorem")
        path = self.root / "fault.json"
        path.write_text(json.dumps(result))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_joint_binding(self):
        args = self.args("value >= 0", "value <= 60")
        text, names = fill.zero_module(self.raw, *args[1:], self.parsed)
        changed = text.replace(str(list(b"value <= 60")), str(list(b"value <= 61")))
        self.assertNotEqual(text, changed)
        with self.assertRaises(ValueError):
            kernel.check_lean_module(changed, names)
        # A valid nonzero witness alone cannot certify an unsafe conjunction.
        text, names = fill.module(self.raw, *args[1:], self.parsed)
        with self.assertRaises(ValueError):
            kernel.check_lean_module(text.replace(".holds (0)", ".holds (1)"), names)
