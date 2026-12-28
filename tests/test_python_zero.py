"""A CPython fault trace is separate from a successful list contract."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_python_adjust import update
from ap import contracts, fill, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12),
                     "CPython 3.12 only")
class ZeroChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.file = self.root / "scale.py"

    def example(self, mode="interval", op="//", aug=True):
        raw = update(mode, op, aug)
        self.file.write_bytes(raw)
        *_, rules, claim = fill.inspect_fill(raw, "fill")
        return self.file.name, "fill", claim, rules[:-1]

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_zero_trace(self):
        for mode, op, aug in [("whole", "//", False), ("leading", "%", True),
                              ("interval", "//", True), ("interval", "%", False)]:
            name, symbol, claim, rules = self.example(mode, op, aug)
            result = verified.check(self.db, name, symbol, None, rules)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result["claim"], claim)
            self.assertEqual(result["counterexample_check"], "kernel_checked", result.get("counterexample_reason"))
            self.assertIn("faultTraceSound", result["counterexample_proof"]["theorem"])
            self.assertNotIn("save_args", result)
            self.assertNotIn("proof", result)
            env = {}
            exec(compile(self.file.read_bytes(), "<reviewed division loop>", "exec"), env)
            args = result["counterexample"]["inputs"]
            with self.assertRaises(ZeroDivisionError):
                env["fill"](**args)
            self.assertEqual(args["values"], [7])
            if mode == "whole":
                args["values"] = []
            else:
                args["stop"] = 0
            self.assertIsNone(env["fill"](**args))

    def test_zero_withheld(self):
        name, symbol, claim, rules = self.example()
        missing = verified.check(self.db, name, symbol)
        self.assertEqual(missing["category"], "array_input_scope")
        self.assertEqual(missing["proposed_requires"], rules+["value != 0 or start == stop"])
        self.assertNotIn("counterexample", missing)
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            unchecked = verified.check(self.db, name, symbol, claim, rules)
            self.assertEqual(unchecked["counterexample_check"], "unchecked")
            self.assertNotIn("counterexample_proof", unchecked)
        for wrong, domain in [(claim, rules[:-1]), (claim.replace("//", "%"), rules),
                              (claim, rules + ["value > 0"])]:
            result = verified.check(self.db, name, symbol, wrong, domain)
            self.assertNotIn("counterexample", result)
        with patch.object(kernel, "check_lean_module", side_effect=lambda *_: self.file.write_bytes(b"")):
            changed = verified.check(self.db, name, symbol, claim, rules)
            self.assertIn("changed", changed["reason"])
            self.assertNotIn("counterexample_proof", changed)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_zero_drift(self):
        _, symbol, claim, rules = self.example()
        raw = self.file.read_bytes()
        parsed = fill.inspect_fill(raw, symbol)
        text, names = fill.zero_module(raw, symbol, claim, rules, parsed)
        for old, new in [("(122, 15)", "(122, 19)"), ("(122, 15)", "(122, 13)"),
                         (str(list(raw)), str(list(raw.replace(b"//=", b"%=")))),
                         (str([list(r.encode()) for r in rules]), "[]")]:
            self.assertIn(old, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), names)
        # A truncated search and an unrelated failing opcode cannot prove this site.
        tests = """
open AnyProof.Flow
theorem rejectTrace :
    faultTrace (pyUpdateMachine .whole .floorDiv true 0 1 0)
      (pyZeroSite (pyUpdateWords .whole .floorDiv true) 15) 1 (0,[7],none,[]) = false ∧
    faultTrace (pyUpdateMachine .whole .floorDiv true 0 1 0)
      (pyZeroSite (pyUpdateWords .whole .floorDiv true) 19) 24 (0,[7],none,[]) = false := by decide
#print axioms rejectTrace
"""
        kernel.check_lean_module(text + tests, names | {"rejectTrace"})

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_zero_replay(self):
        args = self.example("leading", "%", False)
        result = verified.check(self.db, *args)
        path = self.root / "witness.json"
        result["counterexample_proof"].pop("theorem")
        path.write_text(json.dumps(result))
        replay = verified.check(self.db, *args, replay_path=path.name)
        self.assertIn("replay", replay, replay.get("reason"))
        self.assertEqual(replay["status"], "proof_withheld")
        self.assertEqual(replay["counterexample_check"], "kernel_checked")
        result["counterexample"]["inputs"]["value"] = False
        path.write_text(json.dumps(result))
        self.assertNotIn("replay", verified.check(self.db, *args, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_zero_stored(self):
        name, symbol, claim, rules = self.example()
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        before = contracts.file_for(self.db, name).read_bytes()
        plan = planner.source_plan(self.db, name, symbol, claim)
        report = contracts.source_proof(self.db, **plan["certify_args"])
        self.assertEqual(report["counterexample_check"], "kernel_checked")
        self.assertEqual(report["proposed_requires"], rules+["value != 0 or start == stop"])
        self.assertNotIn("save_args", report)
        self.assertEqual(before, contracts.file_for(self.db, name).read_bytes())
