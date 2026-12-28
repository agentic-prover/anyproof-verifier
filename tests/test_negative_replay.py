"""Untrusted JSON is evidence to compare, never executable proof input."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_array_sum import CASES, narrow
from test_index_step import CLAIM, source
from test_indexed_arithmetic import update
from ap import kernel, verified
from ap.core import Project, digest
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class NegativeReplay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.path = self.root / "witness.json"

    def replay(self, args, report):
        self.path.write_text(json.dumps(report))
        with patch.object(verified.z3, "Solver", side_effect=AssertionError("unexpected search")):
            return verified.check(self.db, *args, replay_path=self.path.name)

    def array(self):
        (self.root / "fill.rs").write_bytes(update("rust", "*="))
        args = ("fill.rs", "fill", "values == mul_range(old(values), start, stop, value)",
                ["start <= stop <= len(values)", "-46341 <= each(values, start, stop) <= 0", "-46341 <= value <= 0"])
        report = verified.check(self.db, *args)
        self.assertEqual(report["counterexample_check"], "kernel_checked")
        return args, report

    def assert_replayed(self, args, report):
        result = self.replay(args, report)
        self.assertIn("replay", result, result.get("reason"))
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertEqual(result["counterexample"], report["counterexample"])
        self.assertEqual(result["counterexample_proof"]["theorem_sha256"],
                         report["counterexample_proof"]["theorem_sha256"])
        self.assertNotIn("save_args", result)
        self.assertNotIn("proof", result)

    def reject(self, args, report):
        result = self.replay(args, report)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertFalse({"replay", "counterexample_proof", "counterexample_check", "save_args"} & result.keys())

    def test_negative_array_replay(self):
        args, report = self.array()
        self.assert_replayed(args, report)
        report["counterexample_proof"].pop("theorem")
        self.assert_replayed(args, report)
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            self.reject(args, report)

    def test_negative_sum_replay(self):
        name, raw, symbol, rules, claim = CASES[1]
        (self.root / name).write_bytes(narrow(raw))
        args = (name, symbol, claim, rules)
        report = verified.check(self.db, *args)
        self.assertEqual(report["category"], "array_overflow")
        self.assert_replayed(args, report)
        report["counterexample"]["inputs"]["values"][1] = True
        self.reject(args, report)

    def test_negative_index_replay(self):
        (self.root / "count.c").write_bytes(source("c"))
        args = ("count.c", "count", CLAIM, ["0 <= n <= 65537"])
        report = verified.check(self.db, *args)
        self.assertEqual(report["category"], "index_sum_overflow")
        self.assert_replayed(args, report)
        for value in (True, 65537.0, "65537", 2**32, 65536):
            report["counterexample"]["inputs"]["n"] = value
            self.reject(args, report)

    def test_negative_binding(self):
        args, report = self.array()
        with patch.object(kernel, "check_lean_module") as run:
            for key, value in [("claim", "result == 0"), ("symbol", "other"), ("requires", []),
                               ("language", "java"), ("sha256", "0"*64), ("status", "kernel_checked"),
                               ("proof", {}), ("save_args", {}), ("counterexample_check", "unchecked")]:
                self.reject(args, {**report, key: value})
            self.reject((*args[:2], None, args[3]), report)
            self.reject((*args[:3], args[3][::-1]), report)
            self.path.write_text(json.dumps(report).replace('"index": 0', '"index": 1, "index": 0'))
            result = verified.check(self.db, *args, replay_path=self.path.name)
            self.assertIn("Duplicate", result["reason"])
            (self.root / "fill.rs").write_bytes(update("rust", "+="))
            self.reject(args, report)
            run.assert_not_called()

    def test_negative_tamper(self):
        args, report = self.array()
        original = report["counterexample_proof"]["theorem"]
        for key, value in [("scope", "unconditional"), ("arithmetic_example", {}),
                           ("counterexample", {}), ("counterexample_proof", {"axioms": []})]:
            self.reject(args, {**report, key: value})
        forged = copy.deepcopy(report)
        code = original + "\n#eval 42\n"
        forged["counterexample_proof"].update(theorem=code, theorem_sha256=digest(code.encode()))
        with patch.object(kernel, "check_lean_module", wraps=kernel.check_lean_module) as run:
            self.reject(args, forged)
            self.assertEqual(run.call_args.args[0], original)

        def change_certificate(*_):
            self.path.write_text("{}")
            return report["counterexample_proof"]["axioms"]

        with patch.object(kernel, "check_lean_module", side_effect=change_certificate):
            self.reject(args, report)

        def change_source(*_):
            (self.root / "fill.rs").write_bytes(b"")
            return report["counterexample_proof"]["axioms"]
        with patch.object(kernel, "check_lean_module", side_effect=change_source):
            self.reject(args, report)
