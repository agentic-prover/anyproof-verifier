"""Differential execution and independent negative checks for CPython list updates."""
import operator
from pathlib import Path
import sys
import tempfile
import unittest

from test_fill import fixture
from ap import contracts, fill, kernel, planner, sequence, verified
from ap.core import Project
from ap.frontends import adapters


def update(mode, sign, augmented):
    spelling = sign + "=" if augmented else "= values[i] " + sign
    return fixture(mode).replace(b"= value", spelling.encode() + b" value")


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12),
                     "CPython 3.12 only")
class PyAdjustTests(unittest.TestCase):
    def test_py_adjust_domains(self):
        for mode in ("whole", "leading", "interval"):
            for sign, action in [("+", operator.add), ("-", operator.sub), ("*", operator.mul)]:
                for aug in (True, False):
                    raw = update(mode, sign, aug)
                    *_, rules, claim = fill.inspect_fill(raw, "fill")
                    self.assertEqual(verified.infer(raw, "python", "fill", rules), claim)
                    self.assertIn(f"old(values)[j] {sign} value", claim)
                    with self.assertRaises(ValueError):
                        fill.prepare(raw, "fill", claim, rules[:-1])
                    env = {}
                    exec(compile(raw, "<reviewed list update>", "exec"), env)
                    for size in range(6):
                        for start in range(size+1) if mode == "interval" else (0,):
                            for stop in range(start,size+1) if mode != "whole" else (size,):
                                args = {"whole": [], "leading": [stop], "interval": [start,stop]}[mode]
                                for v in (0, -7, 2**120):
                                    xs = [(-3)**i for i in range(size)]
                                    expected = [action(x,v) if start <= i < stop else x for i,x in enumerate(xs)]
                                    self.assertIsNone(env["fill"](xs, *args, v))
                                    self.assertEqual(xs, expected)
        raw = update("interval", "+", False)
        for change in (b"values[start] + value", b"value - values[i]", b"values[i] + start"):
            with self.assertRaises(ValueError):
                fill.inspect_fill(raw.replace(b"values[i] + value", change), "fill")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_adjust_proofs(self):
        for mode, sign, aug in [("interval","*",True), ("leading","-",False), ("whole","+",True)]:
            raw = update(mode, sign, aug)
            *_, rules, claim = fill.inspect_fill(raw, "fill")
            result = verified.prove(raw, "python", "fill", claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            self.assertEqual(result["proof"]["format"], fill.UPDATE_FORMAT)
            self.assertEqual(result["end_to_end"], "not established")
            self.assertIn("pyUpdateSound", result["proof"]["theorem"])
            self.assertEqual(result["proof"]["theorem_sha256"], result["bytecode_proof"]["theorem_sha256"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_adjust_drift(self):
        raw = update("interval", "+", True)
        parsed = fill.inspect_fill(raw, "fill")
        rules, claim = parsed[-2:]
        text, names = fill.module(raw, "fill", claim, rules, parsed)
        # One real theorem checks several independent reader refusals. Keep
        # the interpreter and proof unchanged while changing each input.
        reader = text.split("theorem checkedPyUpdate :")[1].split(" = true ∧")[0].strip()
        checks = []
        for before, after in [
            ("(99, 3)", "(99, 2)"), ("(120, 2)", "(120, 1)"), ("(122, 13)", "(122, 23)"),
            ("(25, 0)", "(25, 1)"), ("(140, 17)", "(140, 15)"),
            (str(list(raw)), str(list(raw.replace(b"+=", b"-=")))),
            (str(list(claim.encode())), str(list(claim.replace(" + ", " - ").encode()))),
            (str([list(r.encode()) for r in rules]), "[]"),
        ]:
            self.assertIn(before, reader)
            checks.append(f"({reader.replace(before, after, 1)} = false)")
        batch = "\nset_option maxRecDepth 4096 in\ntheorem rejectDrift : " + " ∧ ".join(checks)
        batch += " := by\n  repeat' first | constructor | decide\n#print axioms rejectDrift\n"
        kernel.check_lean_module(text + batch, names | {"rejectDrift"})

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_adjust_save(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name = "update.py"
            path = db.root / name
            path.write_bytes(update("whole", "-", True))
            c, _ = contracts.refresh(db, name)
            proposal = sequence.suggestion(db, c)
            self.assertEqual(proposal["status"], "proposal_only")
            contracts.specify(db, name, "fill", requires=proposal["requires"], ensures=proposal["ensures"])
            args = db, name, "fill", proposal["ensures"][0]
            result = contracts.save_proof(db, **planner.source_plan(*args)["certify_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["fill"]), "checked")
            path.write_bytes(update("whole", "+", True))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})
