"""Signed list bucketing, the empty-loop boundary and exact CPython instructions."""
from pathlib import Path
import sys
import tempfile
import unittest

from test_python_adjust import update
from ap import contracts, fill, kernel, planner, sequence, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12),
                     "CPython 3.12 only")
class SignedDivision(unittest.TestCase):
    def test_py_divmod_domain(self):
        for mode, lo, hi in [("whole", "0", "len(values)"), ("leading", "0", "stop"),
                             ("interval", "start", "stop")]:
            for sign in ("//", "%"):
                for aug in (True, False):
                    raw = update(mode, sign, aug)
                    *_, rules, claim = fill.inspect_fill(raw, "fill")
                    self.assertEqual(rules[-1], f"value != 0 or {lo} == {hi}")
                    self.assertEqual(verified.infer(raw, "python", "fill", rules), claim)
                    for bad in [rules[:-1], rules[:-1]+["value == 0"], rules[:-1]+["True"]]:
                        with self.assertRaises(ValueError):
                            fill.prepare(raw, "fill", claim, bad)
                    env = {}
                    exec(compile(raw, "<reviewed integer loop>", "exec"), env)
                    for n in range(5):
                        for start in range(n+1) if mode == "interval" else (0,):
                            for stop in range(start, n+1) if mode != "whole" else (n,):
                                args = {"whole": [], "leading": [stop], "interval": [start, stop]}[mode]
                                for value in (0, -3, 3, -1, 1, -(2**131), 2**131):
                                    xs = [-(2**140+5), 7, -7, 2**166][:n]
                                    old = xs.copy()
                                    if value == 0 and start < stop:
                                        with self.assertRaises(ZeroDivisionError):
                                            env["fill"](xs, *args, value)
                                        self.assertEqual(xs, old)
                                    else:
                                        self.assertIsNone(env["fill"](xs, *args, value))
                                        expected = [divmod(x, value)[int(sign == "%")] if start <= i < stop else x
                                                    for i, x in enumerate(old)]
                                        self.assertEqual(xs, expected)
        for op in ("/", "**"):
            with self.assertRaises(ValueError):
                fill.inspect_fill(update("interval", op, True), "fill")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_divmod_proofs(self):
        for mode, sign, aug in [("interval", "//", True), ("whole", "//", False),
                                ("leading", "%", True), ("interval", "%", False)]:
            raw = update(mode, sign, aug)
            *_, rules, claim = fill.inspect_fill(raw, "fill")
            report = verified.prove(raw, "python", "fill", claim, rules)
            self.assertEqual(report["status"], "kernel_checked")
            self.assertEqual(report["end_to_end"], "not established")
            self.assertIn("pyDivModLaw", report["proof"]["theorem"])
            self.assertIn("pyDomainExact", report["proof"]["theorem"])
            self.assertEqual(report["proof"]["theorem_sha256"], report["bytecode_proof"]["theorem_sha256"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_divmod_drift(self):
        raw = update("interval", "//", True)
        parsed = fill.inspect_fill(raw, "fill")
        rules, claim = parsed[-2:]
        text, names = fill.module(raw, "fill", claim, rules, parsed)
        reader = text.split("theorem checkedPyUpdate :")[1].split(" = true ∧")[0].strip()
        changes = [("(122, 15)", "(122, 19)"), ("(122, 15)", "(122, 2)"),
                   (str(list(raw)), str(list(raw.replace(b"//=", b"%=")))),
                   (str(list(claim.encode())), str(list(claim.replace("//", "%").encode()))),
                   (str([list(r.encode()) for r in rules]), str([list(r.encode()) for r in rules[:-1]]))]
        checks = []
        for old, new in changes:
            self.assertIn(old, reader)
            checks.append(f"({reader.replace(old, new, 1)} = false)")
        batch = "\nset_option maxRecDepth 4096 in\ntheorem rejectDivDrift : " + " ∧ ".join(checks)
        batch += " := by\n  repeat' first | constructor | decide\n#print axioms rejectDivDrift\n"
        kernel.check_lean_module(text + batch, names | {"rejectDivDrift"})

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_py_divmod_save(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name = "buckets.py"
            path = db.root / name
            path.write_bytes(update("whole", "%", True))
            c, _ = contracts.refresh(db, name)
            offer = sequence.suggestion(db, c)
            self.assertIn("nonzero", offer["guidance"])
            self.assertEqual(offer["requires"][-1], "value != 0 or 0 == len(values)")
            contracts.specify(db, name, "fill", requires=offer["requires"], ensures=offer["ensures"])
            plan = planner.source_plan(db, name, "fill", offer["ensures"][0])
            result = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["fill"]), "checked")
            path.write_bytes(update("whole", "//", True))
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["fill"]), "stale")
