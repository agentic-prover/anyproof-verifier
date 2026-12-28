"""Check the source, control flow and outcomes of empty-range returns."""
from test_fill import (Path, Project, adapters, contracts, fill, fixture, kernel, planner,
                       sequence, sys, tempfile, unittest, verified)


def guarded(mode, condition, op="="):
    header = f"    if {condition}:\n        return\n    for".encode()
    return fixture(mode).replace(b"    for", header).replace(b"] =", b"] " + op.encode())


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires Lean and CPython 3.12")
class GuardTests(unittest.TestCase):
    def test_python_exit_modes(self):
        for mode, condition, op in [
            ("whole", "not values", "="), ("leading", "not stop", "+="),
            ("leading", "stop == 0", "-="), ("leading", "stop <= 0", "*="),
            ("interval", "start == stop", "//="), ("interval", "stop == start", "%="),
            ("interval", "start >= stop", "= values[i] +"), ("interval", "stop <= start", "="),
        ]:
            with self.subTest(condition=condition):
                raw = guarded(mode, condition, op)
                *_, rules, claim = fill.inspect_fill(raw, "fill")
                self.assertEqual(verified.infer(raw, "python", "fill", rules), claim)
                result = verified.prove(raw, "python", "fill", claim, rules)
                self.assertEqual(result["status"], "kernel_checked")
                self.assertEqual(result["end_to_end"], "not established")
                self.assertIn("theorem checkedExit :", result["proof"]["theorem"])

    def test_python_exit_drift(self):
        raw = guarded("interval", "start >= stop")
        for bad in (b"start > stop", b"start >= value", b"not values"):
            with self.assertRaises(ValueError):
                fill.inspect_fill(raw.replace(b"start >= stop", bad), "fill")
        parsed = fill.inspect_fill(raw, "fill")
        text, names = fill.module(raw, "fill", parsed[-1], parsed[-2], parsed)
        prefix, suffix = text.split("def physicalWords : Units := ")
        for old, new in [("(114, 1)", "(114, 2)"), ("(107, 92)", "(107, 26)"),
                         ("(0, 0)", "(0, 1)"), ("(60, 0)", "(9, 0)")]:
            self.assertIn(old, suffix.splitlines()[0])
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(prefix + "def physicalWords : Units := " +
                                         suffix.replace(old, new, 1), names)

    def test_python_exit_divisor(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            raw = guarded("interval", "start >= stop", "//=")
            (db.root / "fill.py").write_bytes(raw)
            *_, rules, claim = fill.inspect_fill(raw, "fill")
            result = verified.check(db, "fill.py", "fill", claim, rules[:-1])
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result["counterexample_check"], "kernel_checked")
            self.assertIn("checkedExitFault", result["counterexample_proof"]["theorem"])
            self.assertNotIn("save_args", result)

    def test_python_exit_storage(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            path = db.root / "fill.py"
            raw = guarded("leading", "stop <= 0", "+=")
            path.write_bytes(raw)
            c, _ = contracts.refresh(db, path.name)
            proposal = sequence.suggestion(db, c)
            contracts.specify(db, path.name, "fill", requires=proposal["requires"], ensures=proposal["ensures"])
            args = db, path.name, "fill", proposal["ensures"][0]
            plan = planner.source_plan(*args)
            self.assertTrue(contracts.save_proof(db, **plan["certify_args"]).get("saved"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, path.name)["units"]["fill"]), "checked")
            path.write_bytes(raw.replace(b"stop <= 0", b"stop <= 1"))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})
