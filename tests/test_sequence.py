"""Exercise the source, CPython, induction and saved receipt boundaries together."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, kernel, planner, sequence, verified
from ap.core import Project
from ap.frontends import adapters

BODIES = [
    "for price in prices:\n        total += price",
    "for i in range(len(prices)):\n        total += prices[i]",
    "i = 0\n    while i < len(prices):\n        total += prices[i]\n        i += 1",
]
CLAIM = "result == sum(prices)"


def source(body):
    return ("def sum_cart(prices: list[int]) -> int:\n    total = 0\n    " + body + "\n    return total\n").encode()


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires CPython 3.12 and Lean")
class SequenceChecks(unittest.TestCase):
    def test_sequence_sum(self):
        for body in BODIES:
            raw = source(body)
            self.assertEqual(verified.infer(raw, "python", "sum_cart"), CLAIM)
            result = verified.prove(raw, "python", "sum_cart", CLAIM, [])
            self.assertEqual(result["status"], "kernel_checked")
            self.assertEqual(result["end_to_end"], "not established")
            self.assertEqual(result["bytecode_proof"]["theorem_sha256"], result["proof"]["theorem_sha256"])
            # Execute only the constant fixtures in this test.
            scope = {}
            exec(compile(raw, "<fixture>", "exec"), scope)
            for values in ([], [13], [-2, 3, 0], [2**150, 3, -(2**150)], list(range(10000))):
                self.assertEqual(scope["sum_cart"](values), sum(values))

    def test_sequence_drift(self):
        raw = source(BODIES[-1])
        code, mode, annotated, _ = sequence.inspect_loop(raw, "sum_cart")
        for old, new in ((b"i += 1", b"i += 2"), (b"prices[i]", b"prices[0]"),
                         (b"total += prices[i]", b"prices[i] = 3"), (b"i <", b"i <=")):
            changed = raw.replace(old, new)
            with self.assertRaises(ValueError):
                verified.prove(changed, "python", "sum_cart", CLAIM, [])
        # Even an incorrect host decision must not promote a different source.
        with patch.object(sequence, "inspect_loop", return_value=(code,mode,annotated,CLAIM)):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verified.prove(raw.replace(b"i += 1", b"i += 2"), "python", "sum_cart", CLAIM, [])
        text, inventory = sequence.module(raw, "sum_cart", CLAIM, code, mode, annotated)
        for change in ("(114, 28)", "(122, 13)", "(25, 0)"):
            self.assertIn(change, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(change, "(9, 0)", 1), inventory)
        with self.assertRaises(ValueError):
            verified.prove(raw, "python", "sum_cart", "result == 0", [])

    def test_iterator_execution(self):
        raw = source(BODIES[0])
        code, mode, annotated, _ = sequence.inspect_loop(raw, "sum_cart")
        text, inventory = sequence.module(raw, "sum_cart", CLAIM, code, mode, annotated)
        self.assertIn("Total (machine [(151, 0)", text)
        kernel.check_lean_module(text, inventory)
        # Leave source recognition and the word template intact. Each wrong
        # semantics must independently invalidate the execution theorem.
        for old, new in (("integer (x+y)", "integer (x-y)"), ("pc+1-n", "pc+2-n"),
                         ("pc+2+n+1", "pc+2+n"), ("cursor rest :: s", "cursor ys :: s")):
            self.assertIn(old, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new, 1), inventory)
        # The machine must receive the actual concrete words in the theorem.
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace("Total (machine [(151, 0)", "Total (machine [(151, 1)"), inventory)

    def test_index_execution(self):
        for body, change, wrong in (
            (BODIES[1], "iter (j+1) stop", "iter (j+2) stop"),
            (BODIES[2], "decide (x < y)", "decide (x ≤ y)"),
            (BODIES[2], "ys[j.toNat]?", "ys[j.toNat+1]?"),
        ):
            raw = source(body)
            code, mode, annotated, _ = sequence.inspect_loop(raw, "sum_cart")
            text, inventory = sequence.module(raw, "sum_cart", CLAIM, code, mode, annotated)
            self.assertIn("Total (indexStep [(151, 0)", text)
            self.assertIn(change, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(change, wrong, 1), inventory)

    def test_documented_sequence(self):
        for doc in ('"""Integer cents."""', '"""Total.\n\n    Credits are negative.\n    """'):
            raw = source(BODIES[0]).replace(b"    total = 0", b"    " + doc.encode() + b"\n    total = 0")
            rules = [sequence.domain("prices")]
            r = verified.prove(raw, "python", "sum_cart", CLAIM, rules)
            self.assertEqual(r["status"], "kernel_checked")
            with self.assertRaises(ValueError):
                verified.prove(raw, "python", "sum_cart", CLAIM, ["all(isinstance(p, int) for p in prices)"])
            with self.assertRaises(ValueError):
                verified.prove(raw.replace(b'"""\n', b'"""; print(prices)\n'), "python", "sum_cart", CLAIM, rules)
        class Special(int):
            def __radd__(self, other):
                return 99
        self.assertIsInstance(Special(1), int)
        self.assertNotEqual(0 + Special(1), 1)

    def test_sequence_details(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "cart.py"
            file = root / name
            file.write_bytes(source(BODIES[1]))
            c, _ = contracts.refresh(db, name)
            proposal = sequence.suggestion(db, c)
            self.assertEqual(proposal["status"], "proposal_only")
            self.assertFalse(c["units"]["sum_cart"]["clauses"])
            claims = proposal["ensures"] + ["No side effects", "No exceptions for valid inputs"]
            contracts.specify(db, name, "sum_cart", requires=proposal["requires"],
                              ensures=claims[:2], effects=[claims[2]], raises=[claims[3]])
            for claim in claims:
                args = db, name, "sum_cart", claim
                plan = planner.source_plan(*args)
                self.assertIsNotNone(plan, claim)
                saved = contracts.save_proof(db, **plan["certify_args"])
                self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            unit = contracts.load(db, name)["units"]["sum_cart"]
            self.assertEqual(contracts.state(unit), "checked")
            file.write_bytes(source(BODIES[1].replace("total +=", "total -=")))
            self.assertEqual(sequence.suggestion(db, c), {})
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})

    def test_renew_edited_loop(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "cart.py"
            f = root / name
            f.write_bytes(source(BODIES[0]))
            contracts.refresh(db, name)
            rules = [sequence.domain("prices")]
            contracts.specify(db, name, "sum_cart", requires=rules, ensures=[CLAIM])
            args = (db, name, "sum_cart", CLAIM, rules)
            self.assertTrue(contracts.save_proof(*args)["saved"])
            f.write_bytes(source(BODIES[1]))
            contracts.refresh(db, name)
            disk = contracts.file_for(db, name)
            before = disk.read_bytes()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["sum_cart"]), "stale")
            checked = contracts.source_proof(*args)
            self.assertIn("save_args", checked, checked.get("reason"))
            self.assertEqual(before, disk.read_bytes())
            self.assertTrue(contracts.save_proof(db, **checked["save_args"])["saved"])
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["sum_cart"]), "checked")
            f.write_bytes(source(BODIES[2].replace("i += 1", "i += 2")))
            contracts.refresh(db, name)
            self.assertNotIn("save_args", contracts.source_proof(*args))
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["sum_cart"]), "stale")

    def test_sequence_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            path = "cart.py"
            file = root / path
            file.write_bytes(source(BODIES[-1]))
            r = verified.check(db, path, "sum_cart")
            self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
            self.assertTrue(r["review_intent"])
            contracts.refresh(db, path)
            contracts.specify(db, path, "sum_cart", ensures=[CLAIM])
            args = db, path, "sum_cart", CLAIM
            plan = planner.source_plan(*args)
            self.assertIsNotNone(plan)
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(planner.source_plan(*args)["saved_assurance"]["kernel"], "Lean 4")
            file.write_bytes(source(BODIES[-1].replace("i += 1", "i += 2")))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})
