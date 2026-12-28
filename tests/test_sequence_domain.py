"""A typed Python signature alone never validates actual runtime arguments."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_sequence import BODIES, CLAIM, source
from test_python_reverse import reverse_source
from ap import contracts, kernel, sequence, verified
from ap.core import Project, digest
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires CPython 3.12 and Lean")
class DomainTests(unittest.TestCase):
    def test_sequence_shadow(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            for raw in [source(BODIES[0]), reverse_source(False, False, False)]:
                for identifier in ("type", "all"):
                    data = raw.replace(b"prices", identifier.encode())
                    rule = sequence.domain(identifier)
                    (db.root / "cart.py").write_bytes(data)
                    saved, _ = contracts.refresh(db, "cart.py")
                    self.assertEqual(sequence.suggestion(db, saved), {})
                    with self.assertRaisesRegex(ValueError, "Ambiguous"):
                        sequence.inspect_loop(data, "sum_cart")
                    # Bypass the host rejection to test the separate Lean check.
                    code, mode, ann, _ = sequence.inspect_loop(raw, "sum_cart")
                    code = code.replace(co_varnames=(identifier, *code.co_varnames[1:]))
                    cert = sequence.module(data, "sum_cart", f"result == sum({identifier})", code, mode, ann, [rule])
                    with self.assertRaisesRegex(ValueError, "Lean rejected"):
                        kernel.check_lean_module(*cert)

    def test_sequence_tags(self):
        raw = source(BODIES[0])
        report = verified.prove(raw, "python", "sum_cart", CLAIM, [sequence.domain("prices")])
        self.assertEqual(report["status"], "kernel_checked")
        self.assertEqual(report["proof"]["input_domain"], sequence.domain("prices"))
        self.assertEqual(report["end_to_end"], "not established")
        self.assertIn("Runtime inputs are unchecked", report["proof"]["input_check"])
        code, mode, ann, _ = sequence.inspect_loop(raw, "sum_cart")
        text, inventory = sequence.module(raw, "sum_cart", CLAIM, code, mode, ann)
        for old, new in [("| .integer _ => True", "| .integer _ | .boolean _ => True"),
                         ("(n :: ·)", "((n + 1) :: ·)"),
                         ("| .plainList items => readItems items", "| .plainList _ => some []")]:
            changed = text.replace(old, new, 1)
            self.assertNotEqual(text, changed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(changed, inventory)

    def test_sequence_domain_replay(self):
        raw = reverse_source(True, True, False)
        code, mode, ann, _ = sequence.inspect_loop(raw, "sum_cart")
        rules = [sequence.domain("prices")]
        old, _ = sequence.traversal_module(raw, "sum_cart", CLAIM, code, mode, ann, rules)
        receipt = dict(status="kernel_checked", sha256=digest(raw), symbol="sum_cart", claim=CLAIM,
                       requires=rules, language="python", proof=dict(format=sequence.FORMAT,
                       parameters=["prices"], theorem_sha256=digest(old.encode())))
        with patch.object(kernel, "check_lean_module", wraps=kernel.check_lean_module) as check:
            checked = sequence.prove(raw, "sum_cart", CLAIM, rules, receipt)
            full = check.call_args.args[0]
            self.assertIn("checkedSequenceDomain", full)
            self.assertEqual(checked["proof"]["domain_theorem_sha256"], digest(full.encode()))
            self.assertEqual(contracts.compact_proof(checked), receipt["proof"])
        for key, value in [("input_domain", "isinstance(prices, list)"), ("theorem_sha256", "0"*64),
                           ("domain_theorem_sha256", "0"*64)]:
            with patch.dict(receipt["proof"], {key:value}), self.assertRaises(ValueError):
                sequence.prove(raw, "sum_cart", CLAIM, rules, receipt)

    def test_sequence_runtime_scope(self):
        class Unusual(int):
            def __radd__(self, other):
                return 42

        class Alternate(list):
            def __iter__(self):
                return iter([99])

        # Only execute the fixed test fixture and its known, literal guard.
        scope = {}
        exec(compile(source(BODIES[0]), "<fixture>", "exec"), scope)
        guard = compile(sequence.domain("prices"), "<guard>", "eval")
        for items in ([], [1, -3, 2**100], [True], [Unusual(1)], Alternate([1]), [1.0]):
            allowed = type(items) is list and all(type(x) is int for x in items)
            self.assertEqual(eval(guard, {"prices": items}), allowed)
            if allowed:
                self.assertEqual(scope["sum_cart"](items), sum(items))
        self.assertEqual(scope["sum_cart"]([Unusual(1)]), 42)
        self.assertEqual(scope["sum_cart"](Alternate([1])), 99)
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            (db.root / "cart.py").write_bytes(source(BODIES[0]))
            contracts.refresh(db, "cart.py")
            contracts.specify(db, "cart.py", "sum_cart", requires=["prices may contain subclasses"])
            self.assertEqual(sequence.suggestion(db, contracts.load(db, "cart.py")), {})
