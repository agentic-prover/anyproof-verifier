import ast
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_sequence import source, BODIES, CLAIM
from ap import contracts, kernel, list_caller, sequence
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires CPython 3.12 and Lean")
class LocalListCalls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        (self.root / "cart.py").write_bytes(source(BODIES[1]))
        contracts.refresh(self.db, "cart.py")
        contracts.specify(self.db, "cart.py", "sum_cart", requires=[sequence.domain("prices")], ensures=[CLAIM])

    def check(self, *lines):
        raw = "from cart import sum_cart as total\n\ndef order():\n    "+"\n    ".join(lines)+"\n"
        (self.root / "order.py").write_text(raw)
        unit = contracts.refresh(self.db, "order.py")[0]["units"]["order"]
        return unit["boundaries"][0]

    def test_list_local_alias(self):
        setup = ("prices = [22, 7]", "other = prices", "other.append(-3)", "other = []", "other.append(100)")
        for arg, expected in (("prices", 26), ("other", 100)):
            row = self.check(*setup, f"assert total({arg}) == {expected}")
            self.assertEqual(row["status"], "proved", row)
            self.assertEqual(row["binding"], "local list")
            self.assertEqual(row["modeled_result"], str(expected))
            self.assertEqual(row["line"], 9)
            self.assertEqual(contracts.load(self.db, "order.py")["units"]["order"]["boundaries"], [row])
        row = self.check(*setup, "assert total(prices) == 29")
        self.assertEqual(row["status"], "refuted", row)
        self.assertEqual(row["modeled_result"], "26")

    def test_list_local_mutation(self):
        setup = ("a = [10]", "b = a", "c = b", "a = []", "c.append(True)")
        row = self.check(*setup, "return total(b)")
        self.assertEqual(row["status"], "refuted", row)
        self.assertIn("index 1", row["note"])
        self.assertNotIn("modeled_result", row)
        row = self.check(*setup, "return total(a)")
        self.assertEqual(row["modeled_result"], "0")
        (self.root / "order.py").write_text("def order():\n    pass\n")
        self.assertEqual(contracts.load(self.db, "order.py")["units"]["order"]["boundaries"][0]["status"], "review")

    def test_list_write_alias(self):
        for index in (-2, 0, -1, 1):
            expected = 17 if index in (-2, 0) else 7
            row = self.check("a = [10]", "b = a", "a.append(20)", f"b[{index}] = -3",
                             f"assert total(a) == {expected}")
            self.assertEqual(row["status"], "proved", row)
            self.assertEqual(row["modeled_result"], str(expected))
        row = self.check("a = [10]", "b = a", "b[0] = False", "return total(a)")
        self.assertEqual(row["status"], "refuted", row)
        self.assertIn("bool", row["note"])
        self.assertNotIn("modeled_result", row)

    def test_list_write_bounds(self):
        for values, index, size in (("[]", 0, 0), ("[]", -1, 0), ("[1, 2]", -3, 2),
                                    ("[1, 2]", 2, 2), ("[1]", 10**19, 1)):
            row = self.check("a = "+values, "b = a", "a = [3]", f"b[{index}] = 1",
                             "b[999] = 2", "return total(a)")
            self.assertEqual(row["status"], "refuted", row)
            self.assertEqual((row["line"], row["write_index"], row["list_length"]), (7, str(index), size))
            self.assertNotIn("modeled_result", row)
            self.assertEqual(contracts.load(self.db, "order.py")["units"]["order"]["boundaries"], [row])

    def test_list_write_drift(self):
        original = list_caller.local_argument
        for wrong in ((0, "a", 1, 1), (1, "a", -2, 1), (1, "a", 1, 0), None):
            def corrupt(*args):
                nodes, edits, _ = original(*args)
                return nodes, edits, wrong
            with patch.object(list_caller, "local_argument", corrupt):
                row = self.check("a = [10]", "a[1] = 3", "return total(a)")
            self.assertEqual(row["status"], "review", row)
            self.assertNotIn("list_certificate", row)

    def test_list_local_rejection(self):
        with self.assertRaisesRegex(ValueError, "Python compilation failed"):
            self.check("__debug__ = []", "return total(__debug__)")
        for edit in ("a[i] = 2", "a[True] = 1", "a[:] = []", "a[0] += 2", "a.extend([2])", "a.append(f())", "a = missing", "a += [2]",
                     "del a", "a = a.copy()", "a.append(*[2])", "if True: a.append(2)"):
            row = self.check("a = [1]", edit, "return total(a)")
            self.assertEqual(row["status"], "review", (edit, row))
            self.assertNotIn("list_certificate", row)

    def test_list_local_drift(self):
        # Simulate a translator losing an alias update, or rewriting the source operation.
        original = list_caller.local_argument
        for change in ("value", "operation", "binding"):
            def corrupt(*args):
                nodes, edits, fault = original(*args)
                if change == "value":
                    return [ast.Constant(value=10)], edits, fault
                if change == "binding":
                    # Same final list, different target name in the source.
                    return nodes, edits[:-1] + [edits[-1].replace("[98]", "[97]")], fault
                return nodes, edits[:-1], fault
            with patch.object(list_caller, "local_argument", corrupt):
                row = self.check("a = [10]", "b = a", "b.append(1)", "assert total(a) == 10")
            self.assertEqual(row["status"], "review", row)
            self.assertNotIn("list_certificate", row)
