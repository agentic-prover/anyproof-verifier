import json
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
class ListCalls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.helper = self.root / "cart.py"
        self.helper.write_bytes(source(BODIES[0]))
        contracts.refresh(self.db, "cart.py")
        contracts.specify(self.db, "cart.py", "sum_cart", requires=[sequence.domain("prices")], ensures=[CLAIM])

    def check(self, body):
        (self.root / "caller.py").write_text("from cart import sum_cart as total\n\ndef order():\n    "+body+"\n")
        return contracts.refresh(self.db, "caller.py")[0]["units"]["order"]["boundaries"][0]

    def saved(self):
        return contracts.load(self.db, "caller.py")["units"]["order"]["boundaries"][0]

    def test_list_call_domain(self):
        for body in ("return total([])", "assert total([1, -2]) == -1"):
            row = self.check(body)
            self.assertEqual(row["status"], "proved", row)
            self.assertIn("Caller execution is unchecked", row["note"])
            self.assertEqual(self.saved(), row)
        for bad in ("True", "False", "None"):
            row = self.check(f"return total([9, {bad}])")
            self.assertEqual(row["status"], "refuted", row)
            self.assertIn("index 1", row["note"])
            self.assertEqual(self.saved(), row)

    def test_list_call_result(self):
        for body in BODIES:
            self.helper.write_bytes(source(body))
            contracts.refresh(self.db, "cart.py")
            contracts.specify(self.db, "cart.py", "sum_cart", requires=[sequence.domain("prices")], ensures=[CLAIM])
            row = self.check("assert total([120, 1, -10]) == 110")
            self.assertEqual(row["status"], "refuted", row)
            self.assertEqual((row["asserted_result"], row["modeled_result"]), ("110", "111"))
            self.assertEqual(self.saved(), row)
            row = self.check("assert total([120, 1, -10]) == 111")
            self.assertEqual(row["status"], "proved", row)
            self.assertEqual(self.saved(), row)
        row = self.check("assert total([False]) == 0")
        self.assertEqual(row["status"], "refuted")
        self.assertNotIn("modeled_result", row)
        self.assertIn("index 0", row["note"])

    def test_list_call_examples(self):
        self.assertEqual(self.check("return total([1])")["status"], "proved")
        test = self.root / "test_cart.py"
        test.write_text("from cart import sum_cart\n\n\ndef test_credit():\n    assert sum_cart([1]) == 2\n")
        self.assertEqual(self.saved()["status"], "review")
        def boundary():
            return contracts.refresh(self.db, test.name)[0]["units"]["test_credit"]["boundaries"][0]
        row = boundary()
        self.assertEqual(row["status"], "review")
        self.assertIn("Refresh cart.py", row["note"])
        contracts.refresh(self.db, "cart.py")
        self.assertEqual(boundary()["status"], "refuted")
        test.write_text(test.read_text().replace("== 2", "== 1"))
        self.assertEqual(boundary()["status"], "review")
        contracts.refresh(self.db, "cart.py")
        self.assertEqual(boundary()["status"], "proved")

    def test_list_call_corruption(self):
        with patch.object(list_caller, "sum", return_value=110, create=True):
            row = self.check("assert total([120, 1, -10]) == 110")
            self.assertEqual(row["status"], "review", row)
            self.assertNotIn("list_certificate", row)
        row = self.check("return total([99999999999999999999, 1])")
        self.assertEqual(row["modeled_result"], "100000000000000000000")
        path = contracts.file_for(self.db, "caller.py")
        saved = json.loads(path.read_bytes())
        saved["units"]["order"]["boundaries"][0]["modeled_result"] = "0"
        path.write_text(json.dumps(saved))
        self.assertEqual(self.saved()["status"], "review")

    def test_list_call_replay(self):
        self.assertEqual(self.check("return total([True])")["status"], "refuted")
        path = contracts.file_for(self.db, "caller.py")
        original = path.read_bytes()
        saved = json.loads(original)
        saved["units"]["order"]["boundaries"][0]["status"] = "proved"
        path.write_text(json.dumps(saved))
        self.assertEqual(self.saved()["status"], "review")
        path.write_bytes(original)
        list_caller.checked.cache_clear()
        with patch.object(kernel, "check_lean_module", side_effect=ValueError("missing")):
            self.assertEqual(self.saved()["status"], "review")
        self.helper.write_bytes(source(BODIES[1]))
        self.assertEqual(self.saved()["status"], "review")
        self.assertEqual(path.read_bytes(), original)

    def test_list_call_limits(self):
        for arg in ("values", "[*values]", "[1] + [2]", "(1,)", "[1_000]", "[1,2]", "[x for x in values]"):
            row = self.check(f"return total({arg})")
            self.assertEqual(row["status"], "review", row)
            self.assertNotIn("list_certificate", row)
