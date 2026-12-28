"""Link concrete local-list calls to freshly reconstructed update proofs."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_fill import fixture
from test_fill_guard import guarded
from ap import contracts, fill, fill_boundary, kernel
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires Lean and CPython 3.12")
class UpdateBoundary(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def helper(self, raw):
        (self.db.root / "cart.py").write_bytes(raw)
        *_, rules, claim = fill.inspect_fill(raw, "fill")
        contracts.refresh(self.db, "cart.py")
        contracts.specify(self.db, "cart.py", "fill", requires=rules, ensures=[claim])

    def check(self, args, expected=None):
        source = ("from cart import fill as adjust\n\ndef order():\n"
                  f"    xs = [1, 4, -3]\n    adjust(xs, {args})\n")
        if expected is not None:
            source += f"    assert xs == {expected}\n"
        (self.db.root / "order.py").write_text(source)
        c, _ = contracts.refresh(self.db, "order.py")
        return c["units"]["order"]["boundaries"][0]

    def saved(self):
        return contracts.load(self.db, "order.py")["units"]["order"]["boundaries"][0]

    def test_update_boundary_result(self):
        self.helper(guarded("interval", "start >= stop", "+="))
        row = self.check("1, 3, -2", [1, 2, -5])
        self.assertEqual(row["status"], "proved", row)
        self.assertEqual(self.saved(), row)
        self.assertEqual(row["caller_outcome"], "return_none")
        self.assertIn("assertions enabled", row["note"])
        row = self.check("1, 3, -2", [-1, 2, -5])
        self.assertEqual(row["status"], "refuted", row)
        self.assertEqual(row["modeled_result"], "[1, 2, -5]")
        self.assertEqual(row["caller_outcome"], "assertion_error")
        self.assertEqual(self.saved(), row)

    def test_update_boundary_bounds(self):
        self.helper(guarded("leading", "not stop", "//="))
        for args in ("4, 2", "-1, 1", "2, 0"):
            row = self.check(args)
            self.assertEqual(row["status"], "refuted", row)
            self.assertNotIn("modeled_result", row)
            self.assertNotIn("caller_outcome", row)
        row = self.check("0, 0", [1, 4, -3])
        self.assertEqual(row["status"], "proved", row)
        row = self.check("3, -2", [-1, -2, 1])
        self.assertEqual(row["status"], "proved", row)

    def test_update_boundary_replay(self):
        self.helper(fixture("whole"))
        row = self.check("7")
        self.assertEqual(row["modeled_result"], "[7, 7, 7]")
        self.assertEqual(row["caller_outcome"], "return_none")
        path = contracts.file_for(self.db, "order.py")
        original = path.read_bytes()
        saved = json.loads(original)
        saved["units"]["order"]["boundaries"][0]["modeled_result"] = "[1, 4, -3]"
        path.write_text(json.dumps(saved))
        self.assertEqual(self.saved()["status"], "review")
        path.write_bytes(original)
        (self.db.root / "cart.py").write_bytes(fixture("whole").replace(b"] =", b"] -="))
        self.assertEqual(self.saved()["status"], "review")

    def test_update_boundary_drift(self):
        self.helper(guarded("interval", "stop == start", "+="))
        for args in ("True, 2, 1", "0, 2, other", "0, 2, 1, 2"):
            self.assertEqual(self.check(args)["status"], "review")
        with patch.object(fill_boundary, "operator", wraps=fill_boundary.operator) as ops:
            ops.add.return_value = 0
            row = self.check("0, 2, 1", [0, 0, -3])
            self.assertEqual(row["status"], "review", row)
            self.assertIn("Lean rejected", row["note"])
