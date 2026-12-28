"""Replay must invalidate outcomes even when edits land after the Lean call."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_fill import fixture
from ap import contracts, fill, kernel, list_caller
from ap.core import Project, digest
from ap.frontends import adapters


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires Lean and CPython 3.12")
class UpdateReplay(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Project(Path(temp.name).resolve(), adapters())
        self.helper = self.db.root / "cart.py"
        self.caller = self.db.root / "order.py"
        self.helper.write_bytes(fixture("whole"))
        *_, rules, claim = fill.inspect_fill(self.helper.read_bytes(), "fill")
        contracts.refresh(self.db, "cart.py")
        contracts.specify(self.db, "cart.py", "fill", requires=rules, ensures=[claim])
        self.caller.write_text("from cart import fill\n\ndef order():\n    xs = [1, 2]\n"
                               "    fill(xs, 7)\n    assert xs == [7, 7]\n")
        contracts.refresh(self.db, "order.py")
        self.path = contracts.file_for(self.db, "order.py")
        self.original = self.path.read_bytes()
        self.assertEqual(self.row()["caller_outcome"], "return_none")

    def row(self, **kwargs):
        return contracts.load(self.db, "order.py", **kwargs)["units"]["order"]["boundaries"][0]

    def invalid(self):
        row = self.row()
        self.assertEqual(row["status"], "review", row)
        for field in ("caller_outcome", "modeled_result", "asserted_result", "list_certificate"):
            self.assertNotIn(field, row)

    def test_update_replay_provenance(self):
        for field in ("caller_outcome", "modeled_result", "asserted_result", "write_index", "list_length"):
            data = json.loads(self.original)
            unit = data["units"]["order"]
            unit.pop("uses")
            unit["boundaries"] = [dict(target="missing", status="proved", **{field: "forged"})]
            self.path.write_text(json.dumps(data))
            self.invalid()
        data = json.loads(self.original)
        unit = data["units"]["order"]
        unit["boundaries"] = [dict(target="missing", status="proved")]
        self.path.write_text(json.dumps(data))
        self.invalid()
        self.path.write_bytes(self.original)
        self.assertEqual(self.row()["status"], "proved")

    def test_update_replay_late_change(self):
        restore = list_caller.restore
        for target in (self.caller, self.helper, contracts.file_for(self.db, "cart.py")):
            old = target.read_bytes()

            def change(*args):
                final = restore(*args)
                self.assertIsNotNone(final)
                target.write_bytes(old + b"\n")
                return final

            with patch.object(list_caller, "restore", change):
                self.invalid()
            target.write_bytes(old)
            self.assertEqual(self.path.read_bytes(), self.original)
            self.assertEqual(self.row()["status"], "proved")

    def test_update_replay_record_race(self):
        data = json.loads(self.original)
        data["units"]["order"]["boundaries"][0]["caller_outcome"] = "assertion_error"
        changed = json.dumps(data).encode()
        restore = list_caller.restore

        def change(*args):
            final = restore(*args)
            self.path.write_bytes(changed)
            return final

        with patch.object(list_caller, "restore", change):
            self.invalid()
            self.path.write_bytes(self.original)
            with self.assertRaisesRegex(ValueError, "changed since project inventory"):
                self.row(expected_record=digest(self.original))
        self.assertEqual(self.path.read_bytes(), changed)
