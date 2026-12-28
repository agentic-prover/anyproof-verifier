"""A temporary checkout must never supply proofs for the restored checkout."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, recheck
from ap.core import Project, digest
from ap.frontends import adapters


class ProjectSnapshot(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.db = Project(self.root, adapters())
        self.files = {
            "value.c": "int value(int n){ return n; }",
            "value.cpp": "int value(int n){ return n; }",
            "Value.java": "class Value { static int value(int n){ return n; } }",
            "value.py": "def value(n: int): return n\n",
            "value.rs": "fn value(n: i32) -> i32 { n }",
        }
        for name, source in self.files.items():
            (self.root / name).write_text(source)
            data, _ = contracts.refresh(self.db, name)
            symbol, = data["units"]
            contracts.specify(self.db, name, symbol, ensures=["result == n"])

    def test_snapshot_record(self):
        for name in self.files:
            record = contracts.file_for(self.db, name)
            initial = record.read_bytes()
            with self.subTest(name=name), patch.object(contracts, "source_proof") as proof:
                record.write_bytes(initial + b" ")
                result = contracts.certify_file(self.db, name, expected_record=digest(initial))
                proof.assert_not_called()
                self.assertEqual(result["checked"], 0)
                self.assertIn("Contract changed since project inventory", result["reason"])

    def test_snapshot_claim(self):
        for name in self.files:
            for fields in ({}, {"sha256": digest(b"temporary")}):
                with self.subTest(name=name, fields=fields), patch.object(
                        contracts, "source_proof", return_value=dict(status="kernel_checked", **fields)):
                    result = contracts.certify_file(self.db, name)
                    self.assertEqual(result["results"], [])
                    self.assertIn("Claim source differs", result["reason"])

    def test_snapshot_file(self):
        with patch.object(contracts, "certify_file", return_value=dict(
                status="all_claims_checked", checked=1, sha256=digest(b"other file"))):
            result = recheck.run(self.db)
        self.assertEqual(result["files"], [])
        self.assertEqual(result["checked"], 0)
        self.assertIn("differs from project inventory", result["reason"])

    def test_snapshot_temporary_edit(self):
        check = contracts.certify_file
        def substitute(db, name, **options):
            path = self.root / name
            record = contracts.file_for(db, name)
            source, original = path.read_bytes(), record.read_bytes()
            try:
                path.write_bytes(source + b"\n")
                contracts.refresh(db, name)
                return check(db, name, **options)
            finally:
                path.write_bytes(source)
                record.write_bytes(original)
        initial = recheck.inventory(self.db)
        with patch.object(contracts, "certify_file", substitute):
            result = recheck.run(self.db)
        self.assertEqual(recheck.inventory(self.db), initial)
        self.assertEqual(result["checked"], 0)
        self.assertEqual(len(result["files"]), 5)
        for row in result["files"]:
            self.assertIn("Contract changed since project inventory", row["reason"])
