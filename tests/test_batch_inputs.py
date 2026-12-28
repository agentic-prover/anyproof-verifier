"""File and project checks must refer to the same helpers as their individual proofs."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_linked_call import CLAIM, FILES
from ap import contracts, kernel, recheck
from ap.core import Project, digest
from ap.frontends import adapters


class BatchInputs(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.db = Project(self.root, adapters())
        for path, code in FILES.items():
            (self.root / path).write_bytes(code)
        contracts.refresh(self.db, "units.py")
        contracts.specify(self.db, "units.py", "offset", requires=["i >= 0"], ensures=["result == 32 * i + pad"])
        contracts.refresh(self.db, "pages.py")
        contracts.specify(self.db, "pages.py", "page", requires=["n >= 1"], ensures=[CLAIM])
        data = contracts.load(self.db, "pages.py")
        unit = data["units"]["page"]
        # Newly specified clauses before the background model check has run.
        for clause in unit["clauses"]:
            clause.pop("evidence", None)
        contracts.add(unit, "effects", "No side effects", "agent")
        contracts.store(self.db, data)
        self.helper = self.root / "units.py"
        self.record = contracts.file_for(self.db, "units.py")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_batch_unsaved_effects(self):
        check = contracts.source_proof
        before = self.record.read_bytes()
        caller = contracts.file_for(self.db, "pages.py")
        original = caller.read_bytes()

        def change(*args, **kwargs):
            result = check(*args, **kwargs)
            if args[3] == "No side effects":
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["source_files"]["units.py"], digest(FILES["units.py"]))
                self.assertEqual(result["helper_requirements"], {"units.py:offset": ["i >= 0"]})
                self.helper.write_bytes(FILES["units.py"].replace(b"return", b"print(i); return"))
            return result

        with patch.object(contracts, "source_proof", change):
            report = contracts.certify_file(self.db, "pages.py", exhaustive=True)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report["results"], [])
        self.assertIn("Imported source changed", report["reason"])
        self.assertEqual(self.record.read_bytes(), before)
        self.assertEqual(caller.read_bytes(), original)
        self.helper.write_bytes(FILES["units.py"])
        clean = contracts.certify_file(self.db, "pages.py", exhaustive=True)
        self.assertEqual(clean["checked"], 1, clean)

    def test_batch_import_rules(self):
        files = {p: digest(raw) for p, raw in FILES.items()}
        expected = {"units.py:offset": ["i >= 0"]}
        rows = [dict(status="kernel_checked", source_files=files, helper_requirements=expected),
                dict(status="kernel_checked", source_files=files,
                     calls={"units.py:offset": {"requires": ["i >= 0"]}})]
        contracts.check_report_imports(self.db, "pages.py", rows)
        record = json.loads(self.record.read_bytes())
        for clause in record["units"]["offset"]["clauses"]:
            if clause["kind"] == "requires":
                clause["text"] = "i >= 1"
        self.record.write_text(json.dumps(record))
        for row in rows:
            with self.assertRaisesRegex(ValueError, "requirements changed"):
                contracts.check_report_imports(self.db, "pages.py", [row])

    def test_batch_project_snapshot(self):
        # Matching start/end inventories cannot establish which intermediate version was checked.
        files = {p: digest(raw) for p, raw in FILES.items()}
        files["units.py"] = digest(FILES["units.py"] + b"\n")
        def check(db, name, **options):
            if name != "pages.py":
                return dict(status="proof_withheld", results=[])
            row = dict(symbol="page", kind="effects", claim="No side effects", requires=["n >= 1"],
                       status="kernel_checked", source_files=files,
                       helper_requirements={"units.py:offset": ["i >= 0"]})
            return dict(status="all_claims_checked", checked=1, results=[row])
        with patch.object(contracts, "certify_file", check):
            report = recheck.run(self.db)
        self.assertEqual(report["checked"], 0)
        self.assertEqual(report["files"], [])
        self.assertIn("Imported source changed", report["reason"])
