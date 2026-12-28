"""Nested source checks must consume the contract selected by their caller."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ap import contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters
from test_helper_binding import SOURCES
from test_helper_vc import CLAIM, RULES


class SourceInputs(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.db = Project(self.root, adapters())

    def prepare(self, lang):
        name = {"python": "count.py", "rust": "count.rs", "java": "Count.java"}.get(lang, "count."+lang)
        prefix = "Count." if lang == "java" else ""
        (self.root / name).write_text(SOURCES[lang])
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, prefix+"count", requires=RULES, ensures=[CLAIM])
        self.file = contracts.file_for(self.db, name)
        self.weak = self.file.read_bytes()
        # Python detects the incompatible zero case before the nested check.
        # Use a compatible rule there to exercise the same snapshot boundary.
        rule = "x >= 0" if lang == "python" else "x > 0"
        contracts.specify(self.db, name, prefix+"twice", requires=[rule])
        contracts.refresh(self.db, name)
        self.strong = self.file.read_bytes()
        self.assertNotEqual(self.strong, self.weak)
        return self.db, name, prefix+"count", CLAIM, RULES

    def transient(self, check, remove=False):
        def substitute(*args, **kw):
            if remove:
                self.file.unlink()
            else:
                self.file.write_bytes(self.weak)
            try:
                return check(*args, **kw)
            finally:
                self.file.write_bytes(self.strong)
        return substitute

    def withheld(self, result):
        self.assertEqual(result["status"], "proof_withheld", result.get("reason"))
        self.assertIn("contract", result["reason"].lower())
        self.assertNotIn("proof", result)
        self.assertNotIn("save_args", result)
        self.assertEqual(self.file.read_bytes(), self.strong)

    def test_source_helper_pin(self):
        for lang in SOURCES:
            args = self.prepare(lang)
            for remove in (False, True):
                with self.subTest(lang=lang, remove=remove):
                    with patch.object(verified, "check", side_effect=self.transient(verified.check, remove)) as nested:
                        self.withheld(contracts.source_proof(*args, standalone_check=True))
                        nested.assert_called_once()

    def test_source_batch_pin(self):
        args = self.prepare("cpp")
        with patch.object(contracts, "source_proof", self.transient(contracts.source_proof)):
            result = contracts.certify_file(*args[:2], selected=args[2])
            self.assertEqual(result["checked"], 0)
            row, = [r for r in result["results"] if r.get("claim") == CLAIM]
            self.withheld(row)
            self.withheld(verified.check(*args[:3]))
            self.withheld(contracts.save_proof(*args))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_source_helper_control(self):
        args = self.prepare("cpp")
        self.assertEqual(contracts.source_proof(*args)["status"], "proof_withheld")
        self.file.write_bytes(self.weak)
        result = contracts.source_proof(*args)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["proof"]["helper_requires"], [])
        self.assertEqual(self.file.read_bytes(), self.weak)
