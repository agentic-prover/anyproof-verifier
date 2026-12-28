import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import automatic, contracts, daily
from ap.core import Project
from ap.frontends import adapters


class ConfirmationTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()/"repo"
        self.root.mkdir()
        home = patch.dict(os.environ, ANYPROOF_HOME=str(self.root.parent/"cache"))
        home.start()
        self.addCleanup(home.stop)
        self.db = Project(self.root, adapters())
        self.path = self.root/"price.py"
        self.file = contracts.file_for(self.db, self.path.name)
        self.write(8)
        examples = self.root/"test_price.py"
        examples.write_text("from price import total\ndef test_totals():\n"
                            "    assert total(1) == 9\n    assert total(2) == 10\n"
                            "    assert total(0, fee=0) == 0\n    assert total(3, fee=-1) == 2\n")
        c, _ = contracts.refresh(self.db, self.path)
        self.rule = c["units"]["total"]["clauses"][0]["text"]
        daily.confirm(self.db, self.path, "total", self.rule)
        examples.unlink()

    def write(self, fee, expr="x + fee"):
        self.path.write_text(f"def total(x: int, *, fee: int = {fee}): return {expr}\n")

    def status(self):
        return daily.review(self.db, ["price.py"])[0]

    def cli(self, *args):
        return subprocess.run([sys.executable, "-I", str(ROOT/"anyproof.py"), *args],
                              cwd=self.root, text=True, capture_output=True, timeout=15)

    def test_default_change_is_visible_even_after_examples_removed(self):
        self.write(9)
        original = self.file.read_bytes()
        row = self.status()
        self.assertEqual(row["state"], "review", row)
        self.assertIn("fee: int=8", row["reason"])
        self.assertIn("fee: int=9", row["reason"])
        self.assertEqual(row["clauses"][0]["evidence"], "proved by z3-examples")
        self.assertEqual(self.file.read_bytes(), original)
        self.assertEqual(contracts.lookup(self.db, "total")["matches"][0]["state"], "review")
        for i in range(2):
            c, changes = contracts.refresh(self.db, self.path)
            automatic.settle(self.db, self.path.name)
            self.assertEqual(contracts.state(c["units"]["total"]), "review")
            item = automatic.work(self.db)["items"][0]
            self.assertTrue(item["attention"])
            self.assertIn("fee: int=8", item["details"][0])
        self.write(8)
        self.assertEqual(self.status()["state"], "checked")

    def test_scope_review_requires_exact_current_inputs(self):
        self.write(9)
        result = self.cli("status", "price.py")
        self.assertEqual(result.returncode, 2)
        command = next(line.split("run ", 1)[1] for line in result.stdout.splitlines() if "--scope" in line)
        args = shlex.split(command)[1:]
        self.assertEqual(self.cli("confirm", "price.py", "total", self.rule).returncode, 2)
        self.write(10)
        self.assertEqual(self.cli(*args).returncode, 2)
        self.write(9)
        accepted = self.cli(*args)
        self.assertEqual(accepted.returncode, 0, accepted.stderr)
        self.assertEqual(self.status()["state"], "checked")
        self.assertEqual(self.cli(*args).returncode, 2)
        self.write(8)
        self.assertEqual(self.status()["state"], "review")

    def test_new_assumption_requires_review(self):
        contracts.specify(self.db, self.path, "total", requires=["x >= 0"])
        row = self.status()
        self.assertEqual(row["state"], "review", row)
        self.assertIn("x >= 0", row["reason"])
        self.assertIn("requirements", row["reason"].lower())

    def test_body_only_edit_and_real_failure(self):
        self.write(8, "fee + x")
        self.assertEqual(self.status()["state"], "checked")
        self.write(9, "fee - x")
        self.assertEqual(self.status()["state"], "refuted")
        self.assertNotIn("--scope", self.cli("status", "price.py").stdout)

    def test_legacy_record_does_not_invent_reviewed_inputs(self):
        data = json.loads(self.file.read_bytes())
        data["units"]["total"]["clauses"][0].pop("confirmed_scope", None)
        self.file.write_text(json.dumps(data))
        self.assertEqual(self.status()["state"], "review")
        self.assertIn("not recorded", self.status()["reason"])

    def test_review_reports_changed_contract_in_git(self):
        for args in (["init", "-q"], ["add", "price.py"], ["-c", "user.name=QA", "-c",
                     "user.email=qa@example.invalid", "commit", "-qm", "baseline"]):
            subprocess.run(["git", *args], cwd=self.root, check=True)
        self.write(10)
        result = self.cli("review", "--json")
        self.assertEqual(result.returncode, 2, result.stdout)
        row = json.loads(result.stdout)["items"][0]
        self.assertEqual(row["state"], "review", row)
        self.assertIn("fee: int=10", row["reason"])
        self.assertIn("fee: int=8", self.cli("review").stdout)

    def test_edited_claim_cannot_inherit_intent(self):
        data = json.loads(self.file.read_bytes())
        data["units"]["total"]["clauses"][0]["text"] = "result == fee + x"
        self.file.write_text(json.dumps(data))
        row = self.status()
        self.assertEqual(row["state"], "review", row)
        self.assertIn("Rule changed", row["reason"])
