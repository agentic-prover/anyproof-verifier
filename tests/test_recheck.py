import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, recheck
from ap.core import Project
from ap.frontends import adapters


class RecheckTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.p = self.root/"value.c"
        self.p.write_text("int value(int n){ return n; }")
        contracts.refresh(self.db, self.p)
        contracts.specify(self.db, self.p, "value", ensures=["result == n"])
        self.record = contracts.file_for(self.db, self.p.name)

    def test_empty_and_malformed(self):
        self.record.unlink()
        self.assertEqual(recheck.run(self.db)["status"], "proof_withheld")
        self.record.write_text("{")
        result = recheck.run(self.db)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("reason", result["files"][0])

    def test_input_change(self):
        def change(*args, **kwargs):
            self.p.write_text("int value(int n){return 0;}")
            return dict(status="all_claims_checked", checked=1)
        with patch.object(contracts, "certify_file", side_effect=change):
            r = recheck.run(self.db)
        self.assertEqual(r["checked"], 0)
        self.assertEqual(r["files"], [])
        self.assertIn("Discarding", r["reason"])

    def test_engine_change(self):
        with patch.object(recheck, "verifier_identity", side_effect=["before", "after"]), patch.object(
                contracts, "certify_file", return_value=dict(status="all_claims_checked", checked=1)):
            result = recheck.run(self.db)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["checked"], 0)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_recheck_and_missing(self):
        before = self.record.read_bytes()
        result = recheck.run(self.db)
        self.assertEqual(result["status"], "all_claims_checked", result)
        self.assertEqual(result["checked"], 1)
        previous = self.root/"before.json"
        result["verifier_sha256"] = "old version"
        previous.write_text(json.dumps(result))
        with patch.object(kernel, "LEAN", self.root/"absent"):
            changed = recheck.run(self.db, previous.name)
            self.assertTrue(changed["verifier_changed"])
            self.assertEqual(changed["checked"], 0)
        self.assertEqual(self.record.read_bytes(), before)
        self.record.unlink()
        dropped = recheck.run(self.db, previous.name)
        self.assertEqual(dropped["missing"], [["value.c", "value", "result == n", []]])
        self.assertEqual(dropped["status"], "proof_withheld")

    def test_recheck_frame_omissions(self):
        previous = self.root / "prior.json"
        def row(kind, text, rules=None):
            return dict(symbol="value", kind=kind, claim=text, requires=rules or [], status="kernel_checked")
        def checked(*items):
            return dict(status="all_claims_checked", checked=len(items), results=list(items))
        output = row("ensures", "result == n")
        effect = row("effects", "No side effects")
        raises = row("raises", "No exceptions for valid inputs")
        def check(file, prior=None):
            with patch.object(contracts, "certify_file", return_value=file):
                return recheck.run(self.db, prior)
        first = check(checked(output, effect, raises))
        # An older report has no typed omission field.
        first.pop("missing_claims")
        previous.write_text(json.dumps(first))
        changed = check(checked(output, row("ensures", effect["claim"]), row("raises", raises["claim"],
                                                                              ["n > 0"])), previous.name)
        self.assertEqual(changed["status"], "partial")
        self.assertEqual([gap["kind"] for gap in changed["missing_claims"]], ["effects", "raises"])
        self.assertEqual(changed["checked"], 3)
        missing = check(checked(output), previous.name)
        for _ in range(2):
            previous.write_text(json.dumps(missing))
            missing = check(checked(output), previous.name)
            self.assertEqual(missing["status"], "partial")
            self.assertEqual(len(missing["missing_claims"]), 2)
        restored = check(checked(output, raises, effect), previous.name)
        self.assertEqual(restored["status"], "all_claims_checked")
        self.assertEqual(restored["missing"], [])

    def test_recheck_prior_integrity(self):
        previous = self.root / "prior.json"
        item = dict(kind="ensures", symbol="value", claim="result == n", requires=[], status="kernel_checked")
        file = dict(status="all_claims_checked", checked=1, results=[item])
        with patch.object(contracts, "certify_file", return_value=file):
            first = recheck.run(self.db)
            first["missing"] = [["value.c", "value", "result == n", []]]
            previous.write_text(json.dumps(first))
            self.assertEqual(recheck.run(self.db, previous.name)["status"], "proof_withheld")
            first.pop("missing_claims")
            previous.write_text(json.dumps(first))
            dropped = recheck.run(self.db, previous.name)
            self.assertEqual(dropped["missing"], first["missing"])
            first["files"][0]["results"] = []
            previous.write_text(json.dumps(first))
            self.assertEqual(recheck.run(self.db, previous.name)["checked"], 0)

    def test_recheck_prior_race(self):
        previous = self.root / "prior.json"
        previous.write_text(json.dumps(dict(format=recheck.FORMAT, records=0, checked=0, files=[],
                                            verifier_sha256="previous")))
        def change(*args, **kwargs):
            previous.write_text("{}")
            return dict(status="all_claims_checked", checked=1)
        with patch.object(contracts, "certify_file", side_effect=change):
            result = recheck.run(self.db, previous.name)
        self.assertEqual(result["checked"], 0)
        self.assertIn("Previous report changed", result["reason"])

    def test_recheck_retained_obligations(self):
        old = dict(format=recheck.FORMAT, records=1, checked=0, files=[
            dict(path="value.c", removed_contracts={"gone": [
                dict(kind="requires", text="n >= 0"), dict(kind="effects", text="No side effects")]})])
        key = ("value.c", "effects", "gone", "No side effects", ("n >= 0",))
        self.assertEqual(recheck.previous_claims(old), {key: 1})
        old["missing_claims"] = [dict(path=key[0], kind=key[1], symbol=key[2], claim=key[3], requires=list(key[4]))]
        old["missing"] = [[key[0], key[2], key[3], list(key[4])]]
        self.assertEqual(recheck.previous_claims(old), {key: 1})

    def test_exhaustive(self):
        claims = ["result == n" + " + 0"*i for i in range(6)]
        contracts.specify(self.db, self.p, "value", ensures=claims)
        with patch.object(kernel, "LEAN", self.root/"absent"):
            r = recheck.run(self.db)
        rows = r["files"][0]["results"]
        self.assertEqual(len(rows), 6)
        self.assertTrue(all("unavailable" in item["reason"] for item in rows))
