import contextlib
import io
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, daily, recheck
from ap.core import Project
from ap.frontends import adapters


class RemovedTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve() / "repo"
        root.mkdir()
        env = patch.dict(os.environ, ANYPROOF_HOME=str(root.parent / "cache"))
        env.start()
        self.addCleanup(env.stop)
        self.db = Project(root, adapters())
        self.path = root / "amount.py"
        self.name = self.path.name
        self.source = '''def amount(x: int) -> int:
    """
    >>> amount(1)
    2
    >>> amount(2)
    4
    >>> amount(3)
    6
    """
    return x * 2
'''
        self.path.write_text(self.source)
        c = self.refresh()
        self.rule = c["units"]["amount"]["clauses"][0]["text"]
        daily.confirm(self.db, self.path, "amount", self.rule)

    def refresh(self):
        c, _ = contracts.refresh(self.db, self.path)
        automatic.settle(self.db, self.name)
        return c

    def check_removed(self):
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        row = work["items"][0]
        self.assertEqual(row["open_units"]["amount"], "removed")
        claim = row["removed_contracts"]["amount"][0]
        self.assertEqual(claim["text"], self.rule)
        self.assertNotIn("evidence", claim)
        rows = daily.review(self.db, [self.name])
        self.assertEqual(daily.verdict(rows), 2)
        removed = next(r for r in rows if r["state"] == "removed")
        self.assertEqual(removed["clauses"][0]["evidence"], "removed")
        self.assertEqual(removed["clauses"][0]["text"], self.rule)

    def test_removed_file_audit(self):
        self.path.unlink()
        record = contracts.file_for(self.db, self.name)
        before = record.read_bytes()
        result = recheck.run(self.db)
        self.assertEqual(result["status"], "proof_withheld")
        row, = result["files"]
        self.assertEqual(row["checked"], 0)
        self.assertEqual(row["results"], [])
        old = row["removed_contracts"]["amount"][0]
        self.assertEqual(old["text"], self.rule)
        self.assertEqual(set(old), {"id", "kind", "text", "origin"})
        self.assertEqual(record.read_bytes(), before)

    def test_removed_function_audit(self):
        self.path.write_text(self.source.replace("amount", "double"))
        self.refresh()
        record = contracts.file_for(self.db, self.name)
        before = record.read_bytes()
        proof = dict(status="kernel_checked", sha256=contracts.digest(self.path.read_bytes()))
        with patch.object(contracts, "source_proof", return_value=proof):
            report = contracts.certify_file(self.db, self.name)
            self.assertEqual(report["status"], "partial")
            self.assertEqual(report["checked"], 1)
            self.assertEqual([r["symbol"] for r in report["results"]], ["double"])
            self.assertIn("amount", report["removed_contracts"])
            focused = contracts.certify_file(self.db, self.name, selected="double")
            self.assertEqual(focused["status"], "all_claims_checked")
            self.assertNotIn("removed_contracts", focused)
            stream = io.StringIO()
            with contextlib.redirect_stdout(stream):
                self.assertEqual(recheck.cli(self.db, []), 2)
            self.assertIn("Removed function amount", stream.getvalue())
        self.assertEqual(record.read_bytes(), before)

    def test_rename(self):
        self.path.write_text(self.source.replace("amount", "double"))
        self.refresh()
        c = self.refresh()
        self.assertNotIn("confirmed_scope", c["units"]["double"]["clauses"][0])
        self.assertIn("removed units", contracts.headline(c))
        self.assertEqual(contracts.coverage(self.db, write=False)["units"]["removed"], 1)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(contracts.cli(self.db, ["contract", self.name]), 2)
        self.check_removed()
        automatic.itemfile(self.db, self.name).unlink(missing_ok=True)
        self.check_removed()
        self.assertFalse(automatic.itemfile(self.db, self.name).exists())
        self.path.write_text(self.source + self.path.read_text())
        self.refresh()
        self.assertEqual(automatic.work(self.db)["attention"], 0)

    def test_deleted_file(self):
        self.path.unlink()
        self.check_removed()
        automatic.itemfile(self.db, self.name).unlink(missing_ok=True)
        self.check_removed()

    def test_drop(self):
        self.path.write_text(self.source.replace("amount", "double"))
        c = self.refresh()
        self.check_removed()
        clause = c["removed"]["amount"]["clauses"][0]["id"]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(contracts.cli(self.db, ["contract", self.name, "--drop", "amount", clause]), 0)
        self.assertEqual(automatic.work(self.db)["attention"], 0)

    def test_unobserved_edit(self):
        task = automatic.itemfile(self.db, self.name)
        task.unlink(missing_ok=True)
        record = contracts.file_for(self.db, self.name)
        before = record.read_bytes()
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        stamp = self.path.stat()
        self.path.write_text(self.source.replace("x * 2", "x * 3"))
        os.utime(self.path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        row = work["items"][0]
        self.assertTrue(row["stale"])
        self.assertEqual(row["path"], self.name)
        self.assertEqual(row["evidence"], {})
        self.assertNotIn("proved", str(row))
        self.assertEqual(record.read_bytes(), before)
        self.assertFalse(task.exists())
        self.path.write_text(self.source)
        self.assertEqual(automatic.work(self.db)["attention"], 0)

    def test_concurrent_save(self):
        record = contracts.file_for(self.db, self.name)
        before = record.read_bytes()
        original = contracts.units.extract

        def replace_source(name, raw):
            self.path.write_text(self.source.replace("x * 2", "x * 3"))
            return original(name, raw)

        for write in (False, True):
            self.path.write_text(self.source)
            with patch.object(contracts.units, "extract", side_effect=replace_source):
                with self.assertRaisesRegex(ValueError, "changed during"):
                    contracts.refresh(self.db, self.path, write=write)
            self.assertEqual(record.read_bytes(), before)

    def test_failed_replay_without_cache(self):
        import json
        task = automatic.itemfile(self.db, self.name)
        task.unlink(missing_ok=True)
        record = contracts.file_for(self.db, self.name)
        saved = json.loads(record.read_bytes())
        proof = saved["units"]["amount"]["clauses"][0]["evidence"]["certificate"]
        proof["claim"] = "result == x * 3"
        record.write_text(json.dumps(saved))
        row = automatic.work(self.db)["items"][0]
        self.assertTrue(row["attention"])
        self.assertIn("certificate", str(row["details"]).lower())
        self.assertEqual(row["evidence"], {})

    def test_oversized_tail(self):
        prefix = b"#" * (contracts.units.LIMIT + 2)
        self.path.write_bytes(prefix + b"A")
        first = self.refresh()
        self.path.write_bytes(prefix + b"B")
        second = self.refresh()
        a, b = (next(iter(c["units"].values())) for c in (first, second))
        self.assertNotEqual(a["fingerprint"], b["fingerprint"])
        self.assertEqual(b["body_sha256"], second["sha256"])

    def test_uncached_caller(self):
        other = self.path.with_name("invoice.py")
        other.write_text("from amount import amount\ndef total(x: int): return amount(x)\n")
        c, _ = contracts.refresh(self.db, other)
        self.assertTrue(c["units"]["total"]["uses"])
        automatic.itemfile(self.db, self.name).unlink(missing_ok=True)
        self.path.write_text(self.source.replace("x * 2", "x * 3"))
        rows = {row["path"]: row for row in automatic.work(self.db)["items"]}
        self.assertEqual(set(rows), {self.name, other.name})
        self.assertTrue(all(row["stale"] and not row["evidence"] for row in rows.values()))
        self.assertIn("dependency", str(rows[other.name]["details"]))
        automatic.save(automatic.itemfile(self.db, other.name),
                       dict(path=other.name, contract=True, sha256=c["sha256"], evidence={}, details=[]))
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        self.assertEqual(work["items"][0]["affected_inputs"], [self.name])

    def test_refutation_survives_cache_loss(self):
        self.path.write_text(self.source.replace("x * 2", "x * 3"))
        c = self.refresh()
        self.assertEqual(contracts.state(c["units"]["amount"]), "refuted")
        task = automatic.itemfile(self.db, self.name)
        task.unlink(missing_ok=True)
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        self.assertEqual(work["items"][0]["contract_failures"], {"amount": "refuted"})
        self.assertFalse(task.exists())
