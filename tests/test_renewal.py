"""Explicit renewal must never confer trust from old certificate metadata."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, kernel, recheck
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class RenewalTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        env = patch.dict(os.environ, ANYPROOF_HOME=str(self.root / "cache"))
        env.start()
        self.addCleanup(env.stop)
        self.db = Project(self.root, adapters())
        self.name = "tick.cpp"
        self.source = self.root / self.name
        self.source.write_text("int tick(int n) {return n+1;}")
        self.rules = ["0 <= n < 100"]
        self.claim = "result == n + 1"
        contracts.refresh(self.db, self.name)
        contracts.specify(self.db, self.name, "tick", requires=self.rules, ensures=[self.claim])
        proof = contracts.save_proof(self.db, self.name, "tick", self.claim, self.rules)
        self.assertTrue(proof.get("saved"), proof.get("reason"))
        self.file = contracts.file_for(self.db, self.name)
        data = json.loads(self.file.read_bytes())
        data["units"]["tick"]["clauses"][-1]["evidence"]["certificate"]["theorem_sha256"] = "0" * 64
        self.file.write_text(json.dumps(data))
        self.stale = self.file.read_bytes()

    def test_renew_stale(self):
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        self.assertEqual(work["items"][0]["renewal"], {"path": self.name})
        self.assertEqual(self.file.read_bytes(), self.stale)
        result = recheck.renew(self.db, self.name)
        self.assertEqual(result["renewed"], 1, result)
        self.assertTrue(result["saved"])
        row, = result["results"]
        self.assertEqual(row["previous"], "0" * 64)
        self.assertEqual((row["claim"], row["requires"]), (self.claim, self.rules))
        self.assertNotEqual(row["previous"], row["current"])
        fresh = self.file.read_bytes()
        contracts.replay_lean.cache_clear()
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        self.assertFalse(recheck.renew(self.db, self.name)["saved"])
        self.assertEqual(self.file.read_bytes(), fresh)

    def test_renew_refusal(self):
        for kind in ("domain", "claim", "extra", "waiver", "format", "failed", "source"):
            with self.subTest(kind=kind):
                data = json.loads(self.stale)
                unit = data["units"]["tick"]
                rule, claim = unit["clauses"]
                cert = claim["evidence"]["certificate"]
                if kind == "domain":
                    rule["text"] = "0 <= n < 50"
                elif kind == "claim":
                    claim["text"] = "result == n - 1"
                elif kind == "extra":
                    cert["theorem"] = "untrusted"
                elif kind == "waiver":
                    unit["waived"] = True
                elif kind == "format":
                    cert["format"] = "other"
                elif kind == "failed":
                    claim["evidence"]["status"] = "refuted"
                else:
                    self.source.write_text("int tick(int n){return n-1;}")
                self.file.write_text(json.dumps(data))
                before = self.file.read_bytes()
                self.assertFalse(recheck.renew(self.db, self.name)["saved"])
                self.assertEqual(self.file.read_bytes(), before)

    def test_renew_race(self):
        store = contracts.store
        def change(*args, **kwargs):
            self.file.write_bytes(self.stale + b" ")
            return store(*args, **kwargs)
        with patch.object(contracts, "store", side_effect=change):
            result = recheck.renew(self.db, self.name)
        self.assertFalse(result["saved"])
        self.assertEqual(self.file.read_bytes(), self.stale + b" ")

    def test_renew_interrupted(self):
        with patch.object(contracts, "source_proof", return_value={"status": "conditional_kernel_checked"}):
            self.assertFalse(recheck.renew(self.db, self.name)["saved"])
        with patch.object(kernel, "LEAN", self.root / "missing"):
            self.assertFalse(recheck.renew(self.db, self.name)["saved"])
        self.assertEqual(self.file.read_bytes(), self.stale)
