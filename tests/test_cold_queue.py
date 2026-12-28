"""An empty hook cache must not hide explicit contracts without evidence."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts
from ap.core import Project
from ap.frontends import adapters


class ColdQueueTests(unittest.TestCase):
    def test_unsaved_evidence(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, ANYPROOF_HOME=tmp):
            root = Path(tmp).resolve() / "repo"
            root.mkdir()
            db = Project(root, adapters())
            for suffix in ("c", "cpp"):
                name = "tick." + suffix
                (root / name).write_text("int tick(int n) { return 60 * (n + 1); }\n")
                contracts.refresh(db, name)
                contracts.specify(db, name, "tick", requires=["0 <= n < 1440"],
                                  ensures=["result == 60 * n + 60"])
                self.assertFalse(automatic.itemfile(db, name).exists())
            before = {p: p.read_bytes() for p in root.rglob("*") if p.is_file()}
            result = automatic.work(db)
            self.assertEqual(result["attention"], 2)
            self.assertEqual({r["path"] for r in result["items"]}, {"tick.c", "tick.cpp"})
            for row in result["items"]:
                self.assertEqual(row["open_units"], {"tick": "unchecked"})
                self.assertIn("read-only", row["evidence_note"])
                self.assertFalse(row["evidence"])
                self.assertFalse(automatic.itemfile(db, row["path"]).exists())
            self.assertEqual(before, {p: p.read_bytes() for p in root.rglob("*") if p.is_file()})
            (root / "tick.cpp").write_text("int tick(int n) { return n; }\n")
            rows = {r["path"]: r for r in automatic.work(db)["items"]}
            self.assertTrue(rows["tick.cpp"]["stale"])
            self.assertNotIn("evidence_note", rows["tick.cpp"])
            self.assertEqual(rows["tick.c"]["open_units"], {"tick": "unchecked"})
