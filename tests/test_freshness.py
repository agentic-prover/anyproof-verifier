"""Regressions for evidence reuse after a change outside the caller."""
import json
from pathlib import Path
import sys
import os
import subprocess
from unittest.mock import patch
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, review
from ap.core import Project
from ap.frontends import adapters


class FreshnessTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())

    def checked(self, name, source, requires=()):
        path = name + ".py"
        (self.root/path).write_text(source)
        contracts.refresh(self.db, path)
        contracts.specify(self.db, path, name, requires=requires, ensures=["returns the input"])
        c, _ = contracts.refresh(self.db, path)
        unit = c["units"][name]
        contracts.attach(unit, unit["clauses"][-1], "tests_passed", "fixture")
        contracts.store(self.db, c)
        self.assertEqual(contracts.state(unit), "checked")

    def graph(self):
        self.checked("leaf", "SHIFT = 0\ndef leaf(n): return n + SHIFT\n")
        self.checked("middle", "from leaf import leaf\ndef middle(n): return leaf(n)\n")
        self.checked("outer", "from middle import middle\ndef outer(n): return middle(n)\n")

    def outer(self):
        c, _ = contracts.refresh(self.db, "outer.py", write=False)
        return contracts.view(c)["units"]["outer"]

    def test_caller_separates_evidence(self):
        self.graph()
        c = contracts.load(self.db, "middle.py")
        unit = c["units"]["middle"]
        for status, key in [("proved", "model_proved"), ("tests_passed", "tests_passed"),
                            ("no_counterexample_reported", "no_counterexample_reported")]:
            unit["clauses"][-1].pop("evidence", None)
            contracts.attach(unit, unit["clauses"][-1], status, "fixture")
            contracts.store(self.db, c)
            use = self.outer()["uses"][0]
            self.assertEqual(use[key], ["returns the input"])
            self.assertNotIn("may_rely_on", use)
            if status != "proved":
                self.assertNotIn("model_proved", use)

    def test_catalogue_checks_live_dependencies(self):
        self.graph()
        ledger = {p: p.read_bytes() for p in (self.db.store/"contracts").glob("*.json")}
        original = (self.root/"leaf.py").read_bytes()
        for replacement in (b"SHIFT = 1\ndef leaf(n): return n + SHIFT\n", None):
            leaf = self.root/"leaf.py"
            if replacement:
                leaf.write_bytes(replacement)
            else:
                leaf.unlink()
            text = contracts.catalogue(self.db).read_text()
            self.assertEqual(text.count("- state: **stale**"), 3)
            self.assertNotIn("[checked]", text)
            self.assertNotIn("tests_passed by fixture", text)
            self.assertNotIn("**checked**", text)
            self.assertEqual(ledger, {p: p.read_bytes() for p in ledger})
        leaf.write_bytes(original)
        text = contracts.catalogue(self.db).read_text()
        self.assertEqual(text.count("tests_passed by fixture"), 3)

    def test_catalogue_requirement_change(self):
        self.graph()
        contracts.specify(self.db, "leaf.py", "leaf", requires=["n > 0"])
        text = contracts.catalogue(self.db).read_text()
        self.assertNotIn("tests_passed by fixture", text)
        self.assertEqual(text.count("- state: **stale**"), 3)
        self.assertIn("in leaf.py [stale]", text)
        self.assertIn("in middle.py [stale]", text)

    def test_example_change_hides_helper_guarantee(self):
        (self.root/"leaf.py").write_text("def leaf(n: int): return n + 1\n")
        tests = self.root/"test_leaf.py"
        tests.write_text("from leaf import leaf\ndef test_values():\n"
                         "    assert leaf(0) == 1\n    assert leaf(1) == 2\n    assert leaf(2) == 3\n")
        contracts.refresh(self.db, "leaf.py")
        self.checked("outer", "from leaf import leaf\ndef outer(n): return leaf(n)\n")
        self.assertTrue(self.outer()["uses"][0]["model_proved"])
        guarantees = contracts.lookup(self.db, "leaf")["matches"][0]["guarantees"]
        learned = next(row for row in guarantees if row.get("review_intent"))
        self.assertEqual(learned["assurance"]["certificate"], "checked")
        self.assertEqual(learned["assurance"]["end_to_end"], "not established")
        text = contracts.catalogue(self.db).read_text()
        self.assertIn("model proved by z3-examples, certificate checked, translation validated", text)
        self.assertIn("inferred intent needs review", text)
        tests.write_text(tests.read_text().replace("== 3", "== 4"))
        use = self.outer()["uses"][0]
        self.assertEqual(use["state"], "stale")
        self.assertNotIn("model_proved", use)
        text = contracts.catalogue(self.db).read_text()
        self.assertIn("Example inputs changed", text)
        self.assertNotIn("model proved by z3-examples", text)
        self.assertIn("in leaf.py [stale]", text)

    def test_lookup_tracks_new_symbols_without_reindexing(self):
        self.graph()
        (self.root/"leaf.py").write_text("def leaf(n): return n\ndef new_name(n): return n\n")
        with patch.object(contracts, "index", wraps=contracts.index) as build:
            result = contracts.lookup(self.db, "new_name")
            self.assertEqual(build.call_count, 1)
        self.assertEqual([r["path"] for r in result["matches"]], ["leaf.py"])

    def test_reuse_shows_only_current_counterexample(self):
        leaf = self.root/"leaf.py"
        leaf.write_text("def leaf(n: int): return n + 2\n")
        contracts.refresh(self.db, "leaf.py")
        contracts.specify(self.db, "leaf.py", "leaf", ensures=["result == n + 1"])
        def guarantee():
            return contracts.lookup(self.db, "leaf")["matches"][0]["guarantees"][0]
        note = guarantee()["counterexample"]
        self.assertIn("expected", note)
        self.assertIn(note, contracts.catalogue(self.db).read_text())
        leaf.write_text("def leaf(n: int): return n + 1\n")
        self.assertNotIn("counterexample", guarantee())
        self.assertNotIn(note, contracts.catalogue(self.db).read_text())

    def test_transitive_source_change(self):
        self.graph()
        self.assertIn("tests_passed", self.outer()["uses"][0])
        (self.root/"leaf.py").write_text("SHIFT = 1\ndef leaf(n): return n + SHIFT\n")
        for refresh in (None, "leaf.py", "middle.py"):
            if refresh:
                contracts.refresh(self.db, refresh)
            row = self.outer()
            self.assertEqual(row["state"], "stale", refresh)
            self.assertNotIn("tests_passed", row["uses"][0], refresh)
        self.assertEqual(contracts.lookup(self.db, "outer")["matches"][0]["state"], "stale")

    def test_saved_evidence_wording(self):
        name = "count.cpp"
        path = self.root / name
        path.write_text("int count(int n) { return n; }")
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "count", ensures=["result == n"])
        with patch.dict(os.environ, ANYPROOF_HOME=str(self.root/"cache")):
            c = contracts.load(self.db, name)
            row = dict(path=name, contract=contracts.file_for_name(name), sha256=c["sha256"],
                       details=[], attention=True, evidence={})
            automatic.contract_feedback(self.db, row, c)
            task = automatic.itemfile(self.db, name)
            automatic.save(task, row)
            before = task.read_bytes()
            info = automatic.work(self.db)["items"][0]
            self.assertIn("no saved evidence", info["evidence_note"])
            self.assertEqual(info["details"][-1], info["evidence_note"])
            self.assertEqual(info["open_units"], {"count": "unchecked"})
            self.assertTrue(info["attention"])
            self.assertEqual(info["evidence"], {})
            path.write_text("int count(int n) { return n + 1; }")
            stale = automatic.work(self.db)["items"][0]
            self.assertTrue(stale["stale"])
            self.assertNotIn("evidence_note", stale)
            self.assertEqual(before, task.read_bytes())

    def test_review_and_queue_recheck_without_hooks(self):
        self.graph()
        for args in (["init", "-q"], ["add", "leaf.py", "middle.py", "outer.py"],
                     ["-c", "user.name=QA", "-c", "user.email=qa@example.invalid", "commit", "-qm", "base"]):
            subprocess.run(["git", *args], cwd=self.root, check=True)
        with patch.dict(os.environ, ANYPROOF_HOME=str(self.root/"cache")):
            row = dict(path="outer.py", contract=contracts.file_for_name("outer.py"), attention=False,
                       details=[], evidence={"fixture": {"status": "tests_passed"}})
            c = contracts.load(self.db, "outer.py")
            row["sha256"] = c["sha256"]
            automatic.contract_feedback(self.db, row, c)
            file = automatic.itemfile(self.db, "outer.py")
            automatic.save(file, row)
            before = file.read_bytes()
            self.assertEqual(automatic.work(self.db)["attention"], 0)
            (self.root/"leaf.py").write_text("SHIFT = 2\ndef leaf(n): return n + SHIFT\n")
            work = automatic.work(self.db)
            self.assertEqual(work["attention"], 1)
            self.assertEqual(work["items"][0]["evidence"], {})
            self.assertNotIn("checked:", str(work["items"]))
            self.assertEqual(before, file.read_bytes())
            with patch.object(Path, "cwd", return_value=self.root):
                items = {r["path"]: r for r in review.review()}
            self.assertEqual(items["outer.py"]["state"], "stale")
            self.assertEqual(items["outer.py"]["affected_by"], ["middle.py"])

    def test_module_globals_and_imports_invalidate(self):
        self.checked("leaf", "SHIFT = 0\ndef leaf(n): return n + SHIFT\n")
        for prefix in ["SHIFT = 1", "from settings import SHIFT"]:
            (self.root/"leaf.py").write_text(prefix + "\ndef leaf(n): return n + SHIFT\n")
            c, _ = contracts.refresh(self.db, "leaf.py", write=False)
            self.assertEqual(contracts.state(c["units"]["leaf"]), "stale")

    def test_dependency_cycle_terminates_and_stabilizes(self):
        self.checked("one", "from two import two\ndef one(n): return two(n-1) if n else 0\n")
        self.checked("two", "from one import one\ndef two(n): return one(n-1) if n else 0\n")
        for name in ("one", "two", "one", "two"):
            contracts.refresh(self.db, name+".py")
        for name in ("one", "two"):
            c, changes = contracts.refresh(self.db, name+".py")
            self.assertEqual(changes["context"], [])
            self.assertEqual(len(c["units"][name]["uses"]), 1)

    def test_missing_dependency(self):
        self.graph()
        (self.root/"leaf.py").unlink()
        self.assertEqual(self.outer()["state"], "stale")
        self.assertEqual(self.outer()["uses"][0]["state"], "stale")

    def test_transitive_precondition_and_unrelated_edit(self):
        self.graph()
        self.checked("other", "def other(n): return n\n")
        (self.root/"other.py").write_text("def other(n): return -n\n")
        self.assertEqual(self.outer()["state"], "checked")
        contracts.specify(self.db, "leaf.py", "leaf", requires=["n > 0"])
        self.assertEqual(self.outer()["state"], "stale")

    def test_modified_clause_does_not_inherit_result(self):
        self.checked("leaf", "def leaf(n): return n\n")
        path = contracts.file_for(self.db, "leaf.py")
        old = json.loads(path.read_text())
        old["units"]["leaf"]["clauses"][0]["text"] = "result is always zero"
        path.write_text(json.dumps(old))
        item = contracts.lookup(self.db, "leaf")["matches"][0]
        self.assertEqual(item["state"], "stale")
        self.assertEqual(item["guarantees"][0]["evidence"], "stale")

    def test_removing_requirement_invalidates_bounded_check(self):
        self.checked("leaf", "def leaf(n): return abs(n)\n", ["n >= 0"])
        view = contracts.drop(self.db, "leaf.py", "leaf", "c1")
        self.assertEqual(view["units"]["leaf"]["state"], "stale")
