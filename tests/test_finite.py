import ast
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import composition, contracts, examples, finite_certificate as finite, planner
from ap.core import Project
from ap.frontends import adapters


class FiniteTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.db = Project(self.root, adapters())
        self.claim = "result == 12 - 2 * n"
        self.req = ["0 <= n < 7"]
        for name, code, claim in [
            ("double", "def double(n: int): return 2 * n", "result == n * 2"),
            ("tick", "from double import double as twice\ndef tick(n: int):\n"
                     "    if n == 6: return 12\n    return twice(n)", "result == 2 * n"),
            ("left", "from tick import tick\ndef left(n: int):\n    t = tick(n)\n    return 12 - t", self.claim)]:
            path = name + ".py"
            (self.root/path).write_text(code + "\n")
            contracts.refresh(self.db, path)
            contracts.specify(self.db, path, name, requires=self.req, ensures=[claim])

    def unit(self):
        return contracts.refresh(self.db, "left.py")[0]["units"]["left"]

    def test_standalone_replay(self):
        self.unit()
        stored = contracts.load(self.db, "left.py")
        clause = contracts.view(stored)["units"]["left"]["clauses"][-1]
        self.assertEqual(clause["assurance"]["source_cases"], 7)
        self.assertEqual(clause["assurance"]["translation"], "not established")
        self.assertEqual(clause["assurance"]["end_to_end"], "not established")
        cert = clause["certificate"]
        self.assertEqual(len(cert["files"]), 3)
        self.assertEqual(planner.composition_plan(self.db, "left.py", "left", self.claim)["status"], "proved")
        path = self.root/"proof.json"
        def replay(artifact, req=self.req, claim=self.claim):
            path.write_text(json.dumps(artifact))
            return subprocess.run([sys.executable, "-I", "-S", str(ROOT/"ap/finite_certificate.py"),
                str(self.root), "left.py", "left", json.dumps(req), claim, str(path)],
                capture_output=True, text=True).returncode
        self.assertEqual(replay(cert), 0)
        self.assertEqual(replay(contracts.view(stored)), 0)
        self.assertEqual(replay(stored), 0)
        self.assertNotEqual(replay(cert, ["0 <= n < 6"]), 0)
        self.assertNotEqual(replay(cert, claim="result >= 1"), 0)
        self.assertNotEqual(replay(dict(cert, cases=6)), 0)
        bad = copy.deepcopy(cert)
        bad["files"]["../outside.py"] = "unused"
        self.assertNotEqual(replay(bad), 0)
        (self.root/"double.py").write_text("def double(n: int): return 3 * n\n")
        self.assertNotEqual(replay(cert), 0)
        loaded = contracts.load(self.db, "left.py")["units"]["left"]
        self.assertEqual(contracts.state(loaded), "stale")

    def test_corrupt_translation_withholds_proof(self):
        (self.root/"tick.py").write_text("from double import double as twice\ndef tick(n: int):\n"
                                        "    if n == 6: return 13\n    return twice(n)\n")
        contracts.refresh(self.db, "tick.py")
        original = examples.expression
        def incorrect(node, env):
            if isinstance(node, ast.Constant) and node.value == 13:
                node = ast.Constant(value=12)
            return original(node, env)
        with patch.object(examples, "expression", incorrect):
            u = self.unit()
            self.assertEqual(contracts.state(u), "review")
            self.assertIn("left(6,)", u["translation_issue"])
            self.assertNotIn("evidence", u["clauses"][-1])
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_decline_unbounded_or_incomplete_domain(self):
        for bounds in [[], ["n < 5"], ["0 <= n < 0"], ["0 <= n < 4097"], ["0 <= other < 5"],
                       ["0 <= n < 4", "0 <= n < 2"], ["0 <= n < 4 or n == 7"]]:
            with self.assertRaises(finite.Unsupported):
                finite.domain(["n"], bounds)
        self.assertEqual(list(finite.domain(["x"], ["-3 < x <= 1"])[0]), [-2, -1, 0, 1])

    def test_forged_counts_and_changed_assumptions(self):
        self.unit()
        path = contracts.file_for(self.db, "left.py")
        original = path.read_bytes()
        for change in ("cases", "bounds", "removed"):
            data = json.loads(original)
            unit = data["units"]["left"]
            evidence = unit["clauses"][-1]["evidence"]
            if change == "bounds":
                unit["clauses"][0]["text"] = "0 <= n < 5"
            elif change == "cases":
                evidence["certificate"]["cases"] = 5
            else:
                evidence.pop("certificate")
            path.write_text(json.dumps(data))
            current = contracts.load(self.db, "left.py")
            clause = contracts.view(current)["units"]["left"]["clauses"][-1]
            self.assertNotIn("source_cases", clause.get("assurance", {}))
            self.assertNotIn("Independent source", clause.get("note", ""))
            if change != "removed":
                self.assertEqual(contracts.state(current["units"]["left"]), "stale")

    def test_unsupported_bounds_keep_model_only(self):
        path = contracts.file_for(self.db, "left.py")
        data = json.loads(path.read_bytes())
        data["units"]["left"]["clauses"][0]["text"] = "n >= 0 and n < 7"
        path.write_text(json.dumps(data))
        u = self.unit()
        self.assertEqual(contracts.state(u), "checked")
        self.assertNotIn("certificate", u["clauses"][-1]["evidence"])

    def test_guarded_call_counts_and_independent_requirements(self):
        self.unit()
        stored = contracts.load(self.db, "left.py")
        cl = contracts.view(stored)["units"]["left"]["clauses"][-1]
        self.assertEqual(cl["assurance"]["source_calls"], 13)
        calls = cl["certificate"]["calls"]
        self.assertEqual(calls["tick.py:tick"], dict(count=7, requires=self.req))
        self.assertEqual(calls["double.py:double"], dict(count=6, requires=self.req))
        altered = copy.deepcopy(cl["certificate"])
        altered["calls"]["double.py:double"]["requires"] = []
        with self.assertRaises(finite.Unsupported):
            finite.verify(self.root, "left.py", "left", self.req, self.claim, altered)
        # A change that only affects a helper requirement must invalidate replay.
        helper = contracts.load(self.db, "double.py")
        contracts.add(helper["units"]["double"], "requires", "n != 3", "fixture")
        contracts.store(self.db, helper)
        loaded = contracts.load(self.db, "left.py")["units"]["left"]
        self.assertEqual(contracts.state(loaded), "stale")
        self.assertNotIn("certificate", loaded["clauses"][-1]["evidence"])

    def test_omitted_helper_precondition_blocks_correct_output(self):
        contracts.specify(self.db, "double.py", "double", requires=["n != 3"])
        original = composition.preconditions
        def lose_requirement(unit, env):
            return original(unit, env)[:1]
        with patch.object(composition, "preconditions", lose_requirement):
            u = self.unit()
            self.assertEqual(contracts.state(u), "review")
            self.assertIn("double.py:double", u["translation_issue"])
            self.assertIn("n != 3", u["translation_issue"])
            self.assertIn("n=3", u["translation_issue"])
            self.assertNotIn("evidence", u["clauses"][-1])
            self.assertTrue(all(b["status"] == "review" for b in u["boundaries"]))
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_output_only_legacy_replay_has_no_call_evidence(self):
        self.unit()
        path = contracts.file_for(self.db, "left.py")
        data = json.loads(path.read_bytes())
        ev = data["units"]["left"]["clauses"][-1]["evidence"]
        sources = finite.read_sources(self.root, ev["certificate"]["files"])
        ev["certificate"] = json.loads(finite.reconstruct(sources, "left.py", "left", tuple(self.req), self.claim))
        path.write_text(json.dumps(data))
        loaded = contracts.view(contracts.load(self.db, "left.py"))["units"]["left"]["clauses"][-1]
        self.assertEqual(loaded["assurance"]["source_cases"], 7)
        self.assertNotIn("source_calls", loaded["assurance"])

    def test_missing_helper_contract_rejects_replay(self):
        cert = self.unit()["clauses"][-1]["evidence"]["certificate"]
        contracts.file_for(self.db, "double.py").unlink()
        with self.assertRaises(finite.Unsupported):
            finite.verify(self.root, "left.py", "left", self.req, self.claim, cert)
