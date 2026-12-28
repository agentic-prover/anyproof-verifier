"""Persisted proof data is input to a fresh check, never authority."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, kernel
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class SavedProofTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        home = patch.dict(os.environ, ANYPROOF_HOME=str(self.root / "cache"))
        home.start()
        self.addCleanup(home.stop)
        self.db = Project(self.root, adapters())
        self.rules = ["0 <= n < 100"]
        self.claim = "result == n + 1"
        contracts.replay_lean.cache_clear()

    def prepare(self, name, raw):
        self.name = name
        self.source = self.root / name
        self.source.write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "tick", requires=self.rules, ensures=[self.claim])
        self.path = contracts.file_for(self.db, name)
        self.args = (self.db, name, "tick", self.claim, self.rules)

    def unit(self):
        return contracts.load(self.db, self.name)["units"]["tick"]

    def test_saved_interrupted_replay(self):
        self.prepare("tick.cpp", b"int tick(int n) {return n+1;}")
        self.assertTrue(contracts.save_proof(*self.args).get("saved"))
        before = self.path.read_bytes()
        for interruption in (patch.object(kernel, "LEAN", self.root / "missing"),
                             patch.object(kernel.subprocess, "run",
                                          side_effect=kernel.subprocess.TimeoutExpired("lean", 20))):
            contracts.replay_lean.cache_clear()
            with interruption:
                view, _ = contracts.refresh(self.db, self.name)
                unit = view["units"]["tick"]
                self.assertEqual(contracts.state(unit), "stale")
                evidence = unit["clauses"][-1]["evidence"]
                self.assertNotIn("certificate", evidence)
                self.assertNotIn("kernel", contracts.assurance(evidence, view["sha256"], "tick", self.claim))
                with self.assertRaisesRegex(ValueError, "interrupted"):
                    contracts.store(self.db, view)
                self.assertEqual(self.path.read_bytes(), before)
            self.assertEqual(contracts.state(self.unit()), "checked")
        self.source.write_bytes(b"int tick(int n) {return n-1;}")
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_saved_roundtrip(self):
        self.prepare("tick.cpp", b"int tick(int n) {return n+1;}")
        before = self.path.read_bytes()
        self.assertEqual(contracts.source_proof(*self.args)["status"], "kernel_checked")
        self.assertEqual(before, self.path.read_bytes())
        self.assertEqual(automatic.work(self.db)["attention"], 1)
        report = contracts.save_proof(*self.args)
        self.assertTrue(report.get("saved"), report.get("reason"))
        self.assertNotIn("theorem nativeContract", self.path.read_text())
        contracts.replay_lean.cache_clear()
        with patch.object(kernel, "check_lean_module", wraps=kernel.check_lean_module) as lean:
            self.assertEqual(contracts.state(self.unit()), "checked")
            self.assertEqual(automatic.work(self.db)["attention"], 0)
            lean.assert_called_once()
        with patch.object(kernel, "LEAN", self.root / "unavailable-lean"):
            self.assertEqual(contracts.state(self.unit()), "stale")
        evidence = self.unit()["clauses"][-1]["evidence"]
        sha = report["sha256"]
        self.assertEqual(contracts.assurance(evidence, sha, "tick", self.claim)["kernel"], "Lean 4")
        self.assertNotIn("kernel", contracts.assurance(evidence, sha, "other", self.claim))
        self.assertEqual(report["end_to_end"], "not established")
        self.source.write_bytes(b"int tick(int n) {return n-1;}")
        self.assertEqual(contracts.state(self.unit()), "stale")
        self.assertEqual(automatic.work(self.db)["attention"], 1)

    def test_saved_tampering(self):
        self.prepare("tick.c", b"int tick(int n){return n+1;}")
        self.assertTrue(contracts.save_proof(*self.args).get("saved"))
        original = self.path.read_bytes()
        for part in ("requires", "claim", "checksum", "coeff", "omit", "theorem"):
            data = json.loads(original)
            clauses = data["units"]["tick"]["clauses"]
            record = clauses[-1]["evidence"]
            cert = record["certificate"]
            if part == "requires":
                clauses[0]["text"] = "n >= 0"
            elif part == "claim":
                clauses[-1]["text"] = "result == n - 1"
            elif part == "checksum":
                cert["theorem_sha256"] = "0" * 64
            elif part == "coeff":
                cert["coefficients"][0] += 1
            elif part == "omit":
                del record["certificate"]
            else:
                cert["theorem"] = "invalid project-supplied text"
            self.path.write_text(json.dumps(data))
            with self.subTest(part=part), patch.object(kernel, "check_lean_module",
                                                      side_effect=AssertionError("untrusted theorem")):
                self.assertEqual(contracts.state(self.unit()), "stale")
        self.path.write_bytes(original)
        contracts.replay_lean.cache_clear()
        with patch.object(kernel, "check_lean_module", side_effect=ValueError("Lean offline")):
            self.assertEqual(contracts.state(self.unit()), "stale")
        self.assertEqual(self.path.read_bytes(), original)

    def test_saved_refusal(self):
        self.prepare("tick.c", b"int tick(int n){return n-1;}")
        before = self.path.read_bytes()
        self.assertEqual(contracts.save_proof(*self.args)["status"], "proof_withheld")
        self.assertEqual(before, self.path.read_bytes())
        with patch.object(contracts, "source_proof", return_value={"status": "conditional_kernel_checked"}):
            self.assertNotIn("saved", contracts.save_proof(*self.args))
        self.assertEqual(before, self.path.read_bytes())
        saved = contracts.load(self.db, self.name)
        unit = saved["units"]["tick"]
        contracts.attach(unit, unit["clauses"][-1], "refuted", "native")
        contracts.store(self.db, saved)
        before = self.path.read_bytes()
        self.assertEqual(contracts.save_proof(*self.args)["status"], "proof_withheld")
        self.assertEqual(before, self.path.read_bytes())
        self.assertIn("failed or refuted", contracts.save_proof(*self.args)["reason"])
        contracts.attach(unit, unit["clauses"][-1], "tests_passed", "native")
        contracts.store(self.db, saved)
        before = self.path.read_bytes()
        self.assertIn("read-only", contracts.save_proof(*self.args)["reason"])
        self.assertEqual(before, self.path.read_bytes())

    def test_saved_bounds(self):
        self.claim = "1 <= result <= 100"
        for name, symbol, raw in (
                ("tick.py", "tick", b"def tick(n: int): return n + 1"),
                ("tick.rs", "tick", b"pub fn tick(n: i32) -> i32 { n + 1 }"),
                ("Clock.java", "Clock.tick", b"public class Clock { public static int tick(int n){return n+1;} }")):
            with self.subTest(name=name):
                (self.root / name).write_bytes(raw)
                contracts.refresh(self.db, name)
                contracts.specify(self.db, name, symbol, requires=self.rules, ensures=[self.claim])
                r = contracts.save_proof(self.db, name, symbol, self.claim, self.rules)
                self.assertTrue(r.get("saved"), r.get("reason"))
                contracts.replay_lean.cache_clear()
                saved = contracts.load(self.db, name)
                self.assertEqual(contracts.state(saved["units"][symbol]), "checked")
                self.assertFalse(self.db.record(name).exists())

    def test_save_concurrent_edit(self):
        self.prepare("tick.c", b"int tick(int n){return n+1;}")
        original = contracts.source_proof
        def race(*args, **kw):
            report = original(*args, **kw)
            self.assertEqual(report["status"], "kernel_checked")
            data = json.loads(self.path.read_bytes())
            data["units"]["tick"]["clauses"][0]["text"] = "1 <= n < 100"
            self.path.write_text(json.dumps(data))
            return report
        with patch.object(contracts, "source_proof", race):
            r = contracts.save_proof(*self.args)
        self.assertEqual(r["status"], "proof_withheld")
        self.assertEqual(self.unit()["clauses"][0]["text"], "1 <= n < 100")
        self.assertNotIn("evidence", self.unit()["clauses"][-1])

    def test_replay_concurrent_edit(self):
        self.prepare("tick.c", b"int tick(int n){return n+1;}")
        self.assertTrue(contracts.save_proof(*self.args).get("saved"))
        original = self.path.read_bytes()
        src = self.source.read_bytes()
        check = kernel.check_lean_module
        for change in ("source", "ledger"):
            self.source.write_bytes(src)
            self.path.write_bytes(original)
            contracts.replay_lean.cache_clear()
            def edit(code, expected):
                result = check(code, expected)
                if change == "source":
                    self.source.write_bytes(src.replace(b"+1", b"-1"))
                else:
                    self.path.write_bytes(original.replace(b"n < 100", b"n < 200"))
                return result
            with self.subTest(change=change), patch.object(kernel, "check_lean_module", edit):
                unit = self.unit()
                self.assertEqual(contracts.state(unit), "stale")
                record = unit["clauses"][-1]["evidence"]
                self.assertNotIn("certificate", record)
                if change == "source":
                    self.assertIn("changed", record["note"])
                else:
                    self.assertEqual(unit["clauses"][0]["text"], "0 <= n < 200")
            if change == "source":
                self.assertEqual(self.path.read_bytes(), original)
            else:
                self.assertIn(b"n < 200", self.path.read_bytes())
