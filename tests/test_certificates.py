import ast
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import z3

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import affine_certificate, automatic, contracts, daily, examples, planner
from ap.core import Project, summary
from ap.frontends import adapters


class CertificateTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Path(directory.name).resolve()
        self.db = Project(self.repo, adapters())
        self.file = self.repo/"duration.py"
        self.file.write_text("def seconds(m: int, s: int) -> int:\n    return 60*m + s\n")
        (self.repo/"test_duration.py").write_text("from duration import seconds\n"
            "def test_seconds():\n    assert seconds(0, 0) == 0\n    assert seconds(1, 0) == 60\n"
            "    assert seconds(0, 1) == 1\n    assert seconds(-1, 1) == -59\n")

    def result(self):
        return contracts.view(contracts.refresh(self.db, self.file)[0])["units"]["seconds"]

    def test_certificate_replay(self):
        cl = self.result()["clauses"][0]
        cert = cl["certificate"]
        self.assertEqual(cert["coefficients"], [60, 1, 0])
        self.assertEqual(cl["assurance"], dict(model="proved", translation="validated",
                         certificate="checked", end_to_end="not established"))
        plan = planner.plan(self.db, "duration.py", "seconds")
        self.assertEqual(plan["assurance"], cl["assurance"])
        check = ROOT/"ap/affine_certificate.py"
        def replay(expected, artifact):
            return subprocess.run([sys.executable, "-I", "-S", str(check), str(self.file),
                                   "seconds", expected, str(artifact)], cwd=self.repo,
                                   capture_output=True, text=True)
        record = contracts.file_for(self.db, self.file.name)
        self.assertEqual(replay(cl["text"], record).returncode, 0)
        self.assertNotEqual(replay("result == m * 59 + s", record).returncode, 0)
        self.assertNotEqual(replay("result == 60 * m + s", record).returncode, 0)
        standalone = self.repo/"certificate.json"
        for key, value in [("coefficients", [60, True, 0]), ("symbol", "other"),
                           ("scope", "all Python"), ("parameters", ["s", "m"]),
                           ("sha256", "0"*64), ("format", "other")]:
            standalone.write_text(json.dumps(dict(cert, **{key: value})))
            self.assertNotEqual(replay(cl["text"], standalone).returncode, 0, key)
        self.file.write_text(self.file.read_text() + "# edit\n")
        self.assertNotEqual(replay(cl["text"], record).returncode, 0)

    def test_witness_replay(self):
        self.file.write_text("def seconds(m: int, /, *, s: int = 0): return 60*m+s if m > 0 else 0\n")
        self.result()
        rules = ["1 <= m <= 1", "s == 5 and not (m < 0)"]
        contracts.specify(self.db, self.file, "seconds", requires=rules)
        claim = "result == 61 * arg0 + arg1"
        plan = planner.plan(self.db, self.file, "seconds", claim)
        self.assertEqual(plan["status"], "refuted")
        witness = plan["witness"]
        self.assertEqual(witness["inputs"], [1, 5])
        self.assertEqual((witness["expected"], witness["actual"]), (66, 65))
        self.assertIn("seconds(1, s=5)", plan["steps"][0]["reason"])
        artifact = self.repo/"witness.json"
        def replay(data, assumptions=rules):
            artifact.write_text(json.dumps(data))
            return subprocess.run([sys.executable, "-I", "-S", str(ROOT/"ap/affine_certificate.py"),
                "--witness", str(self.file), "seconds", claim, json.dumps(assumptions), str(artifact)],
                capture_output=True).returncode
        self.assertEqual(replay(plan), 0)
        self.assertEqual(replay(witness, []), 2)
        for key, value in [("inputs", [True, 5]), ("actual", 64), ("expected", 65),
                           ("claim", "result == m*60+s"), ("requires", []), ("sha256", "0"*64)]:
            self.assertEqual(replay(dict(witness, **{key: value})), 2, key)
        self.assertEqual(replay(dict(witness, inputs=[2, 5], expected=127, actual=125)), 2)
        self.file.write_text(self.file.read_text() + "# changed\n")
        self.assertEqual(replay(witness), 2)

    def test_corrupt_witness(self):
        self.result()
        contracts.specify(self.db, self.file, "seconds", requires=["m == 7"])
        with patch.object(examples, "input_conditions", return_value=[]):
            with self.assertRaisesRegex(ValueError, "witness"):
                planner.plan(self.db, self.file, "seconds", "result == 60*m+s+(m-7)")
        original = examples.expression
        def wrong_rhs(node, env):
            if isinstance(node, ast.BinOp) and node.lineno == 1:
                return env["arg0"] * 60 + env["arg1"] + 1
            return original(node, env)
        with patch.object(examples, "expression", wrong_rhs):
            with self.assertRaisesRegex(ValueError, "witness"):
                planner.plan(self.db, self.file, "seconds", "result == 60*arg0+arg1")

    def test_specified_witness(self):
        (self.repo/"test_duration.py").unlink()
        self.result()
        result = contracts.specify(self.db, self.file, "seconds", requires=["m == 2", "s == 5"],
                                   ensures=["result == 61*m+s"])
        self.assertEqual(result["contract"]["state"], "refuted")
        row = next(c for c in result["contract"]["clauses"] if c["kind"] == "ensures")
        self.assertEqual(row["witness"]["inputs"], [2, 5])
        self.assertEqual(row["witness"]["actual"], 125)
        self.assertEqual(row["witness"]["expected"], 127)
        record = contracts.file_for(self.db, self.file.name)
        data = json.loads(record.read_bytes())
        entry = next(c for c in data["units"]["seconds"]["clauses"] if c["kind"] == "ensures")
        entry["evidence"]["note"] = "seconds(0, 0) expected 10, got 5."
        record.write_text(json.dumps(data))
        unit = contracts.load(self.db, self.file.name)["units"]["seconds"]
        note = next(c for c in unit["clauses"] if c["kind"] == "ensures")["evidence"]["note"]
        self.assertIn("seconds(2, 5) expected 127, got 125", note)

    def test_counterexample_kernel(self):
        from ap import kernel
        self.test_specified_witness()
        args = (self.db, self.file, "seconds", "result == 61*m+s", ["m == 2", "s == 5"])
        with patch.object(kernel, "LEAN", self.repo/"missing"):
            report = contracts.certify_file(self.db, self.file)
            row, = report["results"]
            self.assertEqual(report["checked"], 0)
            self.assertEqual(row["counterexample_check"], "source_replayed")
            self.assertIn("unavailable", row["counterexample_limit"])
            self.assertNotIn("counterexample_proof", row)
            self.assertIn("seconds(2, 5) expected 127, got 125", row["reason"])
        if not kernel.LEAN.is_file():
            return
        result = contracts.source_proof(*args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["counterexample_check"], "kernel_checked", result.get("counterexample_limit"))
        self.assertEqual(result["end_to_end"], "not established")
        self.assertNotIn("proof", result)
        code = result["counterexample_proof"]["theorem"]
        self.assertIn("theorem concreteViolation", code)
        self.assertEqual(code.split("theorem concreteViolation")[1].count("executeWords "), 5)
        # Even if the source witness checker accepts a wrong value, Lean must reject it.
        raw = self.file.read_bytes()
        with patch.object(affine_certificate, "verify_witness", return_value=""), self.assertRaisesRegex(
                ValueError, "Lean rejected"):
            kernel.check_counterexample(raw, *args[2:], dict(result["counterexample"], actual=126))

    def test_counterexample_stale(self):
        from ap import kernel
        self.test_specified_witness()
        args = (self.db, self.file, "seconds", "result == 61*m+s", ["m == 2", "s == 5"])
        def drift(*unused):
            self.file.write_text("def seconds(m: int, s: int): return 61*m+s\n")
            return {}
        with patch.object(kernel, "check_counterexample", drift):
            r = contracts.source_proof(*args)
        self.assertIn("changed during", r["reason"])
        self.assertNotIn("counterexample", r)
        self.assertNotIn("counterexample_proof", r)

    def test_example_certification(self):
        from ap import kernel
        self.file.write_text('def seconds(m: int, s: int):\n    """\n'
                             '    >>> seconds(2, 5)\n    125\n    """\n    return 61*m+s\n')
        (self.repo/"test_duration.py").unlink()
        self.result()
        path = contracts.file_for(self.db, self.file.name)
        before = path.read_bytes()
        report = contracts.certify_file(self.db, self.file)
        row, = report["results"]
        self.assertEqual(report["checked"], 0)
        self.assertEqual(row["example_origin"], "docstring:1")
        self.assertEqual(row["counterexample"]["inputs"], [2, 5])
        self.assertEqual(row["counterexample"]["expected"], 125)
        self.assertEqual(row["counterexample"]["actual"], 127)
        self.assertEqual(row["counterexample_check"], "kernel_checked" if kernel.LEAN.is_file() else "source_replayed")
        self.assertNotIn("theorem", row.get("counterexample_proof", {}))
        self.assertEqual(path.read_bytes(), before)

    def test_changed_examples(self):
        from ap import kernel
        rule = self.result()["clauses"][0]["text"]
        test = self.repo/"test_duration.py"
        def drift(*unused):
            test.write_text(test.read_text().replace("== 60", "== 61"))
            return {}
        args = (self.db, self.file, "seconds", rule, [])
        with patch.object(kernel, "check", drift):
            result = contracts.source_proof(*args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("Example inputs changed", result["reason"])
        with patch.object(kernel, "check") as check:
            for r in (contracts.source_proof(*args), contracts.certify_file(self.db, self.file)):
                self.assertEqual(r["status"], "proof_withheld")
                self.assertIn("Example inputs changed", r["reason"])
            check.assert_not_called()

    def test_stored_example_violation(self):
        from ap import kernel
        rule = self.result()["clauses"][0]["text"]
        self.file.write_text("def seconds(m: int, s: int): return 61*m+s\n")
        self.result()
        record = contracts.file_for(self.db, self.file.name)
        before = record.read_bytes()
        args = (self.db, self.file, "seconds", rule, [])
        result = contracts.source_proof(*args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertTrue(result["review_intent"])
        self.assertEqual(result["example_origin"], "test_duration.py:4")
        witness = result["counterexample"]
        self.assertEqual(witness["claim"], rule)
        self.assertEqual((witness["inputs"], witness["expected"], witness["actual"]), ([1, 0], 60, 61))
        affine_certificate.verify_witness(self.file.read_bytes(), "seconds", rule, [], witness)
        if kernel.LEAN.is_file():
            self.assertEqual(result["counterexample_check"], "kernel_checked")
            self.assertIn("theorem concreteViolation", result["counterexample_proof"]["theorem"])
        with patch.object(kernel, "LEAN", self.repo/"absent"):
            row, = contracts.certify_file(self.db, self.file)["results"]
            self.assertEqual(row["counterexample_check"], "source_replayed")
            self.assertNotIn("counterexample_proof", row)
        self.assertEqual(record.read_bytes(), before)

    def test_bad_example_not_contract_violation(self):
        from ap import kernel
        rule = self.result()["clauses"][0]["text"]
        test = self.repo/"test_duration.py"
        test.write_text(test.read_text().replace("== 60", "== 61"))
        self.result()
        with patch.object(kernel, "check_counterexample") as check:
            result = contracts.source_proof(self.db, self.file, "seconds", rule, [])
            self.assertEqual(result["status"], "proof_withheld")
            self.assertIn("Recorded example conflict", result["reason"])
            self.assertNotIn("counterexample", result)
            check.assert_not_called()

    def test_stored_conflict_scope(self):
        from ap import kernel
        rule = "result == 60*m+s"
        (self.repo/"test_duration.py").write_text("from duration import seconds\ndef test_seconds():\n"
            "    assert seconds(-1, 0) == -60\n    assert seconds(1, 0) == 999\n"
            "    assert seconds(2, 1) == 121\n")
        self.file.write_text("def seconds(m: int, s: int): return 61*m+s\n")
        self.result()
        contracts.specify(self.db, self.file, "seconds", requires=["m >= 0"], ensures=[rule])
        with patch.object(kernel, "LEAN", self.repo/"absent"):
            result = contracts.source_proof(self.db, self.file, "seconds", rule, ["m >= 0"])
            self.assertEqual(result["counterexample"]["inputs"], [2, 1])
            self.assertEqual(result["example_origin"], "test_duration.py:5")
            for claim, rules in [(rule, []), ("result == 0", ["m >= 0"])]:
                rejected = contracts.source_proof(self.db, self.file, "seconds", claim, rules)
                self.assertNotIn("counterexample", rejected)
                self.assertEqual(rejected["status"], "proof_withheld")

    def test_conflict_input_drift(self):
        from ap import kernel
        rule = self.result()["clauses"][0]["text"]
        self.file.write_text("def seconds(m: int, s: int): return 61*m+s\n")
        self.result()
        def drift(*args):
            (self.repo/"test_duration.py").write_text("")
            return {}
        with patch.object(kernel, "check_counterexample", drift):
            result = contracts.source_proof(self.db, self.file, "seconds", rule, [])
        self.assertIn("Example inputs changed", result["reason"])
        self.assertNotIn("counterexample", result)
        self.assertNotIn("counterexample_proof", result)

    def test_conflict_scope(self):
        from ap import kernel
        tests = self.repo/"test_duration.py"
        tests.write_text("from duration import seconds\ndef test_seconds():\n"
                         "    assert seconds(-1, 0) == 10\n    assert seconds(1, 5) == 66\n")
        self.result()
        contracts.specify(self.db, self.file, "seconds", requires=["m >= 0"])
        with patch.object(kernel, "LEAN", self.repo/"absent"):
            row, = contracts.certify_file(self.db, self.file)["results"]
        self.assertEqual(row["counterexample"]["inputs"], [1, 5])
        self.assertEqual(row["counterexample_check"], "source_replayed")
        self.assertIn("test_duration.py:4", row["example_origin"])

    def test_saved_witness(self):
        rule = self.result()["clauses"][0]["text"]
        daily.confirm(self.db, self.file.name, "seconds", rule)
        self.file.write_text("def seconds(m: int, s: int): return m*61+s\n")
        self.result()
        record = contracts.file_for(self.db, self.file.name)
        data = json.loads(record.read_bytes())
        evidence = data["units"]["seconds"]["clauses"][0]["evidence"]
        self.assertEqual(evidence["status"], "refuted")
        evidence["witness"]["actual"] += 1
        record.write_text(json.dumps(data))
        loaded = contracts.load(self.db, self.file.name)["units"]["seconds"]["clauses"][0]["evidence"]
        self.assertNotIn("witness", loaded)
        self.assertEqual(loaded["fingerprint"], "certificate-replay-failed")
        result = contracts.source_proof(self.db, self.file, "seconds", rule, [])
        self.assertEqual(result["status"], "proof_withheld")
        self.assertNotIn("counterexample", result)

    def scoped_fixture(self):
        (self.repo/"test_duration.py").unlink()
        self.file.write_text("def seconds(m: int, s: int): return m-s if m >= s else 0\n")
        rules = ["0 <= s <= m", "m > 0"]
        claim = "result == m - s"
        contracts.refresh(self.db, self.file)
        contracts.specify(self.db, self.file, "seconds", requires=rules, ensures=[claim])
        return rules, claim

    def test_scoped_certificate(self):
        rules, claim = self.scoped_fixture()
        plan = planner.plan(self.db, self.file, "seconds", claim)
        self.assertEqual(plan["status"], "proved")
        self.assertEqual(plan["assumptions"], rules)
        self.assertEqual(plan["assurance"]["end_to_end"], "not established")
        self.assertFalse(plan["requires_execution"])
        cert = plan["inferred_results"][0]["certificate"]
        raw = self.file.read_bytes()
        affine_certificate.verify(raw, "seconds", claim, cert, rules)
        for changed in (None, [], rules[::-1], ["0 <= s", "m > 0"]):
            with self.assertRaises(ValueError):
                affine_certificate.verify(raw, "seconds", claim, cert, changed)
        for key, value in (("guards", []), ("encoding", cert["claim_encoding"]),
                           ("requires", []), ("feasible_input", [0,1]), ("feasible_input", [True,0])):
            with self.assertRaises(ValueError):
                affine_certificate.verify(raw, "seconds", claim, dict(cert, **{key:value}), rules)
        record = contracts.file_for(self.db, self.file.name)
        saved = contracts.view(contracts.load(self.db, self.file.name))
        self.assertEqual(saved["units"]["seconds"]["clauses"][-1]["assurance"], plan["assurance"])
        checker = [sys.executable, "-I", "-S", str(ROOT/"ap/affine_certificate.py")]
        output = self.repo/"plan.json"
        output.write_text(json.dumps(plan))
        for file in (record, output):
            args = [str(self.file), "seconds", claim]
            for extra, expected in (([], 2), (["[]"], 2), ([json.dumps(rules)], 0)):
                cmd = checker + (["--requires"] if extra else []) + args + extra + [str(file)]
                self.assertEqual(subprocess.run(cmd, capture_output=True).returncode, expected)
        data = json.loads(record.read_text())
        data["units"]["seconds"]["clauses"][-1]["evidence"]["certificate"]["guards"] = []
        record.write_text(json.dumps(data))
        self.assertEqual(contracts.view(contracts.load(self.db, self.file.name))["units"]["seconds"]["state"], "stale")

    def test_saved_scoped_plan_and_failure(self):
        rules, claim = self.scoped_fixture()
        plan = planner.plan(self.db, self.file, "seconds")
        self.assertEqual((plan["claim_source"], plan["claim"], plan["assumptions"]), ("contract", claim, rules))
        self.assertEqual(plan["assurance"]["certificate"], "checked")
        self.file.write_text("def seconds(m: int, s: int): return m-s if m > s + 1 else 0\n")
        self.result()
        bad = planner.plan(self.db, self.file, "seconds")
        self.assertEqual((bad["status"], bad["claim_source"]), ("refuted", "contract"))
        self.assertEqual((bad["witness"]["actual"], bad["witness"]["expected"]), (0, 1))
        note = summary(self.db.check(self.file))
        self.assertIn("standalone integer analysis completed", note)
        self.assertNotIn(": checked", note)

    def test_scoped_guard_translation_error(self):
        rules, claim = self.scoped_fixture()
        with patch.object(examples, "input_conditions", lambda unit, env: [env["m"] > env["s"], env["s"] >= 0]):
            with self.assertRaisesRegex(ValueError, "translation mismatch"):
                planner.plan(self.db, self.file, "seconds", claim)

    def test_scoped_empty_or_unsupported(self):
        rules, claim = self.scoped_fixture()
        contracts.specify(self.db, self.file, "seconds", requires=["m < 0"])
        plan = planner.plan(self.db, self.file, "seconds", claim)
        self.assertEqual(plan["status"], "review_required")
        self.assertFalse(plan["assurance"])
        self.assertIn("contradictory", plan["steps"][0]["reason"])
        raw = self.file.read_bytes()
        for conditions in (["m >= 0 or s >= 0"], ["m <= s"], ["m >= 0"]):
            with self.assertRaises(ValueError):
                affine_certificate.scoped_record(raw, "seconds", claim, conditions, [1,1])

    def test_scoped_nested_branches(self):
        raw = b"def f(x: int, y: int, z: int): return x-y if x != y else (z if z < 0 else 0)\n"
        claim = "result == x - y"
        rules = ["x >= y and z >= 0"]
        cert = affine_certificate.scoped_record(raw, "f", claim, rules, [2,1,0])
        affine_certificate.verify(raw, "f", claim, cert, rules)
        with self.assertRaises(ValueError):
            affine_certificate.scoped_record(raw, "f", claim, ["x >= y"], [2,1,0])

    def test_damaged_translation(self):
        self.result()
        original = examples.expression
        def damaged(node, env):
            value = original(node, env)
            # A basis-only check at zero and one would accept this error.
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
                return value + z3.If(env["m"] == 999, 1, 0)
            return value
        with patch.object(examples, "expression", damaged):
            unit = self.result()
            self.assertIn("Translation mismatch", unit["translation_issue"])
            self.assertEqual(unit["state"], "review")
            self.assertNotIn("certificate", unit["clauses"][0])
            self.assertNotIn("assurance", unit["clauses"][0])
            self.assertEqual(daily.inspect_units(self.db, "duration.py", {})[0]["state"], "error")
            with self.assertRaisesRegex(ValueError, "Translation mismatch"):
                planner.plan(self.db, "duration.py", "seconds")
        self.assertEqual(self.result()["state"], "checked")

    def test_claim_encoding_error(self):
        self.result()
        old = examples.expression
        def wrong_claim(node, env):
            if getattr(node, "lineno", 0) == 1:
                return 60 * env["m"] + env["s"]
            return old(node, env)
        with patch.object(examples, "expression", wrong_claim):
            with self.assertRaisesRegex(ValueError, "Claim translation mismatch"):
                planner.plan(self.db, "duration.py", "seconds", "result == 61*m + s")

    def test_scope_and_stale_evidence(self):
        self.result()
        self.file.write_text("def seconds(m: int, s: int): return 60*m + s if m >= 0 else 60*m + s\n")
        cl = self.result()["clauses"][0]
        self.assertEqual(cl["assurance"]["translation"], "not established")
        self.assertNotIn("certificate", cl)
        self.file.write_text("def seconds(m: int, s: int): return 61*m + s\n")
        unit = self.result()
        self.assertEqual(unit["state"], "refuted")
        self.assertNotIn("certificate", unit["clauses"][0])
        self.assertNotIn("assurance", unit["clauses"][0])

    def test_encoding_certification(self):
        from ap import kernel
        self.file.write_bytes(b"#!/usr/bin/python\n# coding: UTF-8\n" + self.file.read_bytes())
        clause = self.result()["clauses"][0]
        self.assertEqual(clause["assurance"]["certificate"], "checked")
        report = contracts.certify_file(self.db, self.file)
        if kernel.LEAN.is_file():
            self.assertEqual(report["status"], "all_claims_checked", report)
            self.assertIn("serialized code objects", report["results"][0]["compilation_check"])
        self.assertEqual(report["end_to_end"], "not established")
        self.file.write_bytes(self.file.read_bytes().replace(b"UTF-8", b"utf-8"))
        self.assertEqual(contracts.certify_file(self.db, self.file)["status"], "proof_withheld")

    def test_malformed_and_rebound(self):
        cl = self.result()["clauses"][0]
        raw = self.file.read_bytes()
        for code in [b"# header\r\n# coding: unicode_escape\r\n"+raw, raw+b"seconds = other\n",
                     raw.replace(b"60*m", b"m*m"), raw.replace(b"60*m", b"arbitrary(m)")]:
            with self.assertRaises(affine_certificate.Unsupported):
                affine_certificate.source_form(code, "seconds")
        bad = copy.deepcopy(cl["certificate"])
        bad["claim"] = "result == 61*m + s"
        with self.assertRaisesRegex(ValueError, "differ"):
            affine_certificate.verify(raw, "seconds", bad["claim"], bad)

    def test_replay_on_load(self):
        self.result()
        path = contracts.file_for(self.db, self.file.name)
        original = path.read_bytes()
        current = contracts.load(self.db, self.file.name)
        def first(c):
            return c["units"]["seconds"]["clauses"][0]
        self.assertEqual(first(contracts.view(current))["assurance"]["certificate"], "checked")
        cached = automatic.feedback_digest(self.db, current)
        for field, value in [("coefficients", [61, 1, 0]), ("parameters", ["s", "m"]),
                             ("scope", "all inputs"), ("symbol", "other"), ("format", "unknown")]:
            data = json.loads(original)
            first(data)["evidence"]["certificate"][field] = value
            path.write_text(json.dumps(data))
            before = path.read_bytes()
            loaded = contracts.load(self.db, self.file.name)
            self.assertEqual(contracts.state(loaded["units"]["seconds"]), "stale", field)
            self.assertNotIn("assurance", first(contracts.view(loaded)))
            self.assertNotEqual(automatic.feedback_digest(self.db, loaded), cached)
            self.assertEqual(path.read_bytes(), before)
        data = json.loads(original)
        first(data)["evidence"].pop("certificate")
        path.write_text(json.dumps(data))
        loaded = contracts.load(self.db, self.file.name)
        self.assertNotEqual(automatic.feedback_digest(self.db, loaded), cached)
        self.assertEqual(first(contracts.view(loaded))["assurance"]["translation"], "not established")
        path.write_bytes(original)
        self.file.write_text(self.file.read_text().replace("60*m", "61*m"))
        self.assertEqual(contracts.state(contracts.load(self.db, self.file.name)["units"]["seconds"]), "stale")

    def test_metadata_cannot_imply_replay(self):
        self.result()
        current = contracts.load(self.db, self.file.name)
        copied = json.loads(json.dumps(current))
        def confidence(c):
            return contracts.view(c)["units"]["seconds"]["clauses"][0]["assurance"]
        self.assertEqual(confidence(copied)["translation"], "not established")
        current["units"]["seconds"]["clauses"][0]["evidence"]["certificate"]["coefficients"][0] = 61
        self.assertEqual(confidence(current)["translation"], "not established")

    def flag(self):
        (self.repo/"test_duration.py").unlink(missing_ok=True)
        self.file.write_text("def flag(count: int) -> int:\n    return 1 if count > 0 else 0\n")
        contracts.refresh(self.db, self.file)
        self.claim = "result == (1 if count > 0 else 0)"
        self.kind = "type(result) is int"
        return contracts.specify(self.db, self.file, "flag", ensures=[self.claim, self.kind])["contract"]

    def test_relative_guard_replay(self):
        raw = b"def take(x: int, y: int): return y if x > y else x\n"
        for rhs in ["x if x < y else y", "y if y <= x else x", "x if x - y < 1 else y"]:
            claim = f"result == ({rhs})"
            cert = affine_certificate.branch_record(raw, "take", claim)
            affine_certificate.verify(raw, "take", claim, cert)
        for rhs in ["0 if x == y else (x if x < y else y)", "x if x <= y+1 else y",
                    "x if y >= 0 else y", "y if x-y == 999999999 else (x if x <= y else y+1)"]:
            with self.assertRaises(ValueError):
                affine_certificate.branch_record(raw, "take", f"result == ({rhs})")

    def test_minmax_bindings(self):
        claim = "result == (x if x < y else y)"
        body = "def take(x: int, y: int): return min(x,y)\n"
        for prefix in ["min = max\n", "from builtins import max as min\n",
                       "def min(a,b): return a+b\n", "globals()['min'] = max\n"]:
            raw = (prefix + body).encode()
            with self.assertRaises(ValueError):
                affine_certificate.branch_record(raw, "take", claim)
            self.file.write_bytes(raw)
            self.assertIsNone(planner.inferred_plan(self.db, self.file.name, "take", claim))
        for src in ["def take(x: int, y: int, min: int): return min(x,y)",
                    "def take(x: int, y: int): return min(x,y,key=abs)"]:
            with self.assertRaises(ValueError):
                affine_certificate.branch_record(src.encode(), "take", claim)

    def test_threshold_guard_replay(self):
        (self.repo/"test_duration.py").unlink()
        for expr, rhs in [("x-1 if x>0 else 0", "0 if x <= 1 else x-1"),
                          ("x if x+x < -3 else 7", "7 if x >= -1 else x"),
                          ("0 if x == -2 else 1", "1 if -x != 2 else x+2"),
                          ("x if x < x else 7", "7 if x > 9 else 7")]:
            self.file.write_text(f"def rate(x: int): return {expr}\n")
            claim = f"result == ({rhs})"
            plan = planner.plan(self.db, self.file, "rate", claim)
            self.assertEqual(plan["assurance"]["certificate"], "checked", expr)
            receipt = plan["inferred_results"][0]["certificate"]
            affine_certificate.verify(self.file.read_bytes(), "rate", claim, receipt)
        for bad in ["1 if x == -2 else 7", "7 if x < 99999999999999999 else 8",
                    "8 if x < -99999999999999999 else 7"]:
            with self.assertRaises(ValueError):
                affine_certificate.branch_record(self.file.read_bytes(), "rate", f"result == ({bad})")

    def test_conditional_certificates(self):
        unit = self.flag()
        self.assertEqual(unit["state"], "checked")
        artifact = contracts.file_for(self.db, self.file.name)
        for row in unit["clauses"]:
            self.assertEqual(row["assurance"]["translation"], "validated")
            self.assertEqual(row["assurance"]["end_to_end"], "not established")
            receipt = row["certificate"]
            self.assertEqual(receipt["return_type"], "int")
            plan = planner.plan(self.db, self.file, "flag", row["text"])
            self.assertEqual(plan["assurance"]["certificate"], "checked")
            self.assertFalse(plan["requires_execution"])
            check = ROOT/"ap/affine_certificate.py"
            result = subprocess.run([sys.executable, "-I", "-S", str(check), str(self.file), "flag",
                                     row["text"], str(artifact)], capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            for key in ("encoding", "return_type", "claim_encoding"):
                with self.assertRaises(ValueError):
                    affine_certificate.verify(self.file.read_bytes(), "flag", row["text"], dict(receipt, **{key: False}))
        self.file.write_text("def flag(count: int) -> int: return count > 0\n")
        updated = contracts.refresh(self.db, self.file)[0]
        self.assertNotEqual(contracts.state(updated["units"]["flag"]), "checked")
        self.assertNotIn("certificate", contracts.view(updated)["units"]["flag"]["clauses"][1])

    def test_shared_conditional_translation_error(self):
        self.flag()
        def wrong(node, env):
            return env["count"] >= 0
        with patch.object(examples.composition, "predicate", wrong):
            unit = contracts.refresh(self.db, self.file)[0]["units"]["flag"]
            self.assertIn("Translation mismatch", unit["translation_issue"])
            self.assertNotEqual(contracts.state(unit), "checked")
            with self.assertRaisesRegex(ValueError, "Translation mismatch"):
                planner.plan(self.db, self.file, "flag", self.claim)

    def test_conditional_claim_only_translation_error(self):
        self.flag()
        original = examples.expression
        def wrong(node, env):
            if isinstance(node, ast.IfExp) and node.lineno == 1:
                return z3.If(env["count"] > 0, 1, 0)
            return original(node, env)
        with patch.object(examples, "expression", wrong):
            with self.assertRaisesRegex(ValueError, "Claim translation mismatch"):
                planner.plan(self.db, self.file, "flag", "result == (1 if count >= 0 else 0)")

        self.file.write_text("def flag(count: int): return count\n")
        def dropped_guard(node, env):
            return env["count"] if isinstance(node, ast.IfExp) else original(node, env)
        with patch.object(examples, "expression", dropped_guard):
            with self.assertRaisesRegex(ValueError, "Claim translation mismatch"):
                planner.plan(self.db, self.file, "flag", "result == (count if count > 0 else 0)")

    def test_nested_guards_and_exact_types(self):
        (self.repo/"test_duration.py").unlink()
        for op in ("<", ">", "<=", ">=", "==", "!="):
            expr = f"n + 2 if n {op} k else (0 if k == 0 else -n)"
            self.file.write_text(f"def adjust(n: int, /, *, k: int = 0): return {expr}\n")
            plan = planner.plan(self.db, self.file, "adjust", f"result == ({expr})")
            self.assertEqual(plan["assurance"]["certificate"], "checked", op)
        for expr in ("True if n > 0 else 0", "1.0 if n > 0 else 0", "n > 0", "f(n)"):
            self.file.write_text(f"def adjust(n: int) -> int: return {expr}\n")
            plan = planner.inferred_plan(self.db, self.file.name, "adjust", "type(result) is int")
            self.assertFalse(plan and plan["status"] == "proved", expr)
