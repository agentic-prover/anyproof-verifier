import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, batches, contracts, daily, planner
from ap.core import Project
from ap.frontends import adapters


class BatchTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.db = Project(self.root, adapters())
        self.path = self.root / "helpers.py"

    def write(self, expr="(total + size - 1) // size", guard="total < 0 or size <= 0"):
        self.path.write_text("def chunk_count(total: int, size: int) -> int:\n"
                             f"    if {guard}: raise ValueError('invalid')\n    return {expr}\n")

    def rules(self):
        c, _ = contracts.refresh(self.db, self.path)
        return {cl["text"]: cl.get("evidence", {}) for cl in c["units"]["chunk_count"]["clauses"]}

    def test_file_certification(self):
        from ap import kernel
        self.path.write_text('def double(n: int):\n    """\n    >>> double(0)\n    0\n'
                             '    >>> double(1)\n    2\n    >>> double(5)\n    10\n    """\n    return n * 2\n')
        contracts.refresh(self.db, self.path)
        saved = contracts.file_for(self.db, "helpers.py")
        before = saved.read_bytes()
        report = contracts.certify_file(self.db, self.path)
        self.assertEqual(saved.read_bytes(), before)
        if kernel.LEAN.is_file():
            self.assertEqual(report["status"], "all_claims_checked", report)
            self.assertTrue(report["results"][0]["review_intent"])
            self.assertEqual(len(report["results"][0]["theorem_sha256"]), 64)
            self.assertIn("freshly decoded", report["results"][0]["direct_decoding"])
            self.assertIn("direct word execution", report["results"][0]["instruction_agreement"])
        else:
            self.assertEqual(report["status"], "proof_withheld")
        self.path.write_text("def double(n: int): return n * 3\n")
        self.assertEqual(contracts.certify_file(self.db, self.path)["checked"], 0)

    def test_file_drift(self):
        self.write()
        self.rules()
        def changed(*args, **kwargs):
            self.assertEqual(kwargs["expected_record"], contracts.record_digest(self.db, self.path.name))
            self.path.write_text("def other(): pass\n")
            return dict(status="kernel_checked")
        with patch.object(contracts, "source_proof", changed):
            result = contracts.certify_file(self.db, self.path)
        self.assertEqual(result["results"], [])
        self.assertIn("changed during", result["reason"])

    def test_file_partial(self):
        self.write()
        self.rules()
        contracts.specify(self.db, self.path, "chunk_count", raises=["ValueError when size <= 0"])
        proof = dict(status="kernel_checked", sha256=contracts.digest(self.path.read_bytes()))
        with patch.object(contracts, "source_proof", return_value=proof):
            result = contracts.certify_file(self.db, self.path)
        self.assertEqual(result["status"], "partial", result)
        self.assertTrue(any(r["kind"] == "raises" and r["status"] == "unchecked" for r in result["results"]))

    def test_file_limits(self):
        self.path.write_text("def f(x: int): return x\n")
        contracts.refresh(self.db, self.path)
        contracts.specify(self.db, self.path, "f", requires=["x > 0"], ensures=[f"rule {i}" for i in range(5)])
        with patch.object(contracts, "source_proof", return_value=dict(status="proof_withheld")) as check:
            result = contracts.certify_file(self.db, self.path)
        self.assertEqual(check.call_count, 4)
        self.assertEqual(check.call_args.args[-1], ["x > 0"])
        self.assertIn("limit", result["results"][-1]["reason"])
        self.assertEqual(result["status"], "proof_withheld")

    def test_equivalent_forms_and_plan(self):
        for expr in ("(total + size - 1) // size", "-(-total // size)", "1 + (total - 1) // size"):
            self.write(expr)
            rules = self.rules()
            self.assertEqual([rules[k]["status"] for k in (batches.RULE, batches.GUARD)], ["proved"]*2)
            self.assertEqual(planner.run(self.db, "helpers.py", "chunk_count")["status"], "proved")
            self.assertEqual(daily.inspect_units(self.db, "helpers.py", {})[0]["state"], "inferred")

    def test_refuted_floor_and_repair(self):
        self.write("total // size")
        row = automatic.inspect_change(self.db, "helpers.py", time.monotonic()+10)
        self.assertTrue(row["attention"])
        self.assertEqual({e["status"] for k,e in row["evidence"].items() if k.startswith("batch:")},
                         {"proved", "refuted"})
        bad = self.rules()[batches.RULE]
        self.assertEqual(bad["status"], "refuted")
        self.assertIn("expected", bad["note"])
        self.assertEqual(planner.run(self.db, "helpers.py", "chunk_count")["status"], "refuted")
        self.write()
        self.assertEqual(self.rules()[batches.RULE]["status"], "proved")

    def test_guard_zero(self):
        self.write(guard="total < 0 or size < 0")
        rules = self.rules()
        self.assertEqual(rules[batches.GUARD]["status"], "refuted")
        self.assertIn("size=0", rules[batches.GUARD]["note"])
        self.assertEqual(rules[batches.RULE]["status"], "proved")

    def test_partial_domain_does_not_imply_unconditional_claim(self):
        self.write(guard="size <= 0")
        contracts.refresh(self.db, self.path)
        r = contracts.specify(self.db, self.path, "chunk_count", ensures=["result >= 0"])
        self.assertEqual(r["contract"]["clauses"][-1]["evidence"], "unchecked")

    def test_valid_input_raises(self):
        self.write(guard="total <= 0 or size <= 0")
        bad = self.rules()[batches.RULE]
        self.assertIn("total=0", bad["note"])
        self.assertIn("ValueError branch", bad["note"])

    def test_unmodelled(self):
        for expr in ("total / size", "other(total)", "total // (size - 1)", "float(total)"):
            self.write(expr)
            self.assertFalse(self.rules())
        for prefix in ("ValueError = RuntimeError\n", "@wrapper\n"):
            self.write()
            self.path.write_text(prefix + self.path.read_text())
            self.assertFalse(self.rules())
        self.write()
        with patch.object(batches.z3.Solver, "check", return_value=batches.z3.unknown):
            self.assertFalse(self.rules())

    def test_agent_clauses(self):
        self.write()
        contracts.refresh(self.db, self.path)
        answer = contracts.specify(self.db, self.path, "chunk_count",
            ensures=["(result - 1) * size < total <= result * size", "result >= 0", "no allocation"],
            raises=["ValueError when total < 0", "ValueError when size <= 0"])
        rows = answer["contract"]["clauses"]
        for cl in rows:
            self.assertEqual(cl["evidence"], "unchecked" if cl["text"] == "no allocation" else "proved by z3-batch")
        self.write("total // size")
        current = self.rules()
        self.assertEqual(current[batches.RULE]["status"], "refuted")
        self.assertNotEqual(current["result >= 0"]["fingerprint"], current[batches.RULE]["fingerprint"])

    def test_format_and_side_effect(self):
        self.write()
        self.path.write_text(self.path.read_text().replace("'invalid'", "'size %r' % (size,)"))
        self.assertEqual(self.rules()[batches.GUARD]["status"], "proved")
        self.path.write_text(self.path.read_text().replace("'size %r' % (size,)", "log(size)"))
        self.assertEqual(daily.inspect_units(self.db, "helpers.py", {})[0]["state"], "stale")

    def scoped(self, expr="(total + size - 1) // size", rules=("total >= 0", "size > 0")):
        self.path.write_text(f"def chunk_count(total: int, size: int) -> int:\n    return {expr}\n")
        contracts.refresh(self.db, self.path)
        return contracts.specify(self.db, self.path, "chunk_count",
                                 requires=rules, ensures=["result >= 0"])["contract"]

    def test_scoped_batch(self):
        unit = self.scoped()
        clauses = {c["text"]: c for c in unit["clauses"]}
        self.assertNotIn(batches.GUARD, clauses)
        for claim in (batches.RULE, "result >= 0"):
            cl = clauses[claim]
            self.assertEqual(cl["assurance"]["certificate"], "checked")
            self.assertEqual(cl["assurance"]["translation"], "not established")
            self.assertEqual(cl["assurance"]["end_to_end"], "not established")
            result = planner.plan(self.db, self.path, "chunk_count", claim)
            self.assertEqual(result["status"], "proved")
            self.assertEqual(result["assumptions"], ["total >= 0", "size > 0"])
            self.assertEqual(result["assurance"], cl["assurance"])
        self.assertEqual(planner.plan(self.db, self.path, "chunk_count")["status"], "proved")
        self.path.write_text(self.path.read_text().replace("(total + size - 1)", "total"))
        with self.assertRaisesRegex(ValueError, "Refresh the batch contract"):
            planner.plan(self.db, self.path, "chunk_count")
        bad = self.rules()[batches.RULE]
        self.assertEqual(bad["status"], "refuted")
        self.assertIn("expected", bad["note"])
        self.assertNotIn("certificate", bad)

    def test_ceiling_replay(self):
        self.scoped()
        record = contracts.file_for(self.db, "helpers.py")
        original = json.loads(record.read_text())
        checker = Path(batches.affine_certificate.__file__)
        def replay(claim=batches.RULE, rules='["total >= 0","size > 0"]'):
            return subprocess.run([sys.executable, "-I", "-S", str(checker), "--requires",
                                   str(self.path), "chunk_count", claim, rules, str(record)],
                                  capture_output=True).returncode
        self.assertEqual(replay(), 0)
        self.assertEqual(replay("result >= 0"), 0)
        self.assertEqual(replay(rules='["size > 0"]'), 2)
        self.assertEqual(replay("result > 0"), 2)
        target = next(c for c in original["units"]["chunk_count"]["clauses"] if c["text"] == batches.RULE)
        target["evidence"]["certificate"]["numerator"] = [True, 1, -1]
        record.write_text(json.dumps(original))
        self.assertEqual(replay(), 2)
        loaded = contracts.load(self.db, "helpers.py")
        self.assertEqual(contracts.state(loaded["units"]["chunk_count"]), "stale")

    def test_scoped_translation_mismatch(self):
        self.scoped()
        original = batches.model
        def broken(fn):
            t, s, n, d, raises, result = original(fn)
            return t, s, n, d, raises, n / d
        with patch.object(batches, "model", broken):
            with self.assertRaisesRegex(ValueError, "disagrees"):
                planner.plan(self.db, self.path, "chunk_count")
            unit = contracts.refresh(self.db, self.path)[0]["units"]["chunk_count"]
            self.assertEqual(contracts.state(unit), "review")
        good = original(batches.ast.parse(self.path.read_text()).body[0])
        self.path.write_text(self.path.read_text().replace("(total + size - 1)", "total"))
        with patch.object(batches, "model", return_value=good):
            unit = contracts.refresh(self.db, self.path)[0]["units"]["chunk_count"]
            self.assertIn("disagrees", unit["translation_issue"])
            self.assertEqual(contracts.state(unit), "review")

    def test_scoped_invalid_requirements(self):
        self.scoped(rules=["total < 0", "total >= 0", "size > 0"])
        with self.assertRaisesRegex(ValueError, "No feasible"):
            planner.plan(self.db, self.path, "chunk_count")
        unit = contracts.load(self.db, "helpers.py")["units"]["chunk_count"]
        self.assertEqual(contracts.state(unit), "review")
        self.assertFalse(any(c.get("evidence", {}).get("fingerprint") == unit["fingerprint"]
                             for c in unit["clauses"]))

    def test_guard_partial_scope(self):
        unit = self.scoped(rules=["total >= 0"])
        guard = next(c for c in unit["clauses"] if c["text"] == batches.GUARD)
        self.assertIn("refuted", guard["evidence"])
        self.assertNotIn("total=-", guard["note"])
        self.assertEqual(next(c for c in unit["clauses"] if c["text"] == "result >= 0")["evidence"],
                         "unchecked")

    def test_confirmed_guard_preserved(self):
        self.write()
        self.rules()
        daily.confirm(self.db, "helpers.py", "chunk_count", batches.GUARD)
        self.scoped()
        unit = contracts.load(self.db, "helpers.py")["units"]["chunk_count"]
        guard = next(c for c in unit["clauses"] if c["text"] == batches.GUARD)
        self.assertEqual(guard["origin"], "confirmed via CLI")
        self.assertNotEqual(guard["evidence"]["fingerprint"], unit["fingerprint"])

    def test_formal_scope(self):
        self.scoped()
        args = ["helpers.py", "chunk_count", "result >= 0"]
        rules = ["total >= 0", "size > 0"]
        def certify():
            return contracts.source_proof(self.db, *args, rules)["status"]
        path = contracts.file_for(self.db, "helpers.py")
        before = path.read_bytes()
        with patch.object(batches.z3.Solver, "check", side_effect=AssertionError("solver invoked")):
            from ap import kernel
            self.assertEqual(certify(), "kernel_checked" if kernel.LEAN.is_file() else "proof_withheld")
            with patch.object(kernel, "LEAN", self.root / "absent"):
                self.assertEqual(certify(), "proof_withheld")
        self.assertEqual(contracts.source_proof(self.db, *args, [])["status"], "proof_withheld")
        self.assertEqual(path.read_bytes(), before)
        raw = json.loads(before)
        ev = next(c for c in raw["units"]["chunk_count"]["clauses"] if c["text"] == args[-1])["evidence"]
        self.assertEqual(ev["status"], "proved")
        ev.pop("certificate")
        ev["assurance"] = {"certificate": "checked"}
        path.write_text(json.dumps(raw))
        self.assertEqual(certify(), "proof_withheld")
        path.write_bytes(before)
        self.path.write_text(self.path.read_text().replace("(total + size - 1)", "total"))
        self.assertEqual(certify(), "proof_withheld")

    def test_uncertified_model(self):
        self.write()
        self.assertEqual(self.rules()[batches.RULE]["status"], "proved")
        result = contracts.source_proof(self.db, "helpers.py", "chunk_count", batches.RULE, [])
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("No independent", result["reason"])

    def test_lean_timeout(self):
        from ap import kernel
        code = "def x := 1\n#print axioms x\n-- keep\n#print axioms y\ndef z := 2"
        ordered = kernel.defer_axiom_reports(code)
        self.assertEqual(ordered, "def x := 1\n-- keep\ndef z := 2\n#print axioms x\n#print axioms y\n")
        partial = b"'x' does not depend on any axioms\n"
        for setting, seconds in [(None, 20), ("60", 60), ("0", 20), ("999999", 20), ("bad", 20)]:
            with self.subTest(setting=setting), patch.dict(os.environ), patch.object(
                    kernel, "LEAN", Path(__file__)), patch.object(kernel.subprocess, "run",
                    side_effect=subprocess.TimeoutExpired([], seconds, output=partial)) as run:
                if setting is None:
                    os.environ.pop("ANYPROOF_LEAN_TIMEOUT_SECONDS", None)
                else:
                    os.environ["ANYPROOF_LEAN_TIMEOUT_SECONDS"] = setting
                with self.assertRaisesRegex(ValueError, f"timed out after {seconds} seconds.*Proof withheld.*Retry"):
                    kernel.run_lean(ordered, {"x", "y"})
                self.assertEqual(run.call_count, 1)
                self.assertEqual(run.call_args.kwargs["timeout"], seconds)
                self.assertIn("-t200000", run.call_args.args[0])

    def test_lean_gate(self):
        from ap import kernel
        raw = b"def duration(m: int, s: int) -> int:\n    return m * 60 + s\n"
        args = (raw, "duration", "result == 60*m + s", [], {})
        self.assertNotIn("duration", kernel.statement(*args))
        with self.assertRaises(ValueError):
            kernel.statement(raw, "duration", "result == run(m)", [], {})
        if kernel.LEAN.is_file():
            self.assertEqual(kernel.check(*args)["prover"], "Lean 4")
            with self.assertRaisesRegex(ValueError, "rejected"):
                kernel.check(raw, "duration", "result == 61*m + s", [], {})
            with self.assertRaisesRegex(ValueError, "rejected"):
                kernel.check(raw, "duration", "result == 60*m + s", ["m < 0", "m >= 0"],
                             {"feasible_input": [0, 0]})
            with patch.object(kernel.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, "'anyproof' depends on axioms: [sorryAx]\n", "")):
                with self.assertRaisesRegex(ValueError, "axiom"):
                    kernel.check(*args)

    def test_replaced_batch_feedback(self):
        self.path.write_text("def chunk_count(total: int, size: int) -> int:\n    return (total + size - 1) // size\n")
        row = automatic.inspect_change(self.db, "helpers.py", time.monotonic()+10)
        self.assertIn(batches.GUARD, str(row["details"]))
        automatic.save(automatic.itemfile(self.db, "helpers.py"), row)
        self.scoped()
        automatic.settle(self.db, "helpers.py")
        fresh = automatic.work(self.db)["items"][0]
        self.assertNotIn(batches.GUARD, str(fresh))
        self.assertNotIn("refuted", str(fresh["evidence"]))
        self.assertTrue(any(r.get("claim") == "result >= 0" for r in fresh["evidence"].values()))

    def test_translation_bridge(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        # A shared bug still makes the direct theorem x-1 = x-1 provable.
        source = b"def inc(x: int): return x + 1\n"
        args = (source, "inc", "result == x + 1", [], {})
        with patch.dict(kernel.OPS, {kernel.ast.Add: "-"}):
            text = kernel.statement(*args)
            self.assertIn("(x0 - (1 : Int)) = (x0 - (1 : Int))", text)
            self.assertIn("(checkedBinary 0 .add addCorrect .ret)", text)
            with self.assertRaisesRegex(ValueError, "rejected"):
                kernel.check(*args)
        # The witness remains feasible under both assumptions, and the
        # return equality holds either way. Only the input bridge differs.
        with patch.dict(kernel.RELS, {kernel.ast.GtE: ">"}):
            with self.assertRaisesRegex(ValueError, "rejected"):
                kernel.check(source, "inc", "result == x + 1", ["x >= 0"], {"feasible_input": [1]})
        original = kernel.bytecode
        def corrupt_claim(code, names, variables):
            text = original(code, names, variables)
            return text.replace(".add ", ".sub ") if "result" in names else text
        with patch.object(kernel, "bytecode", corrupt_claim):
            with self.assertRaisesRegex(ValueError, "rejected"):
                kernel.check(*args)

    @unittest.skipUnless(sys.version_info[:2] in ((3, 11), (3, 12)), "Requires supported bytecode")
    def test_raw_instruction(self):
        from ap import kernel
        code = compile("x - 1", "<test>", "eval")
        original = list(kernel.dis.get_instructions(code))
        for changed in ([i for i in original if i.opname != "BINARY_OP"],
                        [i._replace(arg=0) if i.opname == "BINARY_OP" else i for i in original]):
            with patch.object(kernel.dis, "get_instructions", return_value=changed):
                with self.assertRaisesRegex(ValueError, "raw bytecode"):
                    kernel.bytecode(code, ["x"], ["x0"])

    def test_binary_refinement(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        # Addition and subtraction of zero agree for every x. Output comparison
        # alone cannot detect a swapped instruction in this particular program.
        args = (b"def f(x: int): return x - 0\n", "f", "result == x", [], {})
        original = kernel.dis.get_instructions

        def wrong_label(code):
            return [i._replace(argrepr="+") if i.opname == "BINARY_OP" else i for i in original(code)]

        with patch.object(kernel.dis, "get_instructions", wrong_label):
            self.assertIn("checkedBinary 10 .add addCorrect", kernel.statement(*args))
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(*args)

    @unittest.skipUnless(sys.version_info[:2] in ((3, 11), (3, 12)), "Requires supported bytecode")
    def test_branch_targets(self):
        from ap import kernel
        code = compile("1 if x < 0 or x >= 8 else 0", "<test>", "eval")
        original = list(kernel.dis.get_instructions(code))
        translated = kernel.bytecode(code, ["x"], ["x0"])
        self.assertIn(".lt true (by decide)", translated)
        self.assertIn(".ge false (by decide)", translated)
        for opcode in (114, 115):
            changed = [i._replace(argval=i.argval + 2) if i.opcode == opcode else i for i in original]
            with patch.object(kernel.dis, "get_instructions", return_value=changed):
                with self.assertRaisesRegex(ValueError, "jump target"):
                    kernel.bytecode(code, ["x"], ["x0"])

    def test_branch_refinement(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        # Both arms give x. A reversed jump or incorrect comparison therefore
        # still satisfies the final return equality for every integer.
        args = (b"def f(x: int): return x if x < 0 else x\n", "f", "result == x", [], {})
        original = kernel.bytecode
        for replacement in (".lt true", ".le false"):
            def corrupt(*params):
                return original(*params).replace(".lt false", replacement)
            with self.subTest(replacement=replacement), patch.object(kernel, "bytecode", corrupt):
                self.assertIn(replacement + " (by decide)", kernel.statement(*args))
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check(*args)

    def test_continuation_binding(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        args = (b"def f(x: int): return x if x < 0 else x + 0\n", "f", "result == x", [], {})
        original = kernel.bytecode
        short = "(.push x0 .ret)"
        long = "(.push x0 (.push (0 : Int) (checkedBinary 0 .add addCorrect .ret)))"

        def swapped(code, names, variables):
            body = original(code, names, variables)
            if code.co_name == "f":
                self.assertIn(long + " " + short, body)
                return body.replace(long + " " + short, short + " " + long)
            return body

        with patch.object(kernel, "bytecode", swapped):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(*args)

    @unittest.skipUnless(sys.version_info[:2] in ((3, 11), (3, 12)), "Requires supported bytecode")
    def test_stream_inventory(self):
        from ap import kernel
        code = compile("x if x < 0 else y", "<test>", "eval")
        program = kernel.bytecode(code, ["x", "y"], ["x0", "x1"])
        raw = code.co_code
        stream = ",".join(f"({a},{b})" for a, b in zip(raw[::2], raw[1::2]))
        self.assertIn("[" + stream + "]", program)
        self.assertIn("checkedProgram", program)
        mixed = compile("def f(x):\n    y = x + 1\n    return y if x > 0 else 0\n", "", "exec")
        fn = next(c for c in mixed.co_consts if hasattr(c, "co_code"))
        translated = kernel.bytecode(fn, ["x"], ["x0"])
        self.assertIn("checkedProgram", translated)
        self.assertIn(".bindLocal", translated)

    def test_local_slot(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        raw = (b"def f(x: int):\n    a = x + 1\n    b = x + 1\n"
               b"    return b if a > 0 else 0\n")
        args = (raw, "f", "result == (x + 1 if x + 1 > 0 else 0)", [], {})
        original = kernel.lift

        def wrong_slot(*params, **kwargs):
            program = original(*params, **kwargs)
            if params[0].co_name == "f":
                self.assertIn("(.push t0_2 .ret)", program)
                return program.replace("(.push t0_2 .ret)", "(.push t0_1 .ret)")
            return program

        self.assertIn("checkedProgram", kernel.check(*args)["theorem"])
        with patch.object(kernel, "lift", wrong_slot), self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check(*args)

    def test_local_inference(self):
        from ap import kernel
        self.path.write_text('def remaining(x: int):\n    """\n'
                             + ''.join(f'    >>> remaining({n})\n    {max(0, n-1)}\n' for n in (0, 1, 2, 5, 9))
                             + '    """\n    spare = x - 1\n    return spare if spare > 0 else 0\n')
        saved = contracts.refresh(self.db, self.path)[0]
        rule, = saved["units"]["remaining"]["clauses"]
        self.assertEqual(rule["text"], "result == (0 if x <= 1 else x - 1)")
        report = contracts.certify_file(self.db, self.path)
        self.assertEqual(report["status"], "all_claims_checked" if kernel.LEAN.is_file() else "proof_withheld")
        self.path.write_text(self.path.read_text().replace("spare = x - 1", "spare = x - 2"))
        self.assertEqual(contracts.certify_file(self.db, self.path)["checked"], 0)
        changed = contracts.refresh(self.db, self.path)[0]["units"]["remaining"]
        self.assertTrue(changed.get("example_conflict"))
        rejected = contracts.certify_file(self.db, self.path)
        self.assertEqual(rejected["status"], "proof_withheld")
        self.assertIn(changed["example_conflict"], rejected["results"][0]["reason"])
        fresh = self.root / "fresh.py"
        fresh.write_bytes(self.path.read_bytes())
        contracts.refresh(self.db, fresh)
        self.assertIn("Recorded example conflict", contracts.certify_file(self.db, fresh)["results"][0]["reason"])

    def test_conditional_local(self):
        from ap import affine_certificate, kernel
        self.path.write_text("# coding: utf-8\ndef seconds_left(deadline: int, now: int) -> int:\n"
                             "    remaining = deadline - now if deadline > now else 0\n"
                             "    return remaining\n")
        rules = ["deadline >= 0", "now >= 0"]
        claim = "result == (deadline - now if deadline > now else 0)"
        contracts.refresh(self.db, self.path)
        contracts.specify(self.db, self.path, "seconds_left", requires=rules, ensures=[claim])
        unit = contracts.load(self.db, self.path.name)["units"]["seconds_left"]
        cert = unit["clauses"][-1]["evidence"]["certificate"]
        self.assertEqual(cert["format"], affine_certificate.BRANCH)
        affine_certificate.verify(self.path.read_bytes(), "seconds_left", claim, cert, rules)
        if kernel.LEAN.is_file():
            result = contracts.source_proof(self.db, self.path, "seconds_left", claim, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn("theorem physicalReturn", result["proof"]["theorem"])

    def test_conditional_local_inference(self):
        from ap import affine_certificate
        rows = [(1, 4), (1, 3), (1, 2), (2, 2), (3, 2), (4, 2), (6, 4), (9, 2)]
        self.path.write_text('def remaining(a: int, b: int):\n    """\n'
                             + ''.join(f'    >>> remaining({a}, {b})\n    {max(a-b, 0)}\n' for a, b in rows)
                             + '    """\n    x = a - b if a > b else 0\n    y = x\n    return y\n')
        saved = contracts.refresh(self.db, self.path)[0]
        rule, = saved["units"]["remaining"]["clauses"]
        self.assertIn("confirm intent", rule["origin"])
        cert = rule["evidence"]["certificate"]
        self.assertEqual(cert["format"], affine_certificate.BRANCH)
        affine_certificate.verify(self.path.read_bytes(), "remaining", rule["text"], cert, [])

    def test_conditional_local_rejections(self):
        from ap import affine_certificate as checker
        for value in ("x if x > 0 else x * x", "0 if x == x else missing",
                      "0 if x == x else False", "0 if x > 0 else g(x)", "1 if x else 0"):
            raw = f"def f(x: int):\n    ignored = {value}\n    return x\n".encode()
            with self.subTest(value=value), self.assertRaises(checker.Unsupported):
                checker.source_expression(raw, "f")

    def test_local_unsafe(self):
        from ap import affine_certificate as checker
        for statement in ("x = 3", "a = 1 // 0", "a = x * x", "a = missing", "a = False",
                          "a = a + 1", "a = x\n    a = 2", "a = f(x)", "a = external()"):
            raw = f"def f(x: int):\n    {statement}\n    return x\n".encode()
            with self.subTest(statement=statement), self.assertRaises(checker.Unsupported):
                checker.source_expression(raw, "f")
        self.assertEqual(checker.source_form(
            b"def f(x: int):\n    a = 3 * x\n    b = a - 2\n    return a + b\n", "f"),
            (["x"], [6, -2]))

    def test_stack_branch(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        raw = b"def f(x: int, y: int): return x if 0 <= x < y else y\n"
        proof = kernel.check(raw, "f", "result == (x if 0 <= x < y else y)", [], {})
        self.assertIn("theorem verifiedReturn", proof["theorem"])
        self.assertIn("sourceCorrespondence", proof["theorem"])
        self.assertIn("claimCorrespondence", proof["theorem"])
        self.assertIn("CPython", proof["trusted_boundary"])
        self.assertIn("branchCorrect", proof["theorem"])
        self.assertIn("branchSpec", proof["branch_refinement"])

    def test_stack_rejections(self):
        from ap import kernel
        for text in ("unknown(x)", "x ** 3", "x / 2", "x % 3", "x + True", "x.attr"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                kernel.bytecode(compile(text, "<restricted>", "eval"), ["x"], ["x0"])
        if kernel.LEAN.is_file():
            with patch.object(kernel.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, "'anyproof' does not depend on any axioms\n", "")):
                with self.assertRaisesRegex(ValueError, "Missing theorem"):
                    kernel.check(b"def f(x: int): return x\n", "f", "result == x", [], {})
