import sys
import time
import subprocess
from unittest.mock import patch
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, contract_harness, daily, planner, review
from ap.core import Project
from ap.frontends import adapters


class CallTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        (self.root/"limits.py").write_text("def accept(size: int): return size\n")
        contracts.refresh(self.db, "limits.py")
        contracts.specify(self.db, "limits.py", "accept", requires=["size >= 1"], ensures=["returns input"])
        self.path = self.root / "caller.py"

    def check_call(self, body):
        self.path.write_text("from limits import accept\ndef send(n: int):\n    " + body + "\n")
        c, _ = contracts.refresh(self.db, "caller.py")
        return c["units"]["send"]["boundaries"][0]

    def table(self, body, values="[(2, 2), (1, 1)]", params="n, expected"):
        path = self.root / "test_limits.py"
        path.write_text("import pytest as pt\nfrom limits import accept as take\n"
                        f"@pt.mark.parametrize('n, expected', {values})\n"
                        f"def test_take({params}):\n    {body}\n")
        c, _ = contracts.refresh(self.db, path, write=False)
        return c["units"]["test_take"]["boundaries"][0]

    def test_literal_call_boundary(self):
        for body in ("result = take(n)\n    assert result == expected",
                     "assert take(size=n) == expected", "assert expected == take(n)"):
            row = self.table(body, params="expected, n")
            self.assertEqual(row["status"], "proved", row)
            self.assertEqual(row["rows"], 2)
            self.assertEqual(row["line"], 5)
            row = self.table(body, "[(2, 2), (0, 0)]")
            self.assertEqual(row["status"], "refuted")
            self.assertIn("row 2", row["note"])
            self.assertIn("accept(size=0)", row["note"])
        hook = automatic.inspect_change(self.db, "test_limits.py", time.monotonic()+10)
        self.assertTrue(hook["attention"])
        self.assertIn("row 2", hook["contract_message"])
        self.assertEqual(hook["contract_failures"], {"test_take": "refuted"})
        self.assertIsNone(contracts.load(self.db, "test_limits.py"))

    def assertions(self, body):
        path = self.root/"test_limits.py"
        path.write_text("from limits import accept as take\ndef test_take():\n    " + body + "\n")
        c, _ = contracts.refresh(self.db, path, write=False)
        return c["units"]["test_take"]["boundaries"][0]

    def test_assertion_inputs(self):
        row = self.assertions("assert take(3) == 7\n    assert 4 == take(size=4)")
        self.assertEqual((row["status"], row["lines"]), ("proved", [3,4]))
        self.assertEqual(row["scope"], "literal assertion inputs")
        self.assertIn("does not establish the outputs", row["note"])
        row = self.assertions("assert take(3) == 3\n    assert 0 == take(size=0)")
        self.assertEqual((row["status"], row["line"]), ("refuted", 4))
        self.assertIn("accept(size=0)", row["note"])

    def test_assertion_inputs_reject_partial_coverage(self):
        for other in ["assert take(1) == take(1)", "assert take(2) == 2, take(0)",
                      "if False: assert take(0) == 0", "assert take(n) == 1",
                      "assert take(True) == 1", "assert take(*[0]) == 0",
                      "assert take(2, size=0) == 2", "take = other"]:
            row = self.assertions("assert take(1) == 1\n    " + other)
            self.assertEqual(row["status"], "review", other)
        (self.root/"limits.py").write_text("def accept(size: int): return size + 1\n")
        self.assertEqual(self.assertions("assert take(1) == 1")["status"], "review")

    def test_literal_call_limits(self):
        for body in ("assert take(n) == take(n)", "assert take(n * n) == expected",
                     "if n: assert take(n) == expected", "n += 2\n    assert take(n) == expected",
                     "result = take(n)\n    yield result"):
            self.assertEqual(self.table(body)["status"], "review", body)
        self.assertEqual(self.table("assert take(n) == expected", "load_rows()")["status"], "review")
        (self.root / "limits.py").write_text("def accept(size: int): return size + 1\n")
        self.assertEqual(self.table("assert take(n) == expected")["status"], "review")

    def test_table_integer_requirement(self):
        (self.root / "limits.py").write_text("def accept(size: int, y: int): return size+y\n")
        contracts.refresh(self.db, "limits.py")
        contracts.specify(self.db, "limits.py", "accept", requires=["size and y are signed integers"],
                          ensures=["an integer"])
        self.assertEqual(self.table("assert take(n, -1) == expected")["status"], "proved")
        contracts.specify(self.db, "limits.py", "accept", requires=["size and y are positive integers"])
        self.assertEqual(self.table("assert take(n, -1) == expected")["status"], "review")

    def pipeline(self, code, requirement="n >= 1"):
        (self.root/"convert.py").write_text("def scale(x: int): return x * 2\n")
        contracts.refresh(self.db, "convert.py")
        contracts.specify(self.db, "convert.py", "scale", requires=["x >= 0"], ensures=["result == x * 2"])
        self.path.write_text("from limits import accept\nfrom convert import scale as double\n"
                             "def send(n: int):\n    " + code + "\n")
        contracts.refresh(self.db, "caller.py")
        contracts.specify(self.db, "caller.py", "send", requires=[requirement],
                          ensures=["result == n * 2", "result >= 1"], effects=["No side effects"])
        return contracts.refresh(self.db, "caller.py")[0]["units"]["send"]

    def test_compose_integer_pipeline(self):
        for code in ["a = double(n)\n    return accept(size=a)", "return accept(double(x=n))",
                     "a = double(n)\n    b = accept(a)\n    return b"]:
            unit = self.pipeline(code)
            self.assertEqual([b["status"] for b in unit["boundaries"]], ["proved", "proved"])
            self.assertEqual(contracts.state(unit), "checked")
            self.assertEqual(unit["clauses"][1]["evidence"]["tool"], "z3-compose")

    def forwarded(self, body, requirement="n >= 0"):
        self.pipeline(body, requirement)
        (self.root/"wrapper.py").write_text("from caller import send as deliver\n"
            "def wrapped(count: int): return deliver(n=count)\n")
        contracts.refresh(self.db, "wrapper.py")
        contracts.specify(self.db, "wrapper.py", "wrapped", requires=["count >= 0"],
                          ensures=["result == 2 * count"])
        return contracts.refresh(self.db, "wrapper.py")[0]["units"]["wrapped"]

    def test_forwarding_chain(self):
        u = self.forwarded("a = double(n)\n    if a == 0: return 0\n    return accept(a)")
        self.assertEqual(contracts.state(u), "checked")
        self.assertEqual([b["target"] for b in u["boundaries"]],
                         ["caller.py:send", "convert.py:scale", "limits.py:accept"])
        self.assertEqual(u["boundaries"][-1]["source"], "caller.py")
        plan = planner.composition_plan(self.db, "wrapper.py", "wrapped", "result == 3 * arg0")
        self.assertEqual(plan["status"], "refuted")
        (self.root/"convert.py").write_text("def scale(x: int): return x * 3\n")
        stale = contracts.refresh(self.db, "wrapper.py")[0]["units"]["wrapped"]
        self.assertEqual(contracts.state(stale), "stale")
        contracts.refresh(self.db, "convert.py")
        changed = contracts.refresh(self.db, "wrapper.py")[0]["units"]["wrapped"]
        self.assertEqual(contracts.state(changed), "refuted")

    def test_forwarded_guard_does_not_narrow_caller(self):
        u = self.forwarded("a = double(n)\n    if a == 0: return 1\n    return accept(a)")
        self.assertEqual(contracts.state(u), "refuted")
        self.assertIn("wrapped(count=0) returned 1", u["clauses"][-1]["evidence"]["note"])

    def test_forwarded_call_fails_before_output(self):
        u = self.forwarded("return accept(double(n))")
        self.assertEqual(contracts.state(u), "refuted")
        self.assertIn("wrapped(count=0)", u["boundaries"][-1]["note"])
        self.assertIn("accept(size=0)", u["boundaries"][-1]["note"])
        self.assertIn("via caller.py:send", u["boundaries"][-1]["note"])
        rows = daily.inspect_units(self.db, "wrapper.py", contracts.index(self.db))
        self.assertIn("refuted at caller.py:4", [cl["evidence"] for cl in rows[0]["clauses"]])
        self.assertNotIn("evidence", u["clauses"][-1])

    def test_forwarded_cycle_or_shadow_is_not_proof(self):
        for body in ["return send(n)", "a = double(n)\n    return other(a)",
                     "double = n\n    return double(n)"]:
            u = self.forwarded(body)
            self.assertNotEqual(contracts.state(u), "checked")
            self.assertNotEqual((u["clauses"][-1].get("evidence") or {}).get("status"), "proved")

    def test_forwarded_import_rebound_by_pattern(self):
        self.forwarded("a = double(n)\n    if a == 0: return 0\n    return accept(a)")
        with self.path.open("a") as stream:
            stream.write("match replacement:\n    case double: pass\n")
        contracts.refresh(self.db, self.path)
        u = contracts.refresh(self.db, "wrapper.py")[0]["units"]["wrapped"]
        self.assertNotEqual(contracts.state(u), "checked")

    def test_chain_counterexample(self):
        unit = self.pipeline("a = double(n)\n    return accept(a)", "n >= 0")
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertEqual(unit["boundaries"][1]["note"], "send(n=0) calls accept(size=0)")
        self.assertEqual(unit["boundaries"][1]["line"], 5)

    def test_chain_first_call_counterexample(self):
        unit = self.pipeline("return accept(double(n))", "n >= -1")
        self.assertEqual(unit["boundaries"][0]["status"], "refuted")
        self.assertIn("scale(x=-1)", unit["boundaries"][0]["note"])

    def test_chain_includes_guarded_return_in_output(self):
        body = "value = double(n)\n    if value == 0: return 0\n    return accept(value)"
        unit = self.pipeline(body, "n >= 0")
        self.assertEqual([b["status"] for b in unit["boundaries"]], ["proved", "proved"])
        self.assertEqual(unit["clauses"][1]["evidence"]["status"], "proved")
        failure = unit["clauses"][2]["evidence"]
        self.assertEqual(failure["status"], "refuted")
        self.assertIn("send(n=0) returned 0", failure["note"])

    def test_conditional_postcondition_on_pipeline(self):
        self.pipeline("value = double(n)\n    if value == 0: return 1\n    return accept(value)", "n >= 0")
        result = contracts.specify(self.db, "caller.py", "send", ensures=[
            "result == 1 if n == 0 else result >= 2",
            "result == 0 if n == 0 else result >= 2",
            "result == 1 if n == 0 else result >= 3",
            "result == 1 if n == 0 else unknown(n)",
        ])
        self.assertEqual([cl["evidence"] for cl in result["contract"]["clauses"][-4:]],
                         ["proved by z3-compose", "refuted by z3-compose",
                          "refuted by z3-compose", "unchecked"])

    def test_chain_planner_rebuilds_requested_claim(self):
        self.pipeline("a = double(n)\n    return accept(a)")
        path = contracts.file_for(self.db, "caller.py")
        before = path.read_bytes()
        for claim, state in [("", "proved"), ("result == 2 * arg0", "proved"),
                             ("result == n * 3", "refuted")]:
            plan = planner.plan(self.db, "caller.py", "send", claim)
            self.assertEqual(plan["status"], state)
            self.assertEqual(plan["assumptions"], ["n >= 1"])
            self.assertFalse(plan["requires_execution"])
            self.assertEqual(len(plan["boundaries"]), 2)
        self.assertEqual(path.read_bytes(), before)
        (self.root/"convert.py").write_text("def scale(x: int): return x - 1\n")
        self.assertIsNone(planner.composition_plan(self.db, "caller.py", "send", "result == 2 * arg0"))

    def test_chain_planner_separates_call_and_output(self):
        self.pipeline("return accept(double(n))", "n >= 0")
        plan = planner.plan(self.db, "caller.py", "send", "result == 2 * arg0")
        self.assertEqual(plan["status"], "review_required")
        self.assertEqual(plan["boundaries"][-1]["status"], "refuted")
        self.assertIn("accept(size=0)", plan["inferred_results"][0]["note"])
        self.assertEqual(planner.plan(self.db, "caller.py", "send")["status"], "refuted")

    def test_pipeline_stale_and_recheck(self):
        self.assertEqual(contracts.state(self.pipeline("return accept(double(n))")), "checked")
        (self.root/"convert.py").write_text("def scale(x: int): return x - 1\n")
        unit = contracts.refresh(self.db, "caller.py")[0]["units"]["send"]
        self.assertEqual(contracts.state(unit), "stale")
        contracts.refresh(self.db, "convert.py")
        unit = contracts.refresh(self.db, "caller.py")[0]["units"]["send"]
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertIn("accept(size=0)", unit["boundaries"][-1]["note"])

    def test_pipeline_refuses_unsupported_or_ambiguous_steps(self):
        for code in ["a = double(n)\n    a = 1\n    return accept(a)",
                     "return accept(double(n * n))", "return accept(double(n) if n else 0)",
                     "a = double(n)\n    print(a)\n    return accept(a)"]:
            unit = self.pipeline(code)
            self.assertTrue(all(b["status"] == "review" for b in unit["boundaries"]), code)

    def test_compatible(self):
        row = self.check_call("if n <= 0: raise ValueError()\n    return accept(n)")
        self.assertEqual(row["status"], "proved")
        self.assertEqual(row["line"], 4)
        self.assertEqual(contracts.state(contracts.load(self.db, "caller.py")["units"]["send"]), "unspecified")

    def test_call_replay(self):
        import json
        from ap import finite_certificate as finite
        row = self.forwarded("return accept(double(n))")["boundaries"][-1]
        self.assertEqual(row["replay"], "source_checked")
        witness = row["call_witness"]
        self.assertEqual(witness["arguments"], {"size": 0})
        self.assertEqual(witness["failed_rule"], "size >= 1")
        self.assertEqual(witness["reached_calls"]["convert.py:scale"]["examples"][0]["output"], 0)
        cmd = [sys.executable, "-I", "-S", finite.__file__, "--call", str(self.root),
               "wrapper.py", "wrapped", '["count >= 0"]']
        saved = contracts.file_for(self.db, "wrapper.py")
        replay = subprocess.run(cmd + [str(saved)], capture_output=True, text=True)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertIn("accept(size=0). Violates size >= 1", replay.stdout)
        for key, value in (("arguments", {"size": 1}), ("line", 10), ("column", 0),
                           ("inputs", [1]), ("via", []), ("failed_rule", "size > 2")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                finite.verify_call(self.root, "wrapper.py", "wrapped", ["count >= 0"], dict(witness, **{key: value}))
        with self.assertRaisesRegex(finite.Disagreement, "source replay .*arguments"):
            finite.verify_call(self.root, "wrapper.py", "wrapped", ["count >= 0"], dict(witness, arguments={"size": 1}))
        with self.assertRaisesRegex(finite.Disagreement, "Caller requirements"):
            finite.verify_call(self.root, "wrapper.py", "wrapped", [], witness)
        data = json.loads(saved.read_text())
        data["units"]["wrapped"]["boundaries"][-1]["note"] = "fabricated example"
        saved.write_text(json.dumps(data))
        stale = contracts.load(self.db, "wrapper.py")["units"]["wrapped"]["boundaries"][-1]
        self.assertEqual(stale["status"], "review")
        self.assertNotIn("call_witness", stale)
        self.assertNotIn("guard_hint", stale)

    def test_call_mismatch(self):
        from ap import composition
        original = composition.bind_call
        def wrong(*args):
            bindings = original(*args)
            bindings["size"] -= 1
            return bindings
        with patch.object(composition, "bind_call", wrong):
            row = self.check_call("return accept(1)")
        self.assertEqual(row["status"], "review")
        self.assertEqual(row["replay"], "disagreement")
        self.assertNotIn("guard_hint", row)
        self.assertNotIn("call_witness", row)

    def test_call_stale(self):
        from ap import finite_certificate as finite
        row = self.check_call("return accept(size=n - 1)")
        self.assertEqual(row["replay"], "source_checked")
        contracts.specify(self.db, "limits.py", "accept", requires=["size < 99"])
        current = contracts.load(self.db, "caller.py")["units"]["send"]["boundaries"][0]
        # Propagation replaces the old witness. Its previous copy must fail.
        self.assertEqual(current["replay"], "source_checked")
        self.assertIn("size < 99", current["call_witness"]["requirement"])
        with self.assertRaises(ValueError):
            finite.verify_call(self.root, "caller.py", "send", [], row["call_witness"])
        (self.root/"limits.py").write_text("def accept(size: int): return size + 1\n")
        current = contracts.load(self.db, "caller.py")["units"]["send"]["boundaries"][0]
        self.assertEqual(current["status"], "review")

    def test_call_path(self):
        from ap import finite_certificate as finite
        row = self.check_call("return accept(n) if n >= 0 else 0")
        w = row["call_witness"]
        self.assertEqual(w["inputs"], [0])
        self.assertEqual(w["arguments"], {"size": 0})
        with self.assertRaisesRegex(finite.Disagreement, "did not violate"):
            finite.verify_call(self.root, "caller.py", "send", [], dict(w, inputs=[-1]))
        self.check_call("return accept(n) if n > 0 else accept(n - 1)")
        rows = contracts.load(self.db, "caller.py")["units"]["send"]["boundaries"]
        self.assertEqual([r["status"] for r in rows], ["proved", "refuted"])
        self.assertEqual(rows[1]["call_witness"]["column"], 35)

    def test_guard_advice(self):
        row = self.check_call("return accept(n - 1)")
        self.assertEqual(row["guard_hint"], dict(caller="send", scope="integer model at this call",
                                                 applied=False, condition="n >= 2"))
        c = contracts.load(self.db, "caller.py")
        self.assertEqual(c["units"]["send"]["clauses"], [])
        self.assertIn("needs n >= 2 in send", contracts.headline(c))
        shown = daily.inspect_units(self.db, "caller.py", contracts.index(self.db))[0]
        self.assertEqual(shown["state"], "refuted")
        self.assertIn("needs n >= 2", shown["clauses"][-1]["note"])
        self.assertEqual(self.check_call("return accept(5 - n)")["guard_hint"]["condition"], "n <= 4")
        safe = self.check_call("if n < 2: return 0\n    return accept(n - 1)")
        self.assertNotIn("guard_hint", safe)
        self.assertEqual(safe["status"], "proved")

    def test_path_advice(self):
        self.path.write_text("def gap(a: int, b: int): return a - b\n"
                             "def send(now: int, due: int): return gap(now, due) if now >= due else 0\n")
        contracts.refresh(self.db, self.path)
        contracts.specify(self.db, self.path, "gap", requires=["b >= 0", "a > b"])
        contracts.specify(self.db, self.path, "send", requires=["due >= 0"],
                          ensures=["result == (now - due if now > due else 0)"])
        c, _ = contracts.refresh(self.db, self.path)
        u = c["units"]["send"]
        row, = u["boundaries"]
        self.assertEqual(row["status"], "refuted")
        self.assertEqual(row["guard_hint"]["condition"], "now > due")
        self.assertEqual([cl["text"] for cl in u["clauses"] if cl["kind"] == "requires"], ["due >= 0"])
        r = contracts.source_proof(self.db, self.path, "send", u["clauses"][-1]["text"], ["due >= 0"])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertIn("needs now > due", r["reason"])

    def test_guard_rejections(self):
        from ap import composition
        row = self.check_call("return accept(0)")
        self.assertIsNone(row["guard_hint"]["condition"])
        self.assertIn("No input reaching", contracts.guard_message(row))
        with patch.object(composition, "guard_expression", return_value="n >= 1"):
            wrong = self.check_call("return accept(n - 1)")
            self.assertEqual(wrong["status"], "refuted")
            self.assertNotIn("guard_hint", wrong)
        with patch.object(composition, "guard_expression", return_value="unknown +"):
            invalid = self.check_call("return accept(n - 2)")
            self.assertNotIn("guard_hint", invalid)
            self.assertIn("calls accept", invalid["note"])

    def test_forwarded_advice(self):
        u = self.forwarded("return accept(double(n))")
        row = u["boundaries"][-1]
        self.assertEqual(row["guard_hint"]["condition"], "count >= 1")
        self.assertEqual(row["guard_hint"]["caller"], "wrapped")
        self.assertEqual(row["status"], "refuted")
        self.assertEqual(row["via"], ["caller.py:send"])

    def test_bad_and_repair(self):
        row = self.check_call("return accept(n - 1)")
        self.assertEqual(row["status"], "refuted")
        self.assertIn("calls accept(size=", row["note"])
        c = contracts.load(self.db,"caller.py")
        self.assertIn("calls accept", contracts.headline(c))
        self.assertEqual(daily.inspect_units(self.db,"caller.py",contracts.index(self.db))[0]["state"],"refuted")
        r = contracts.specify(self.db, "caller.py", "send", requires=["n >= 2"], ensures=["returns size"])
        self.assertEqual(r["contract"]["boundaries"][0]["status"], "proved")
        contracts.specify(self.db, "limits.py", "accept", requires=["size >= 2"], ensures=["returns input"])
        current = contracts.load(self.db, "caller.py")["units"]["send"]
        self.assertEqual(current["boundaries"][0]["status"], "refuted")
        self.assertIn("send(n=2) calls accept(size=1)", current["boundaries"][0]["note"])

    def test_local(self):
        self.path.write_text("def emit(size: int): return size\n"
                             "def send(n: int): return emit(n - 1)\n")
        contracts.refresh(self.db, "caller.py")
        contracts.specify(self.db, "caller.py", "emit", requires=["size >= 0"], ensures=["returns input"])
        c = contracts.load(self.db,"caller.py")
        self.assertEqual(c["units"]["send"]["boundaries"][0]["status"], "refuted")
        contracts.specify(self.db, "caller.py", "send", requires=["n > 0"], ensures=["returns size"])
        c = contracts.load(self.db,"caller.py")
        self.assertEqual(c["units"]["send"]["boundaries"][0]["status"], "proved")

    def test_postcondition(self):
        limits = self.root/"bounds.py"
        limits.write_text("def clamp(x, lower, upper):\n    if lower > upper: raise ValueError()\n"
                          "    return min(max(x, lower), upper)\n")
        contracts.refresh(self.db, "bounds.py")
        contracts.specify(self.db, "bounds.py", "clamp", requires=["lower <= upper"],
                          ensures=["returns nearest value"])
        self.path.write_text("from bounds import clamp\ndef pick(i: int, n: int):\n"
                             "    if n == 0: return -1\n    return clamp(i, 0, n - 1)\n")
        contracts.refresh(self.db, "caller.py")
        r = contracts.specify(self.db, "caller.py", "pick", requires=["n >= 0"],
                               ensures=["n != 0 or result == -1", "n == 0 or 0 <= result < n",
                                        "not (0 <= i < n) or result == i", "result >= 0"])
        rows = r["contract"]["clauses"]
        self.assertEqual([x["evidence"] for x in rows[1:]],
                         ["proved by z3-compose"] * 3 + ["refuted by z3-compose"])
        limits.write_text(limits.read_text().replace("max(x, lower)", "max(x, upper)"))
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(contracts.state(c["units"]["pick"]), "stale")
        contracts.refresh(self.db, "bounds.py")
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(contracts.state(c["units"]["pick"]), "stale")

    def test_changed_dependency(self):
        self.check_call("return accept(1)")
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "add", "limits.py", "caller.py"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=QA", "-c", "user.email=qa@example.invalid",
                        "commit", "-qm", "baseline"], cwd=self.root, check=True)
        (self.root/"limits.py").write_text("def accept(size: int): return size + 1\n")
        with patch.object(review.Path, "cwd", return_value=self.root):
            rows = review.review()
        caller = next(r for r in rows if r["path"] == "caller.py")
        self.assertEqual(caller["affected_by"], ["limits.py"])
        self.assertIn("dependency changed", str(caller))

    def test_keyword_and_alias(self):
        self.assertEqual(self.check_call("return accept(size=n)")["status"], "refuted")
        self.path.write_text("from limits import accept as submit\ndef send(n: int):\n"
                             "    amount = n - 1\n    if amount <= 0: return 0\n"
                             "    sent = submit(size=amount)\n    return sent\n")
        c, _ = contracts.refresh(self.db, "caller.py")
        row = c["units"]["send"]["boundaries"][0]
        self.assertEqual(row["target"], "limits.py:accept")
        self.assertEqual(row["status"], "proved")
        self.path.write_text(self.path.read_text().replace("amount <= 0", "amount < 0"))
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertIn("send(n=1) calls accept(size=0)", c["units"]["send"]["boundaries"][0]["note"])

    def test_defaults_and_invalid_bindings(self):
        (self.root/"limits.py").write_text(
            "def accept(size: int, /, *, minimum: int = 3): return size\n")
        contracts.refresh(self.db, "limits.py")
        contracts.specify(self.db, "limits.py", "accept", requires=["minimum <= size"],
                          ensures=["returns input"])
        self.assertEqual(self.check_call("return accept(2)")["status"], "refuted")
        self.assertEqual(self.check_call("return accept(2, minimum=1)")["status"], "proved")
        for bad in ["accept(size=4)", "accept(1, 2)", "accept(*[4])", "accept(4, **{})"]:
            self.assertEqual(self.check_call("return " + bad)["status"], "review")
        # Unlike an invalid runtime binding, repeated literal keywords cannot compile.
        with self.assertRaisesRegex(ValueError, "compilation failed at line 3"):
            self.check_call("return accept(3, minimum=2, minimum=4)")

    def test_generator_diagnostic(self):
        self.path.write_text("from limits import accept as take\ndef send(n: int):\n"
                             "    if n < 0: yield n\n    first = take(n)\n    return first + take(n)\n")
        unit = contracts.refresh(self.db, "caller.py")[0]["units"]["send"]
        row = unit["boundaries"][0]
        self.assertEqual((row["status"], row["line"]), ("review", 4))
        self.assertIn("send line 3", row["note"])
        self.assertIn("even if that branch never runs", row["note"])

    def test_composed_keyword_order(self):
        (self.root/"bounds.py").write_text("def clamp(x, lower, upper):\n"
            "    if lower > upper: raise ValueError()\n    return min(max(x, lower), upper)\n")
        contracts.refresh(self.db, "bounds.py")
        contracts.specify(self.db, "bounds.py", "clamp", requires=["lower <= upper"],
                          ensures=["returns nearest value"])
        self.path.write_text("from bounds import clamp as clip\ndef pick(i: int, n: int):\n"
                             "    end = n - 1\n    if end < 0: return -1\n"
                             "    chosen = clip(upper=end, x=i, lower=0)\n    return chosen\n")
        contracts.refresh(self.db, "caller.py")
        r = contracts.specify(self.db, "caller.py", "pick", requires=["n >= 0"],
                               ensures=["n == 0 or 0 <= result < n", "n != 0 or result == -1"])
        self.assertEqual(r["contract"]["state"], "checked")
        with self.assertRaisesRegex(ValueError, "no clause"):
            contract_harness.build(self.db, "caller.py", "pick", pending_only=True)
        self.assertEqual(r["contract"]["clauses"][1]["evidence"], "proved by z3-compose")
        self.path.write_text(self.path.read_text().replace("upper=end, x=i, lower=0", "lower=end, x=i, upper=0"))
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(c["units"]["pick"]["boundaries"][0]["status"], "refuted")

    def index_wrapper(self, upper="last", value="idx", fn="clamp_index", requirement="length >= 0"):
        (self.root/"bounds.py").write_text("def clamp(x, lower, upper):\n"
            "    if lower > upper: raise ValueError()\n    return min(max(x, lower), upper)\n")
        contracts.refresh(self.db, "bounds.py")
        contracts.specify(self.db, "bounds.py", "clamp", requires=["lower <= upper"])
        self.path.write_text(f"from bounds import clamp as clip\ndef {fn}(length: int, idx: int):\n"
            "    last = length - 1\n    if last < 0: return -9\n"
            f"    selected = clip({value}, upper={upper}, lower=0)\n    return selected\n")
        contracts.refresh(self.db, "caller.py")
        contracts.specify(self.db, "caller.py", fn, requires=[requirement])
        return contracts.refresh(self.db, "caller.py")[0]["units"][fn]

    def test_index_roles_and_domain(self):
        unit = self.index_wrapper()
        inferred = [c for c in unit["clauses"] if "confirm intent" in c["origin"]]
        self.assertEqual(len(inferred), 4)
        self.assertTrue(all(c["evidence"]["status"] == "proved" for c in inferred))
        self.assertFalse(any("-9" in c["text"] for c in inferred))
        self.assertEqual(daily.inspect_units(self.db,"caller.py",contracts.index(self.db))[0]["state"], "inferred")

    def test_index_off_by_one(self):
        unit = self.index_wrapper(upper="length")
        self.assertEqual(unit["boundaries"][0]["status"], "proved")
        self.assertEqual(contracts.state(unit), "refuted")
        bad = [c for c in unit["clauses"] if (c.get("evidence") or {}).get("status") == "refuted"]
        self.assertEqual(len(bad), 2)
        self.assertIn("idx=", bad[0]["evidence"]["note"])

    def test_index_shift(self):
        unit = self.index_wrapper(value="idx + 1")
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertTrue(any("result == idx" in c["text"] and c["evidence"]["status"] == "refuted"
                            for c in unit["clauses"]))

    def test_no_guess_on_unrelated_name(self):
        unit = self.index_wrapper(fn="offset")
        self.assertEqual(contracts.state(unit), "unspecified")

    def test_index_new_assumption_keeps_unreachable_rule_for_review(self):
        unit = self.index_wrapper(requirement="idx >= 0")
        rule = next(c for c in unit["clauses"] if "or result == 0" in c["text"])
        self.assertEqual(rule["evidence"]["status"], "review_required")
        self.assertIn("Any return value", rule["evidence"]["note"])
        self.assertEqual(contracts.state(unit), "review")

    def test_equivalent_explicit_index_rule(self):
        self.index_wrapper(fn="offset")
        self.path.write_text(self.path.read_text().replace("offset", "clip_index").replace("last < 0", "length == 0"))
        contracts.refresh(self.db, "caller.py")
        r = contracts.specify(self.db, "caller.py", "clip_index", requires=["length >= 0"],
            ensures=["length == 0 or (0 <= result and result <= length - 1)"])
        clauses = r["contract"]["clauses"]
        self.assertEqual(len(clauses), 5)
        self.assertEqual(clauses[1]["origin"], "agent")

    def test_operational_rules(self):
        self.index_wrapper()
        for effect, raises in [("No side effects.", "No exceptions for integer inputs."),
                ("no mutation of arguments, no state written, no I/O", "nothing for any integer length and idx")]:
            r = contracts.specify(self.db, "caller.py", "clamp_index", effects=[effect], raises=[raises])
            checked = [c for c in r["contract"]["clauses"] if c["kind"] in ("effects", "raises")]
            self.assertTrue(all(c["evidence"] == "proved by z3-compose" for c in checked))
        headline = contracts.headline(contracts.load(self.db, "caller.py"))
        self.assertIn("proved 4 return rules", headline)
        self.assertIn("side effects and exceptions", headline)
        self.path.write_text(self.path.read_text().replace("last = length", "print(idx)\n    last = length"))
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(contracts.state(c["units"]["clamp_index"]), "stale")
        self.assertNotIn("side effects and exceptions", contracts.headline(c))

    def test_operational_rules_reject_unmodelled_claims(self):
        self.index_wrapper()
        r = contracts.specify(self.db, "caller.py", "clamp_index",
            effects=["No side effects except logging."], raises=["No exceptions for float inputs."])
        self.assertEqual([cl["evidence"] for cl in r["contract"]["clauses"][-2:]],
                         ["unchecked", "unchecked"])

    def test_rebound_min_drops_body_proofs(self):
        self.index_wrapper()
        dep = self.root / "bounds.py"
        dep.write_text("def min(x, y): print(x)\n" + dep.read_text())
        contracts.refresh(self.db, "bounds.py")
        r = contracts.specify(self.db, "caller.py", "clamp_index", effects=["No side effects."])
        self.assertEqual(r["contract"]["clauses"][-1]["evidence"], "unchecked")
        self.assertFalse(any(c["evidence"] == "proved by z3-compose" for c in r["contract"]["clauses"]))

    def test_exception_claim_outside_assumptions(self):
        self.index_wrapper()
        self.path.write_text(self.path.read_text().replace("last < 0", "length == 0"))
        r = contracts.specify(self.db, "caller.py", "clamp_index", raises=["Never raises."])
        self.assertEqual(r["contract"]["boundaries"][0]["status"], "proved")
        self.assertEqual(r["contract"]["clauses"][-1]["evidence"], "unchecked")

    def test_explicit_caller_raise_is_not_total(self):
        self.index_wrapper()
        self.path.write_text(self.path.read_text().replace("return -9", "raise ValueError()"))
        r = contracts.specify(self.db, "caller.py", "clamp_index", raises=["No exceptions."])
        self.assertEqual(r["contract"]["clauses"][-1]["evidence"], "unchecked")

    def fresh_index(self, guard="lower > upper", prelude=""):
        (self.root / "bounds.py").write_text(prelude + "def clamp(x, lower, upper):\n"
            f"    if {guard}: raise ValueError()\n    return min(max(x, lower), upper)\n")
        self.path.write_text("from bounds import clamp as clip\ndef clip_index(idx: int, length: int):\n"
                             "    if length <= 0: return -1\n    return clip(idx, 0, length - 1)\n")
        return contracts.refresh(self.db, "caller.py", write=False, idx={})[0]["units"]["clip_index"]

    def test_fresh_index_without_dependency_contract(self):
        sentinel = self.root / "imported"
        unit = self.fresh_index("upper < lower", f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        self.assertFalse(sentinel.exists())
        self.assertEqual(contracts.state(unit), "checked")
        self.assertEqual(len(unit["clauses"]), 4)
        self.assertEqual(unit["boundaries"][0]["status"], "proved")
        self.assertIn("derived", unit["boundaries"][0]["origin"])
        self.assertIsNone(contracts.load(self.db, "bounds.py"))
        self.assertIsNone(contracts.load(self.db, "caller.py"))

    def test_guard_detection_rejects_bad_comparison(self):
        self.assertEqual(contracts.state(self.fresh_index("lower >= upper")), "unspecified")

    def test_fresh_index_rechecks_saved_dependency(self):
        self.fresh_index()
        contracts.refresh(self.db, "bounds.py")
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(contracts.state(c["units"]["clip_index"]), "checked")
        dep = self.root / "bounds.py"
        dep.write_text(dep.read_text().replace("lower > upper", "lower >= upper"))
        c, _ = contracts.refresh(self.db, "caller.py")
        self.assertEqual(contracts.state(c["units"]["clip_index"]), "stale")

    def test_fresh_index_respects_explicit_contract(self):
        self.fresh_index()
        contracts.refresh(self.db, "bounds.py")
        contracts.specify(self.db, "bounds.py", "clamp", requires=["lower < upper"])
        c, _ = contracts.refresh(self.db, "caller.py")
        boundary = c["units"]["clip_index"]["boundaries"][0]
        self.assertEqual(boundary["status"], "refuted")
        self.assertEqual(boundary["requirement"], "lower < upper")

    def test_unreviewed_dependency(self):
        dep = contracts.load(self.db, "limits.py")
        fn = dep["units"]["accept"]
        contracts.attach(fn, fn["clauses"][-1], "tests_passed", "fixture")
        contracts.store(self.db, dep)
        self.check_call("return accept(1)")
        c = contracts.load(self.db, "caller.py")
        use = contracts.view(c)["units"]["send"]["uses"][0]
        self.assertNotIn("may_rely_on", use)
        self.assertEqual(use["tests_passed"], ["returns input"])
        (self.root / "limits.py").write_text("def accept(size: int): return -size\n")
        c, _ = contracts.refresh(self.db, "caller.py", write=False)
        use = contracts.view(c)["units"]["send"]["uses"][0]
        self.assertEqual(use["state"], "stale")
        self.assertNotIn("may_rely_on", use)

    def test_stronger_evidence(self):
        self.check_call("return accept(1)")
        contracts.specify(self.db, "caller.py", "send", ensures=["returns number"])
        c = contracts.load(self.db, "caller.py")
        unit = c["units"]["send"]
        clause = unit["clauses"][0]
        contracts.attach(unit, clause, "proved", "solver", "explicit integers")
        contracts.attach(unit, clause, "review_required", "search", "Not confirmed.", preserve=True)
        row = contracts.view(c)["units"]["send"]["clauses"][0]
        self.assertEqual(row["evidence"], "proved by solver")
        self.assertIn("review_required by search", row["additional_evidence"])
        contracts.attach(unit, clause, "refuted", "other", "n=-1", preserve=True)
        contracts.attach(unit, clause, "tests_passed", "examples", preserve=True)
        self.assertEqual(contracts.state(unit), "refuted")
        row = contracts.view(c)["units"]["send"]["clauses"][0]
        self.assertIn("n=-1", row["note"])
        self.assertIn("tests_passed by examples", row["additional_evidence"])
        unit["fingerprint"] = "edited"
        self.assertNotIn("additional_evidence", contracts.view(c)["units"]["send"]["clauses"][0])

    def test_unknown(self):
        for body in ["return accept(n * n)", "if n >= 0: return 1\n    if n < 0: return 0\n    return accept(n)",
                     "return accept(other=n)", "n = 0\n    return accept(n)"]:
            self.assertEqual(self.check_call(body)["status"], "review")
        (self.root/"limits.py").write_text("def accept(size: int): return size + 1\n")
        self.assertEqual(self.check_call("return accept(3)")["status"], "review")
