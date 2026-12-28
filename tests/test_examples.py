import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, daily, examples, planner, review
from ap.core import Project
from ap.frontends import adapters


class ExampleTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        self.repo = root/"repo"
        self.repo.mkdir()
        self.db = Project(self.repo, adapters())
        self.file = self.repo/"metrics.py"
        self.tests = self.repo/"tests/test_metrics.py"
        self.tests.parent.mkdir()
        self.file.write_text("def measure(x: int): return 3 * x - 7\n")
        self.tests.write_text("from metrics import measure as m\n"
            "def test_measure():\n    assert m(-2) == -13\n    assert -7 == m(0)\n    assert m(3) == 2\n")
        env = patch.dict(os.environ, ANYPROOF_HOME=str(root/"cache"))
        env.start()
        self.addCleanup(env.stop)

    def unit(self):
        return contracts.refresh(self.db, self.file)[0]["units"]["measure"]

    def fire(self, kind):
        return automatic.handle(self.db, dict(hook_event_name=kind, cwd=str(self.repo),
                                               tool_name="Bash", session_id="example"))

    def test_example_proof_and_confirmation(self):
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        cl = unit["clauses"][0]
        self.assertEqual(cl["text"], "result == x * 3 - 7")
        self.assertEqual(cl["evidence"]["tool"], "z3-examples")
        self.assertEqual(daily.inspect_units(self.db,"metrics.py",{})[0]["state"], "inferred")
        self.assertEqual(planner.run(self.db, "metrics.py", "measure")["status"], "proved")
        daily.confirm(self.db, "metrics.py", "measure", cl["text"])
        self.tests.unlink()
        self.assertEqual(contracts.state(self.unit()), "checked")
        self.file.write_text("def measure(x: int): return x * 3 - 8\n")
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_unconfirmed_examples_removed(self):
        self.unit()
        self.tests.unlink()
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_relative_inference(self):
        self.file.write_text("def measure(x: int, /, *, limit: int = 5): return x if x < limit else limit\n")
        self.tests.write_text("from metrics import measure as m\ndef test_sizes():\n"
            "    assert m(0) == 0\n    assert m(4) == 4\n    assert m(5) == 5\n"
            "    assert m(2, limit=2) == 2\n    assert m(3, limit=2) == 2\n    assert m(10) == 5\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        rule = unit["clauses"][0]
        self.assertEqual(rule["origin"], examples.ORIGIN)
        self.assertEqual(rule["text"], "result == (x if x <= limit else limit)")
        plan = planner.plan(self.db, self.file, "measure")
        self.assertEqual(plan["assurance"]["certificate"], "checked")
        # An equivalent expression using an unsupported independent guard cannot
        # silently revive the previous independently checked inference.
        original = self.file.read_text()
        self.file.write_text(original.replace("return x if", "return x if x == 0 and False else x if"))
        self.assertEqual(contracts.state(self.unit()), "stale")
        self.file.write_text(original.replace("return x if", "return (x if x < limit else limit) if x == 99 else x if"))
        self.assertEqual(contracts.state(self.unit()), "stale")
        self.file.write_text(original)
        self.unit()
        daily.confirm(self.db, self.file.name, "measure", rule["text"])
        self.tests.unlink()
        self.file.write_text("def measure(x: int, /, *, limit: int = 5): return x if x <= limit + 1 else limit\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        n, limit = unit["clauses"][0]["evidence"]["witness"]["inputs"]
        self.assertEqual(n, limit + 1)

    def test_relative_limits(self):
        def learn(rows):
            return examples.fit_relative([((x,y), z, "test") for x,y,z in rows], ["x","y"])
        rows = [(0,3,0), (1,2,0), (3,3,0), (4,4,0), (5,4,1), (7,4,3)]
        self.assertEqual(learn(rows), "(0 if x <= y else x - y)")
        self.assertEqual(learn(list(reversed(rows))), learn(rows))
        self.assertIsNone(learn(rows + [(5,4,7)]))
        self.assertIsNone(learn([(n,5,min(n,5)) for n in range(10)]))
        self.assertIsNone(learn(rows[:4]))
        self.assertIsNone(learn([(0,3,0),(1,3,0),(3,3,0),(4,4,0),(6,4,2),(7,4,3)]))

    def test_relative_builtin(self):
        for op in (min, max):
            self.file.write_text(f"def measure(x: int, y: int): return {op.__name__}(y, x)\n")
            self.tests.write_text("from metrics import measure as m\ndef test_sizes():\n" +
                "".join(f"    assert m({x},{y}) == {op(x,y)}\n"
                        for x,y in [(0,3),(1,2),(3,3),(9,9),(4,3),(8,3)]))
            plan = planner.plan(self.db, self.file, "measure")
            self.assertEqual(plan["assurance"]["certificate"], "checked")
            self.assertEqual(plan["claim_source"], "inferred")
            self.assertEqual(plan["claim"], "result == (x if x <= y else y)" if op is min
                             else "result == (y if x <= y else x)")

    def test_relative_solver_error(self):
        self.file.write_text("def measure(x: int, y: int): return 0 if x == y else (x if x < y else y)\n")
        self.tests.write_text("from metrics import measure as m\ndef test_sizes():\n" +
            "".join(f"    assert m({x},{y}) == {min(x,y)}\n"
                    for x,y in [(0,3),(1,2),(0,0),(4,3),(5,4),(8,3)]))
        self.assertEqual(contracts.state(self.unit()), "unspecified")
        with patch.object(examples.z3.Solver, "check", return_value=examples.z3.unsat):
            with self.assertRaisesRegex(ValueError, "threshold"):
                planner.plan(self.db, self.file, "measure")

    def test_threshold_inference(self):
        self.file.write_text("def measure(x: int): return x - 1 if x > 0 else 0\n")
        self.table('@pt.mark.parametrize("x,expected", [(5,4),(0,0),(1,0),(2,1),(9,8)])')
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        rule = unit["clauses"][0]
        self.assertEqual(rule["text"], "result == (0 if x <= 1 else x - 1)")
        self.assertEqual(rule["origin"], examples.ORIGIN)
        self.assertEqual(daily.inspect_units(self.db, "metrics.py", {})[0]["state"], "inferred")
        plan = planner.plan(self.db, self.file, "measure")
        self.assertEqual(plan["assurance"]["certificate"], "checked")
        self.assertEqual(plan["assurance"]["end_to_end"], "not established")
        self.tests.unlink()
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_threshold_declaration(self):
        self.file.write_text("def measure(x: int): return x - 3 if x >= 4 else 0\n")
        self.table('@pt.mark.parametrize("x,expected", [(0,0),(1,0),(2,0),(3,0),(4,1),(6,3)])')
        self.unit()
        contracts.specify(self.db, self.file, "measure", requires=["x is an exact built-in integer"])
        self.assertEqual(contracts.state(self.unit()), "checked")
        claim = "result == (x - 2 if x >= 4 else 0)"
        plan = planner.plan(self.db, self.file, "measure", claim)
        self.assertEqual(plan["status"], "refuted")
        self.assertGreaterEqual(plan["witness"]["inputs"][0], 4)
        contracts.specify(self.db, self.file, "measure", requires=["x is an exact built-in integer below four"])
        self.assertEqual(planner.plan(self.db, self.file, "measure", claim)["status"], "review_required")
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_threshold_limits(self):
        def learn(rows):
            return examples.fit_threshold([((n,), v, "test") for n, v in rows], ["x"])
        self.assertEqual(learn([(-2, 5), (-1, 3), (0, 1), (1, 7), (2, 7)]),
                         "(-x * 2 + 1 if x <= 0 else 7)")
        self.assertEqual(learn([(-3, 0), (-1, 0), (0, 1), (1, 1), (3, 1)]),
                         "(0 if x <= -1 else 1)")
        for rows in [[(0,0), (1,0), (2,1), (3,1), (3,1)],
                     [(0,0), (1,0), (5,1), (6,1), (7,1)],
                     [(0,0), (1,0), (2,1), (3,1), (4,1), (4,2)],
                     [(0,0), (2,1), (3,3), (4,3), (5,3)],
                     [(0,0), (1,1), (2,2), (3,3), (4,4)]]:
            self.assertIsNone(learn(rows))
        self.table('@pt.mark.parametrize("x,expected", [(0,0),(1,0),(2,1),(5,4),(9,8)])')
        self.file.write_text("def measure(x: int): return 0 if x <= 1 else (0 if x == 99 else x - 1)\n")
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_threshold_solver_error(self):
        self.table('@pt.mark.parametrize("x,expected", [(0,0),(1,0),(2,1),(5,4),(9,8)])')
        self.file.write_text("def measure(x: int): return 0 if x <= 1 else (0 if x == 99 else x - 1)\n")
        with patch.object(examples.z3.Solver, "check", return_value=examples.z3.unsat):
            with self.assertRaisesRegex(ValueError, "threshold"):
                planner.plan(self.db, self.file, "measure")

    def test_threshold_mutation(self):
        self.file.write_text("def measure(x: int): return x if x <= 3 else 3\n")
        self.table('@pt.mark.parametrize("x,expected", [(0,0),(2,2),(3,3),(4,3),(6,3)])')
        rule = self.unit()["clauses"][0]
        daily.confirm(self.db, self.file.name, "measure", rule["text"])
        self.tests.unlink()
        self.file.write_text("def measure(x: int): return x if x <= 4 else 3\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertEqual(unit["clauses"][0]["evidence"]["witness"]["inputs"], [4])

    def capacity(self, body="size-used if size > used else 0", extra=(), rules=None):
        self.file.write_text(f"def measure(used: int, size: int): return {body}\n")
        pairs = [(0,3,3), (0,5,5), (2,2,0), (3,6,3), *extra]
        self.tests.write_text("from metrics import measure as m\ndef test_slots():\n" +
                              "".join(f"    assert m({x},{y}) == {v}\n" for x,y,v in pairs))
        self.unit()
        contracts.specify(self.db, self.file, "measure",
                          requires=rules or ["0 <= used <= size", "size > 0"])
        return self.unit()

    def test_scoped_inference(self):
        unit = self.capacity(extra=[(6,3,0)])
        self.assertEqual(contracts.state(unit), "checked")
        rule = unit["clauses"][-1]
        self.assertEqual(rule["origin"], examples.ORIGIN)
        self.assertEqual(rule["text"], "result == -used + size")
        self.assertIn("4 distinct inputs", rule["evidence"]["note"])
        self.assertEqual(daily.inspect_units(self.db, "metrics.py", {})[0]["state"], "inferred")
        for _ in range(2):
            plan = planner.plan(self.db, self.file, "measure")
            self.assertEqual(plan["claim_source"], "inferred")
            self.assertEqual(plan["assumptions"], ["0 <= used <= size", "size > 0"])
            self.assertEqual(plan["assurance"]["certificate"], "checked")
            self.assertEqual(len(self.unit()["clauses"]), 3)
        self.tests.unlink()
        self.assertEqual(contracts.state(self.unit()), "stale")
        self.assertIsNone(planner.inferred_plan(self.db, "metrics.py", "measure", ""))

    def test_scoped_unseen_regression(self):
        self.capacity()
        # The observed examples still pass. The new branch drops the last slot.
        original = self.file.read_text()
        self.file.write_text(original.replace("> used", "> used + 1"))
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        plan = planner.plan(self.db, self.file, "measure")
        self.assertEqual((plan["status"], plan["claim_source"]), ("refuted", "inferred"))
        self.assertIn("Review the intended behavior", plan["steps"][0]["reason"])
        used, size = plan["witness"]["inputs"]
        self.assertTrue(0 <= used < size and size-used == 1)
        self.assertEqual((plan["witness"]["actual"], plan["witness"]["expected"]), (0,1))
        self.file.write_text(original)
        self.assertEqual(contracts.state(self.unit()), "checked")

    def test_unproved_candidate_never_added(self):
        unit = self.capacity("size-used if size > used+1 else 0")
        self.assertEqual([cl["kind"] for cl in unit["clauses"]], ["requires","requires"])
        self.assertEqual(unit["next"], 3)

    def test_scoped_inference_needs_replay(self):
        with patch.object(examples, "scoped_proof", return_value="unsupported"):
            unit = self.capacity()
            self.assertEqual(len(unit["clauses"]), 2)
            self.assertEqual(unit["next"], 3)
        self.assertEqual(contracts.state(self.unit()), "checked")

    def test_scoped_inference_needs_complete_examples(self):
        unit = self.capacity(extra=[(0,1,42)])
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertFalse(any(c["kind"] == "ensures" for c in unit["clauses"]))

    def test_scoped_threshold_with_confirmed_intent(self):
        self.file.write_text("def measure(x: int): return 0 if x <= 1 else (0 if x > 20 else x - 1)\n")
        self.table('@pt.mark.parametrize("x,expected", [(0,0),(1,0),(2,1),(5,4),(9,8)])')
        self.unit()
        contracts.specify(self.db, self.file, "measure", requires=["0 <= x <= 20"])
        rule = self.unit()["clauses"][-1]
        self.assertEqual(rule["origin"], examples.ORIGIN)
        self.assertEqual(rule["text"], "result == (0 if x <= 1 else x - 1)")
        daily.confirm(self.db, self.file.name, "measure", rule["text"])
        self.tests.unlink()
        plan = planner.plan(self.db, self.file, "measure")
        self.assertEqual((plan["status"], plan["claim_source"]), ("proved", "contract"))
        self.file.write_text(self.file.read_text().replace("> 20", ">= 20"))
        self.assertEqual(contracts.state(self.unit()), "refuted")
        self.assertEqual(planner.plan(self.db, self.file, "measure")["witness"]["inputs"], [20])

    def test_scoped_inference_changed_scope(self):
        rule = self.capacity()["clauses"][-1]["text"]
        daily.confirm(self.db, self.file, "measure", rule)
        self.tests.unlink()
        contracts.specify(self.db, self.file, "measure", requires=["size < 100"])
        plan = planner.plan(self.db, self.file, "measure")
        self.assertEqual(plan["status"], "review_required")
        self.assertEqual(plan["assurance"]["certificate"], "checked")
        self.assertIn("size < 100", plan["confirmation_changes"][0]["reason"])

    def test_scoped_unknown_membership_prevents_inference(self):
        self.capacity(extra=[(2,8,6)])
        original = examples.z3.Solver.check
        def unknown_last(solver, *args):
            if len(args) == 2 and all(examples.z3.is_eq(a) for a in args):
                if any(examples.z3.is_int_value(x) and x.as_long() == 8 for x in args[1].children()):
                    return examples.z3.unknown
            return original(solver, *args)
        with patch.object(examples.z3.Solver, "check", unknown_last):
            unit = self.unit()
            self.assertIn("Could not decide", unit["example_review"])
            self.assertEqual(contracts.state(unit), "stale")

    def test_no_extrapolation(self):
        self.file.write_text("def measure(x: int): return 3*x-7 if x < 8 else 10\n")
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_requested_conflict(self):
        self.tests.write_text(self.tests.read_text().replace("m(3) == 2", "m(3) == 10"))
        for claim in ("result == 3*x - 7", "type(result) is int"):
            result = planner.run(self.db, self.file, "measure", claim)
            self.assertEqual(result["status"], "review_required")
            plan = result["plan"]
            self.assertEqual(plan["claim"], claim)
            self.assertEqual(plan["inferred_results"][0]["status"], "proved")
            self.assertEqual(plan["assurance"]["certificate"], "checked")
            self.assertIn("tests/test_metrics.py:5", result["attempts"][0]["obligation"])
            self.assertIn("returns 2", plan["example_conflict"])
        self.unit()
        contracts.specify(self.db, self.file, "measure", requires=["x is an integer"])
        prose = planner.plan(self.db, self.file, "measure", claim)
        self.assertEqual(prose["status"], "review_required")
        self.assertIn("returns 2", prose["example_conflict"])
        unsupported = planner.plan(self.db, self.file, "measure", "result >= arg0")
        self.assertEqual(unsupported["status"], "review_required")
        self.assertIn("unchecked", unsupported["steps"][0]["reason"])
        self.assertFalse(unsupported["assurance"])
        bad = planner.run(self.db, self.file, "measure", "result == 3*x - 6")
        self.assertEqual(bad["status"], "refuted")
        self.assertIn("example_conflict", bad["plan"])
        self.tests.write_text(self.tests.read_text().replace("m(3) == 10", "m(3) == 2"))
        self.assertEqual(planner.run(self.db, self.file, "measure", claim)["status"], "proved")

    def test_witness_respects_domain(self):
        self.tests.unlink()
        self.unit()
        contracts.specify(self.db, self.file, "measure", requires=["x == 7"])
        plan = planner.plan(self.db, self.file, "measure", "result == 3 * arg0")
        self.assertEqual(plan["status"], "refuted")
        self.assertIn("measure(7) expected 21, got 14", plan["steps"][0]["reason"])
        for claim in ("result == x * 2", "result == (14 if x == 7 else 0)"):
            scoped = planner.plan(self.db, self.file, "measure", claim)
            self.assertEqual(scoped["status"], "proved")
            self.assertIn("input requirements", scoped["steps"][0]["reason"])
            self.assertEqual(scoped["assumptions"], ["x == 7"])
            self.assertEqual(scoped["assurance"]["certificate"], "checked")
            self.assertIn("satisfying", scoped["assurance"]["source_domain"])
        contracts.specify(self.db, self.file, "measure", requires=["x is a valid quantity"])
        unknown = planner.plan(self.db, self.file, "measure", "result == x * 5")
        self.assertEqual(unknown["status"], "review_required")
        self.assertNotIn("measure(", unknown["steps"][0]["reason"])

    def test_many_examples_keep_early_conflict(self):
        self.tests.write_text(self.tests.read_text().replace("m(3) == 2", "m(3) == 10") +
                              "    assert m(0) == -7\n" * 90)
        self.assertIn("returns 2", self.unit()["example_conflict"])
        plan = planner.plan(self.db, self.file, "measure", "result == 3*x - 7")
        self.assertEqual(plan["status"], "review_required")

    def test_nonexecuting_conflict(self):
        marker = self.repo/"called"
        self.tests.write_text(f"from pathlib import Path\nPath({str(marker)!r}).touch()\n" +
                              self.tests.read_text().replace("m(3) == 2", "m(3) == 10"))
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertIn("tests/test_metrics.py:7", unit["example_conflict"])
        self.assertIn("returns 2", unit["example_conflict"])
        self.assertEqual(planner.run(self.db,"metrics.py","measure")["status"], "refuted")
        self.assertFalse(marker.exists())

    def test_non_unique_and_multivariate(self):
        self.file.write_text("def measure(x: int, y: int): return x * 4 - y + 5\n")
        self.tests.write_text("from metrics import measure\ndef test_measure():\n" +
            "".join(f"    assert measure({x}, {x}) == {3*x+5}\n" for x in range(4)))
        self.assertEqual(contracts.state(self.unit()), "unspecified")
        self.tests.write_text(self.tests.read_text()+"    assert measure(0, 2) == 3\n")
        unit = self.unit()
        self.assertEqual(unit["clauses"][0]["text"], "result == x * 4 - y + 5")
        self.assertEqual(contracts.state(unit), "checked")

    def test_untrusted_or_ambiguous_inputs(self):
        text = self.tests.read_text()
        for prefix in ("m = other\n", "from other import m\n", "from other import *\n"):
            self.tests.write_text(prefix+text)
            self.assertEqual(contracts.state(self.unit()), "unspecified")
        self.tests.write_text(text.replace("from metrics", "from other"))
        self.assertEqual(contracts.state(self.unit()), "unspecified")
        self.tests.unlink()
        self.tests.symlink_to(self.file)
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_doctest_and_constant(self):
        self.tests.unlink()
        self.file.write_text('SCALE = -2\ndef measure(x: int):\n'
            '    """Convert.\n    >>> measure(1)\n    -2\n    >>> measure(0)\n    0\n'
            '    >>> measure(-2)\n    4\n    """\n    return x * SCALE\n')
        self.assertEqual(contracts.state(self.unit()), "checked")
        self.file.write_text(self.file.read_text()+"SCALE = 2\n")
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_bounded_power_examples(self):
        with self.tests.open("a") as f:
            f.write("    assert m(-10 ** 18) == -3000000000000000007\n"
                    "    assert m(2 ** 999999999) == 10\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        note = unit["clauses"][0]["evidence"]["note"]
        self.assertIn("4 distinct inputs", note)
        self.assertIn("tests/test_metrics.py", note)

    def table(self, decorator, params="x, expected", body="assert m(x) == expected"):
        self.tests.write_text("from metrics import measure as m\nimport pytest as pt\n"
                              + decorator + f"\ndef test_values({params}):\n    {body}\n")

    def test_parameterized_alias_and_named_rows(self):
        self.table('@pt.mark.parametrize(("expected", "x"), [(-7, 0), '
                   'pt.param(-4, 1, id="one"), (2, 3)])')
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        self.assertEqual(unit["clauses"][0]["text"], "result == x * 3 - 7")
        self.assertEqual(planner.run(self.db, "metrics.py", "measure")["status"], "proved")

    def test_local_result_examples(self):
        table = '@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)])'
        for equality in ("expected == actual", "actual == expected"):
            self.table(table, body=f"actual = m(x)\n    assert {equality}\n    assert type(actual) is int")
            unit = self.unit()
            self.assertEqual(contracts.state(unit), "checked")
            self.assertEqual(unit["clauses"][0]["text"], "result == x * 3 - 7")
        self.table(table.replace("(1,-4)", "(1,4)"), body="actual = m(x)\n    assert actual == expected")
        self.assertIn("row 2", self.unit()["example_conflict"])
        for body in ("actual = m(x)\n    actual = 0", "expected = m(x)", "actual = m(actual)",
                     "actual = m(x) + 1", "actual = m(x)\n    assert (actual := 1)"):
            self.table(table, body=body + "\n    assert actual == expected")
            self.assertEqual(examples.collect(self.db, "metrics.py"), {}, body)

    def test_static_positional_plan(self):
        self.tests.unlink()
        self.file.write_text("def measure(d: int, h: int, m: int): return (d * 24 + h) * 60 + m\n")
        for claim, status in [("result == arg0 * 1440 + arg1 * 60 + arg2", "proved"),
                              ("result == 60 * h + 1440 * d + m", "proved"),
                              ("result == arg0 * 1440 + arg1 * 61 + arg2", "refuted")]:
            plan = planner.plan(self.db, "metrics.py", "measure", claim)
            self.assertFalse(plan["requires_execution"])
            self.assertEqual(plan["status"], status)
            self.assertEqual(plan["claim"], claim)
            self.assertEqual(plan["claim_source"], "requested")
        self.assertIn("expected", plan["inferred_results"][0]["note"])
        for claim in ("result == arg0 * arg1", "result == arg0 * 1440 + h * 60 + m",
                      "result == arg0 * 1440 + arg1 * 60 + arg3"):
            self.assertIsNone(planner.inferred_plan(self.db, "metrics.py", "measure", claim))
        self.file.write_text("def measure(arg1: int, arg0: int): return arg1 * 3\n")
        self.assertIsNone(planner.inferred_plan(self.db, "metrics.py", "measure", "result == arg1 * 3"))

    def test_parameter_mismatch_location(self):
        self.table('@pt.mark.parametrize(argnames="x,expected", argvalues=[\n'
                   '    (0,-7),\n    (1, 4),\n    (2,-1),\n])')
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertIn("tests/test_metrics.py:5 (row 2)", unit["example_conflict"])
        self.assertIn("returns -4", unit["example_conflict"])
        self.assertEqual(planner.run(self.db, "metrics.py", "measure")["status"], "refuted")

    def test_skip_dynamic_tables(self):
        for decorator in [
            '@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)], indirect=True)',
            '@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1),pt.param(3,5,marks=pt.mark.xfail)])',
            '@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1),(3,compute())])',
            '@pt.mark.parametrize("x,x", [(0,-7),(1,-4),(2,-1)])',
            '@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)])\n@pt.mark.skip',
            '@fake.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)])',
        ]:
            self.table(decorator)
            self.assertEqual(contracts.state(self.unit()), "unspecified", decorator)
        self.table('@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)])',
                   body="x += 1\n    assert m(x) == expected")
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_no_duplicate_equivalent_formula(self):
        original = self.tests.read_text()
        self.tests.unlink()
        contracts.refresh(self.db, self.file)
        contracts.specify(self.db, self.file, "measure", ensures=["result == 3 * x - 7"])
        self.tests.write_text(original)
        unit = self.unit()
        self.assertEqual(len(unit["clauses"]), 1)
        self.assertEqual(unit["clauses"][0]["origin"], "agent")
        self.assertEqual(contracts.state(unit), "checked")

    def test_integer_body_effects_without_ambiguous_prose(self):
        self.unit()
        r = contracts.specify(self.db, self.file, "measure", effects=[
            "No mutation or I/O", "pure: no mutation, state write or I/O", "Pure except caching"],
            raises=["No exceptions for integer inputs", "None for integer inputs", "None except overflow"])
        verdict = {c["text"]: c["evidence"] for c in r["contract"]["clauses"]}
        self.assertEqual(verdict["No mutation or I/O"], "proved by integer-body")
        self.assertEqual(verdict["pure: no mutation, state write or I/O"], "proved by integer-body")
        self.assertEqual(verdict["No exceptions for integer inputs"], "proved by integer-body")
        self.assertEqual(verdict["None for integer inputs"], "proved by integer-body")
        self.assertEqual(verdict["None except overflow"], "unchecked")
        self.assertEqual(verdict["Pure except caching"], "unchecked")
        for expr in ("x // x", "log(x)", "x if x else fail()"):
            self.file.write_text("def measure(x: int): return " + expr + "\n")
            self.assertEqual(contracts.state(self.unit()), "stale")

    def test_unknown_is_not_proof(self):
        with patch.object(examples.z3.Solver, "check", return_value=examples.z3.unknown):
            self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_direct_test_refresh_without_hooks(self):
        self.unit()
        automatic.settle(self.db, "metrics.py")
        path = "tests/test_metrics.py"
        original = self.tests.read_text()
        self.tests.write_text(original.replace("m(3) == 2", "m(3) == 10"))
        contracts.refresh(self.db, path)
        automatic.settle(self.db, path)
        item = automatic.work(self.db)["items"][0]
        self.assertTrue(item["attention"])
        self.assertIn("expects measure", item["details"][0])
        self.assertNotIn("Inspected 3 distinct", str(item))
        self.assertFalse(any(k.startswith("examples:") for k in item["evidence"]))
        self.tests.write_text(original)
        contracts.refresh(self.db, path)
        automatic.settle(self.db, path)
        item = automatic.work(self.db)["items"][0]
        self.assertFalse(item["attention"])
        self.assertEqual(len(item["example_messages"]), 1)
        self.assertIn("Inspected 3 distinct", item["example_messages"][0])

    def test_test_only_change(self):
        for args in [("init","-q"), ("add","metrics.py","tests"),
                     ("-c","user.name=Test","-c","user.email=test@example.invalid","commit","-qm","base")]:
            subprocess.run(["git",*args],cwd=self.repo,check=True)
        self.unit()
        self.fire("SessionStart")
        self.tests.write_text(self.tests.read_text().replace("m(3) == 2", "m(3) == 10"))
        self.fire("PostToolUse")
        rows = {r["path"]:r for r in automatic.work(self.db)["items"]}
        self.assertTrue(rows["metrics.py"]["attention"])
        self.assertIn("expects measure", rows["metrics.py"]["details"][0])
        with patch.object(Path, "cwd", return_value=self.repo):
            self.assertEqual(review.review()[0]["state"], "refuted")

    def documented(self, cases, body="x * 2"):
        self.tests.unlink(missing_ok=True)
        self.file.write_text('def measure(x: int):\n    """Examples.\n' +
                             "".join(f"    >>> {call}\n    {want}\n" for call, want in cases) +
                             '    """\n    return ' + body + '\n')
        return self.unit()

    def test_noncanonical_output_cannot_supply_inference(self):
        for want in ("2 ** 3", "0x8", "8 # ok", "+8", "8 ", "8_0"):
            unit = self.documented([("measure(1)", "2"), ("measure(2)", "4"), ("measure(4)", want)])
            self.assertEqual(unit["clauses"], [], want)
            self.assertEqual(unit["docstring_check"]["unchecked"], 1)
            self.assertEqual(unit["docstring_check"]["matched"], 2)

    def test_static_docstring_coverage(self):
        cases = [("measure(1)", "2"), ("measure(2)", "4"), ("measure(3)", "6"),
                 ("measure(4) # doctest: +SKIP", "999"), ("measure(2)", "4"),
                 ("measure(5)", "2 ** 3"), ("open('sentinel', 'w')", "0")]
        unit = self.documented(cases)
        self.assertEqual(contracts.state(unit), "checked")
        doc = unit["docstring_check"]
        self.assertEqual((doc["total"], doc["matched"], doc["mismatched"], doc["unchecked"]), (7, 4, 0, 3))
        self.assertFalse((self.repo/"sentinel").exists())
        self.assertEqual(planner.plan(self.db, self.file, "measure")["docstring_check"], doc)
        row = daily.review(self.db, ["metrics.py"])[0]
        self.assertEqual(row["docstring_check"], doc)
        self.assertIn("3 unchecked", str(row))
        self.assertIn("no code executed", contracts.headline(contracts.load(self.db, "metrics.py")))

    def test_setup_and_limits(self):
        unit = self.documented([("measure = lambda x: x", ""), ("measure(3)", "3")])
        self.assertNotIn("example_conflict", unit)
        self.assertEqual(unit["docstring_check"]["unchecked"], 2)
        unit = self.documented([("measure(4)", "8")] * 41)
        self.assertEqual(unit["docstring_check"]["matched"], 40)
        self.assertEqual(unit["docstring_check"]["unchecked"], 1)
        unit = self.documented([("measure(4)", "8")], "unknown(x)")
        self.assertEqual(unit["docstring_check"]["unchecked"], 1)

    def test_multiple_doc_mismatches(self):
        unit = self.documented([("measure(1)", "2"), ("measure(2)", "5"), ("measure(3)", "7")])
        self.assertEqual(contracts.state(unit), "refuted")
        self.assertIn("docstring:2", unit["example_conflict"])
        self.assertEqual(unit["docstring_check"]["matched"], 1)
        self.assertEqual(unit["docstring_check"]["mismatched"], 2)

    def test_examples_respect_input_conditions(self):
        self.documented([("measure(1)", "2"), ("measure(2)", "4"), ("measure(3)", "6"),
                         ("measure(-1)", "99")])
        contracts.specify(self.db, self.file, "measure", requires=["x >= 0"])
        unit = self.unit()
        self.assertNotIn("example_conflict", unit)
        self.assertEqual(unit["docstring_check"]["unchecked"], 1)
        self.assertEqual(planner.plan(self.db, self.file, "measure")["docstring_check"], unit["docstring_check"])
        contracts.specify(self.db, self.file, "measure", requires=["x is a valid quantity"])
        self.assertEqual(self.unit()["docstring_check"]["unchecked"], 4)
        plan = planner.plan(self.db, self.file, "measure", "result == x * 2")
        self.assertEqual(plan["status"], "review_required")
        self.assertNotIn("example_conflict", plan)
        self.assertIn("input requirement", plan["example_review"])
        self.assertEqual(plan["inferred_results"][0]["status"], "proved")

    def test_uncached_test_change(self):
        self.unit()
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        record = contracts.file_for(self.db, "metrics.py")
        before = record.read_bytes()
        original = self.tests.read_text()
        stamp = self.tests.stat()
        self.tests.write_text(original.replace("m(3) == 2", "m(3) == 5"))
        os.utime(self.tests, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        for cached in (False, True):
            if cached:
                # A settle operation must not bless old evidence with a new test hash.
                automatic.settle(self.db, "metrics.py")
            row = automatic.work(self.db)["items"][0]
            self.assertTrue(row["attention"] and row["stale"])
            self.assertEqual(row["evidence"], {})
            self.assertIn("tests/test_metrics.py", str(row["details"]))
            self.assertNotIn("proved", str(row))
        self.assertEqual(record.read_bytes(), before)
        self.assertEqual(contracts.state(self.unit()), "refuted")
        automatic.settle(self.db, "metrics.py")
        row = automatic.work(self.db)["items"][0]
        self.assertIn("expects measure(3) to return 5", str(row["details"]))

    def test_new_and_removed_candidate(self):
        original = self.tests.read_text()
        self.tests.unlink()
        self.unit()
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        self.tests.write_text(original)
        self.assertEqual(automatic.work(self.db)["attention"], 1)
        self.unit()
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        self.tests.unlink()
        self.assertEqual(automatic.work(self.db)["attention"], 1)
        self.tests.write_text(original)
        self.assertEqual(automatic.work(self.db)["attention"], 0)

    def test_example_race(self):
        self.unit()
        record = contracts.file_for(self.db, "metrics.py")
        before = record.read_bytes()
        original = self.tests.read_text()
        fit = examples.fit

        def edit(points, names):
            self.tests.write_text(original.replace("m(3) == 2", "m(3) == 9"))
            return fit(points, names)

        for operation in (self.unit, lambda: planner.plan(self.db, "metrics.py", "measure")):
            self.tests.write_text(original)
            with patch.object(examples, "fit", side_effect=edit):
                with self.assertRaisesRegex(ValueError, "test_metrics.py"):
                    operation()
            self.assertEqual(record.read_bytes(), before)

    def test_concurrent_confirmation(self):
        unit = self.unit()
        record = contracts.file_for(self.db, "metrics.py")
        before = record.read_bytes()
        original = contracts.refresh

        def edit(*args, **kwargs):
            result = original(*args, **kwargs)
            self.tests.unlink()
            return result

        with patch.object(contracts, "refresh", side_effect=edit):
            with self.assertRaisesRegex(ValueError, "test_metrics.py"):
                daily.confirm(self.db, self.file, "measure", unit["clauses"][0]["text"])
        self.assertEqual(record.read_bytes(), before)

    def test_legacy_and_ineligible_examples(self):
        import json
        self.unit()
        record = contracts.file_for(self.db, "metrics.py")
        c = json.loads(record.read_bytes())
        self.assertEqual(set(c.pop("example_inputs")), {"tests/test_metrics.py"})
        record.write_text(json.dumps(c))
        self.tests.unlink()
        self.assertIn("older contract", str(automatic.work(self.db)))
        self.unit()
        target = self.repo.parent / "untrusted.py"
        target.write_text("raise AssertionError('must never run')")
        self.tests.symlink_to(target)
        self.assertEqual(examples.input_snapshot(self.db, "metrics.py"), {})
        self.tests.unlink()
        self.tests.write_bytes(b"#" * (examples.LIMIT + 1))
        self.assertEqual(examples.input_snapshot(self.db, "metrics.py"), {})

    def test_assertion_report(self):
        self.unit()
        before = contracts.file_for(self.db, "metrics.py").read_bytes()
        self.tests.write_text(self.tests.read_text().replace("m(3) == 2", "m(3) == 5") +
                              "    assert type(m(3)) is int\n")
        rows = daily.review(self.db, ["tests/test_metrics.py"])
        report = rows[0]["assertion_check"]
        self.assertEqual((report["matched"], report["mismatched"], report["unchecked"]), (3, 1, 0))
        self.assertEqual(sum(c["matched"] for c in report["comparisons"] if c.get("kind") != "exact_type"), 2)
        self.assertEqual(report["comparisons"][-1]["kind"], "exact_type")
        conflict = report["comparisons"][2]
        self.assertEqual((conflict["line"], conflict["expected"], conflict["modeled"]), (5, 5, 2))
        self.assertEqual(conflict["target"], "metrics.py:measure")
        self.assertEqual(rows[0]["state"], "refuted")
        self.assertEqual(daily.verdict(rows), 3)
        self.assertEqual(contracts.file_for(self.db, "metrics.py").read_bytes(), before)
        self.assertFalse(contracts.file_for(self.db, "tests/test_metrics.py").exists())
        self.tests.write_text(self.tests.read_text().replace("m(3) == 5", "m(3) == 2"))
        c, _ = contracts.refresh(self.db, self.tests)
        result = contracts.specify(self.db, self.tests, "test_measure", c["sha256"],
                                   ensures=["all expected values are correct"], effects=["no I/O"])
        self.assertEqual(result["contract"]["assertion_check"]["matched"], 4)
        self.assertEqual(result["contract"]["state"], "unchecked")
        self.assertTrue(all(cl["evidence"] == "unchecked" for cl in result["contract"]["clauses"]))
        self.assertNotIn("assertion_check", contracts.file_for(self.db, "tests/test_metrics.py").read_text())
        task = automatic.itemfile(self.db, "tests/test_metrics.py")
        automatic.save(task, dict(path="tests/test_metrics.py", details=[], evidence={}, attention=True))
        automatic.settle(self.db, "tests/test_metrics.py")
        item = next(r for r in automatic.work(self.db)["items"] if r["path"] == "tests/test_metrics.py")
        self.assertEqual(item["assertion_checks"]["test_measure"]["matched"], 4)
        self.assertNotIn("assertion_checks", task.read_text())
        self.file.write_text("def measure(x: int): return x\n")
        row = daily.review(self.db, ["tests/test_metrics.py"])[0]
        self.assertEqual(row["assertion_check"]["mismatched"], 3)

    def test_assertion_table(self):
        self.table('@pt.mark.parametrize("x,expected", [(0,-7),(1,4),(2,-1)])',
                   body="actual = m(x)\n    assert expected == actual\n    assert type(actual) is int")
        report = daily.review(self.db, [self.tests])[0]["assertion_check"]
        self.assertEqual((report["matched"], report["mismatched"], report["unchecked"]), (5, 1, 0))
        types = [c for c in report["comparisons"] if c.get("kind") == "exact_type"]
        self.assertEqual(len(types), 3)
        self.assertTrue(all(c["modeled"] == "int" and c["matched"] for c in types))
        self.assertIn("row 2", report["comparisons"][1]["location"])
        self.assertEqual(report["comparisons"][1]["line"], 6)

    def test_no_assertion_credit_after_setup(self):
        for setup in ("return", "import pytest; pytest.skip()", "m = lambda n: 99"):
            self.tests.write_text("from metrics import measure as m\ndef test_values():\n"
                                  f"    {setup}\n    assert m(1) == 99\n")
            self.assertNotIn("example_conflict", self.unit(), setup)
            row = daily.review(self.db, [self.tests])[0]
            self.assertEqual(row["assertion_check"]["unchecked"], 1)
            self.assertNotIn("refuted", str(row))

    def test_bool_equality_does_not_prove_type(self):
        self.file.write_text("def measure(x: int) -> int: return x > 0\n")
        self.tests.write_text("from metrics import measure as m\ndef test_kind():\n"
                              "    actual = m(1)\n    assert actual == 1\n    assert type(actual) is int\n")
        row = daily.review(self.db, [self.tests])[0]
        self.assertEqual(row["state"], "refuted")
        report = row["assertion_check"]
        self.assertEqual((report["matched"], report["mismatched"], report["unchecked"]), (1, 1, 0))
        self.assertIn("bool", row["reason"])
        self.assertIn("int", row["reason"])
        self.assertIn("type", row["reason"])
        self.assertFalse(contracts.file_for(self.db, "metrics.py").exists())
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_exact_types_per_input(self):
        self.file.write_text("def measure(x: int, /, *, shift: int = 1): return False if x < 0 else x + shift\n")
        self.tests.write_text("from metrics import measure as m\ndef test_kind():\n"
                              "    assert type(m(-1)) is bool\n    assert int is type(m(1, shift=-2))\n"
                              "    assert type(m(x=1)) is int\n    assert type(m(True)) is int\n")
        row = daily.review(self.db, [self.tests])[0]
        report = row["assertion_check"]
        self.assertEqual((report["matched"], report["mismatched"], report["unchecked"]), (2, 0, 2))
        self.assertEqual([c["modeled"] for c in report["comparisons"]], ["bool", "int"])
        self.assertNotEqual(row["state"], "checked")

    def test_no_type_credit_for_unsafe_bindings(self):
        base = "from metrics import measure as m\ndef test_kind():\n    assert type(m(1)) is int\n"
        for prefix in ("type = lambda x: int\n", "from somewhere import int\n",
                       "match 0:\n    case int: pass\n", "from somewhere import *\n"):
            self.tests.write_text(prefix + base)
            self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 1)
        self.tests.write_text(base)
        for body in ("unknown(x)", "True or x", "open('forbidden', 'w')", "x / 2"):
            self.file.write_text(f"def measure(x: int) -> int: return {body}\n")
            self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 1)
        self.file.write_text("def measure(x: int) -> int: return x + 1\n")
        contracts.refresh(self.db, self.file)
        contracts.specify(self.db, self.file, "measure", requires=["x > 1"])
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 1)

    def test_type_only_keeps_value_uninferred(self):
        self.table('@pt.mark.parametrize("x,expected", [(0,-7),(1,-4),(2,-1)])',
                   body="actual = m(x)\n    assert type(actual) is int")
        self.assertEqual(self.unit()["clauses"], [])
        report = daily.review(self.db, [self.tests])[0]["assertion_check"]
        self.assertEqual(report["matched"], 3)
        self.assertTrue(all(c["basis"] == "literal source expression" for c in report["comparisons"]))

    def test_pattern_shadowed_import_has_no_evidence(self):
        self.tests.write_text("from metrics import measure as m\nmatch 1:\n    case m: pass\n"
                              "def test_kind():\n    assert m(1) == 999\n    assert type(m(1)) is int\n")
        self.assertNotIn("example_conflict", self.unit())
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 2)

    def test_hook_type_diagnostic_without_test_contract(self):
        self.file.write_text("def measure(x: int) -> int: return x > 0\n")
        self.fire("SessionStart")
        self.tests.write_text("from metrics import measure as m\ndef test_kind():\n"
                              "    actual = m(1)\n    assert actual == 1\n    assert type(actual) is int\n")
        self.assertIn("modeled type is bool", str(self.fire("PostToolUse")))
        name = "tests/test_metrics.py"
        self.assertIsNone(contracts.load(self.db, name))
        def result():
            return next(r for r in automatic.work(self.db)["items"] if r["path"] == name)
        self.assertEqual(result()["assertion_checks"]["test_kind"]["mismatched"], 1)
        self.assertNotIn("modeled type is bool", automatic.itemfile(self.db, name).read_text())
        self.file.write_text("def measure(x: int) -> int: return 1 if x > 0 else 0\n")
        self.assertEqual(result()["assertion_checks"]["test_kind"]["matched"], 2)
        self.assertNotIn("modeled type is bool", str(result()))

    def test_declared_exact_integer_inputs(self):
        self.file.write_text("def measure(x: int) -> int: return x > 0\n")
        self.table('@pt.mark.parametrize("x,expected", [(-1,0),(0,0),(4,1)])',
                   body="actual = m(x)\n    assert actual == expected\n    assert type(actual) is int")
        self.unit()
        contracts.specify(self.db, self.file, "measure", requires=["type(x) is int"])
        row = daily.review(self.db, [self.tests])[0]
        report = row["assertion_check"]
        self.assertEqual((report["matched"], report["mismatched"], report["unchecked"]), (3, 3, 0))
        self.assertEqual(row["state"], "refuted")
        self.assertTrue(any(cl["kind"] == "call" and "proved" in cl["evidence"] for cl in row["clauses"]))
        self.file.write_text("def measure(x: int) -> int: return 1 if x > 0 else 0\n")
        self.unit()
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["matched"], 6)
        contracts.specify(self.db, self.file, "measure", requires=["type(other) is int"])
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 6)
