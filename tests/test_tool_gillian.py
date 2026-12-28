"""Gillian: a finder for C. Its "Success!" is never a result about the function."""
import os
import tempfile
import unittest
from unittest import mock

from ap.engine import backends, methods, project
from ap.engine.toolplugins import gillian

FILE = r'''#include <limits.h>

// ensures: result == 0
int magic(int n) { return n == 1234567 * 3 ? 1 : 0; }

// requires: lo <= hi
// ensures: lo <= result && result <= hi
int clamp(int x, int lo, int hi) { return x < lo ? lo : x > hi ? hi : x; }

int absolute(int x) { return x < 0 ? -x : x; }
long long middle(long long a, long long b) { return (a + b) / 2; }
int next(int a) { return a + 1; }
int quotient(int a, int b) { return a / b; }
unsigned wraps(unsigned a) { return a + 1u; }
int masked(int a) { return a ^ 0x55; }
int at(int i) { int t[4] = {1, 2, 3, 4}; return t[i]; }
int triangle(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
int three(int a, int b, int c) { if (a == 5) if (b == 7) if (c == 9) return 1; return 0; }
int endless(int n) { while (n > 5) { if (n < 0) n--; } return n; }
int first(const int *xs, int n) { return n > 0 ? xs[0] : 0; }
double half(double x) { return x / 2; }
'''


def ask(name, requires=(), ensures=(), source=FILE, **options):
    return gillian.BACKEND.check(source, "c", name, {"requires": list(requires), "ensures": list(ensures)}, options)


class Fake(unittest.TestCase):
    """What the adapter makes of an output, without the tool."""

    def said(self, script, name="magic", ensures=("result == 0",)):
        with tempfile.TemporaryDirectory() as d:
            exe = os.path.join(d, "gillian-c2")
            with open(exe, "w", encoding="utf-8") as fh:
                fh.write("#!/bin/sh\n" + script + "\n")
            os.chmod(exe, 0o755)
            with mock.patch.object(gillian.Gillian, "tool", lambda self: exe):
                return ask(name, [], ensures, seconds=5), gillian.BACKEND.detect()

    def test_success_is_never_more_than_nothing_found(self):
        got, found = self.said("echo 'Success!'")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("found nothing; this tool misses some failures, so that is no evidence", got["reason"])
        self.assertIsNone(found)                # it says success about a function that fails: not taken as installed

    def test_a_tool_that_breaks_or_says_nothing(self):
        for script in ("exit 0", "exit 1", "exit 125", "echo 'Success!'; exit 124", "sleep 30"):
            got, found = self.said(script)
            self.assertEqual((got["status"], found), ("inconclusive", None), script)
            self.assertNotIn("found nothing", got["reason"], script)
        with mock.patch.object(gillian.Gillian, "tool", lambda self: None):
            self.assertIsNone(gillian.BACKEND.detect())
            self.assertIsNone(ask("magic", [], ["result == 0"]))

    def test_an_operation_it_does_not_know_is_no_failure(self):
        got, _ = self.said("printf '%s\\n' \"1. Here's a counterexample: [ (#gen__0: 5i) ]\" "
                           "'  FAILURE TERMINATION: Procedure f, Command 0 [unit.c 6:1-3]' "
                           "'  Errors: EFailReached(unhandled, \"Binop::Bitxor\")'; exit 1")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("Binop::Bitxor", got["reason"])

    def test_a_positive_status_is_taken_away_from_every_finder(self):
        for positive in ("tool_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation"):
            with mock.patch.object(gillian.Gillian, "check", lambda *a: {"status": positive, "reason": "fine"}), \
                    mock.patch.object(gillian.Gillian, "detect", lambda self: "fake"), \
                    mock.patch.dict(backends._cache, {"gillian": "fake"}):
                report = {"functions": [{"name": "magic", "status": "inconclusive"}], "specs": {"magic": {"ensures": ["result == 0"]}}}
                backends.assist(FILE, "c", report, "gillian")
                self.assertEqual(report["functions"][0]["status"], "inconclusive")
                self.assertIn("no evidence", report["functions"][0]["backend"]["reason"])
        finders = [b for b in backends.REGISTRY if b.method == backends.FINDER]
        self.assertTrue({"gillian", "spf"} <= {b.name for b in finders})
        for b in finders:                       # the guard is in the way that asks function by function
            self.assertFalse(hasattr(b, "assist_file") or getattr(b, "whole_file", False), b.name)

    def test_level(self):
        self.assertEqual(next(m for m in methods.catalogue("c")[0]["methods"] if m["method"] == "gillian")["level"], "finds")


@unittest.skipUnless(gillian.BACKEND.detect(), "Gillian is not installed")
class GillianTool(unittest.TestCase):
    def failure(self, *args):
        got = ask(*args)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        return got["failures"][0]

    def nothing(self, *args):
        got = ask(*args)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("this tool misses some failures, so that is no evidence", got["reason"])
        return got["reason"]

    def test_through_the_project_also_when_named_by_the_project(self):
        source = FILE[:FILE.index("int absolute")]
        for by_file in (False, True):
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
                    fh.write(source)
                if by_file:
                    with open(os.path.join(d, ".anyproof.json"), "w", encoding="utf-8") as fh:
                        fh.write('{"method": {"c": "gillian"}, "enough": "tested"}')
                r = project.check_file(d, "unit.c", fresh=True, backend="auto" if by_file else "gillian")
            self.assertFalse(r.get("error"))
            got = {f["name"]: f for f in r["functions"]}
            self.assertEqual(got["magic"]["status"], "counterexample_confirmed", got["magic"].get("reason"))
            self.assertNotIn((got["clamp"].get("backend") or {}).get("status"), ("bounded_proof", "bounded_no_violation", "tested_no_violation", "tool_proved"))

    def test_a_reported_input_is_only_a_lead_until_the_real_function_fails(self):
        """The hybrid way: AnyProof's own method left the function open, the tool proposes an input."""
        for clause, status in (("result == 0", "counterexample_confirmed"), ("result == 0 || result == 1", "potential_counterexample")):
            report = {"functions": [{"name": "magic", "status": "inconclusive", "reason": "left open"}]}
            wrong = {"status": "potential_counterexample", "failures": [{"what": "x", "line": None, "inputs": {"n": 3703701},
                                                                         "reason": "reported; not replayed by AnyProof"}]}
            with mock.patch.object(gillian.Gillian, "check", lambda *a: dict(wrong)):
                project.hybrid(FILE, "c", report, "unit.c", {"magic": {"ensures": [clause]}}, "gillian")
            f = report["functions"][0]
            self.assertEqual(f["status"], status, f)
            if status == "potential_counterexample":
                self.assertIn("not reproduced", f["reason"])

    def test_planted_failures_it_finds(self):
        self.assertEqual(self.failure("magic", [], ["result == 0"])["inputs"], {"n": 3703701})
        self.assertIn("ensures clause violated: result == 0", self.failure("magic", [], ["result == 0"])["what"])
        self.assertEqual(self.failure("next", [], ["result == a + 1"])["inputs"], {"a": 2 ** 31 - 1})
        self.assertEqual(self.failure("wraps", [], ["result == a + 1"])["inputs"], {"a": 2 ** 32 - 1})
        i = self.failure("quotient", [], ["result == result"])["inputs"]
        self.assertTrue(i["b"] == 0 or (i["a"], i["b"]) == (-2 ** 31, -1), i)
        self.assertNotIn(self.failure("at", [], ["result > 0"])["inputs"]["i"], range(4))
        self.assertEqual(self.failure("triangle", ["n < 12"], ["result != 45"])["inputs"], {"n": 10})
        self.assertEqual(self.failure("three", [], ["result == 0"])["inputs"], {"a": 5, "b": 7, "c": 9})

    def test_planted_failures_it_misses_are_not_a_pass(self):
        self.nothing("absolute", [], ["result >= 0"])
        self.nothing("middle", ["0 <= a && a <= b"], ["a <= result && result <= b"])
        self.assertIn("does not know", self.nothing("masked", [], ["result != 77"]))

    def test_right_functions_and_empty_contracts_get_no_positive_result(self):
        self.nothing("clamp", ["lo <= hi"], ["lo <= result && result <= hi"])
        self.nothing("magic", ["n > 5", "n < 3"], ["result == 7"])

    def test_a_loop_without_end(self):
        got = gillian.BACKEND.check(FILE, "c", "endless", {"ensures": ["result <= 5"]}, {"seconds": 4})
        self.assertEqual(got["status"], "inconclusive")

    def test_what_is_not_stated_is_not_sent(self):
        self.assertIsNone(ask("first", [], ["result == 0 || n > 0"]))
        self.assertIsNone(ask("half", [], ["result <= x || result > x"]))
        self.assertIsNone(ask("magic", [], ["result == n // n"]))
        self.assertIsNone(ask("magic"))
        self.assertIsNone(gillian.BACKEND.check(FILE, "c", "magic", {"ensures": ["result == 0"], "raises": {"E": "n > 3"}}, {}))
        self.assertIsNone(ask("f", [], ["result == n"], source="int nondet_x(void);\nint f(int n) { return nondet_x(); }\n"))
        got = ask("f", [], ["result == n"], source="#include \"nowhere.h\"\nint f(int n) { return n; }\n")
        self.assertEqual(got["status"], "inconclusive")
        self.assertNotIn("found nothing", got["reason"])


if __name__ == "__main__":
    unittest.main()
