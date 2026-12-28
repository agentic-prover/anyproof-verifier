"""PropEr as an AnyProof method: Erlang functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import proper

SOURCE = """-module(unit).
-export([clamp/3, wrong_max/2, late/1, fact/1, tuple/1, byte/1, big/1, first/1, total/1, declined/1, never/1]).

% requires: Lo =< Hi
% ensures: result >= Lo and result <= Hi
-spec clamp(integer(), integer(), integer()) -> integer().
clamp(X, Lo, Hi) -> max(Lo, min(X, Hi)).

% ensures: result >= A and result >= B
-spec wrong_max(integer(), integer()) -> integer().
wrong_max(A, B) when A > B -> A;
wrong_max(A, _B) -> A.

% ensures: result == X
-spec late(integer()) -> integer().
late(X) when X > 4711 -> X + 1;
late(X) -> X.

% requires: N >= 0 and N < 60
% ensures: result >= 1
-spec fact(non_neg_integer()) -> pos_integer().
fact(0) -> 1;
fact(N) -> N * fact(N - 1).

% ensures: result.x == X
-spec tuple(integer()) -> {integer(), integer()}.
tuple(X) -> {X, X}.

% ensures: result <= 255
-spec byte(byte()) -> integer().
byte(X) -> X + 1.

% ensures: result == X
-spec big(integer()) -> integer().
big(X) -> trunc(float(X)).

% ensures: result == Xs[0]
-spec first([integer()]) -> integer().
first(Xs) -> hd(Xs).

% ensures: result == total(Xs)
-spec total([integer()]) -> integer().
total(Xs) -> lists:sum(Xs).

% ensures: result == X
-spec declined(integer()) -> integer().
declined(X) -> throw({no, X}).

% requires: X > 5 and X < 5
% ensures: result == X
-spec never(integer()) -> integer().
never(X) -> X.
""".replace("=< Hi\n% ens", "<= Hi\n% ens")

OUTSIDE = """-module(unit).
-export([f/1]).
% ensures: result == X
-spec f(integer()) -> integer().
f(X) -> file:write_file("x", "y"), X.
"""

RETYPED = """-module(unit).
-export([f/1]).
-type byte() :: 1000..2000.
% ensures: result > 500
-spec f(byte()) -> integer().
f(X) -> X.
"""


def check(text, tool, name):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
            fh.write(text)
        report = project.check_file(d, name, fresh=True, backend=tool)
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(proper.BACKEND.detect(), "PropEr is not installed")
class PropErTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE, "proper", "unit.erl")

    def test_a_correct_function_is_tested(self):
        for name in ("clamp", "fact"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "proper")
            self.assertIn("not a proof", f["reason"])
        self.assertGreaterEqual(self.got["clamp"]["backend"]["examples"], 100)

    def failing(self, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        spec = project.source_specs(SOURCE, "erlang")[name]
        got = proper.BACKEND.check(SOURCE, "erlang", name, spec, {})
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(proper.BACKEND.plug, SOURCE, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_wrong_branch_is_found_and_shrunk(self):
        x = self.failing("wrong_max")
        self.assertLess(x["A"], x["B"])

    def test_a_literal_and_large_values_are_tried(self):
        self.assertGreater(self.failing("late")["X"], 4711)
        x = self.failing("big")["X"]
        self.assertNotEqual(int(float(x)), x)

    def test_the_ends_of_a_range_are_tried(self):
        self.assertEqual(self.failing("byte"), {"X": 255})

    def test_a_runtime_error_is_a_failure(self):
        self.assertEqual(self.failing("first"), {"Xs": []})

    def test_a_failure_only_the_tool_finds_is_confirmed(self):
        f = self.got["big"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("counterexample_confirmed", "proper"), f)

    def test_what_cannot_be_stated_or_run_is_not_a_pass(self):
        for name in ("tuple", "total", "declined", "never"):
            self.assertIn(self.got[name]["status"], ("unsupported", "inconclusive"), self.got[name])
        for text in (OUTSIDE, RETYPED):
            f = check(text, "proper", "unit.erl")["f"]
            self.assertIn(f["status"], ("unsupported", "inconclusive"), f)


if __name__ == "__main__":
    unittest.main()
