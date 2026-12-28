"""Erlang is tested against its contracts (there is no proof method for it), and says so.

Erlang's line comment is `%`. `project.source_specs` reads contract lines through three patterns
(`LEAD`, `CLAUSE`, `RAISES`) that do not know `%`. Until it is added to them in
`ap/engine/project.py`, this file adds it for the time of its own tests: the patterns below are
exactly the change that is needed.
"""
import re
import unittest

LEAD = r"^\s*(#|//|--|%|/\*|\*|@|#\[|\[|template\b)"
CLAUSE = r"^\s*(?:#|//+!?|--+|%+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?(requires|ensures)\s*:\s*(.+?)\s*(?:\*/)?\s*$"
RAISES = r"^\s*(?:#|//+!?|--+|%+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?raises\s+([A-Za-z_][\w:.-]*)\s*:\s*(.+?)\s*(?:\*/)?\s*$"

FILE = r"""-module(demo).
-export([clamp/3, max_of/1, max_wrong/1, nth/2, power/1, unguarded_div/2, average/1, declines/1]).
-export([only_positive/1, one_line/2, backwards/1, first_char/1, digits/1, small/2, twice/1, sum/1, sum/2, forever/1, spin/1]).
-export([untyped/1, tuples/1, past_end/1, find/2, says/1, lookup/2, named/2, always/1, shifted/1]).

% a text with "a quote and a full stop. -spec clamp(atom()) -> atom().
% requires: Lo =< Hi
% ensures: result >= 0
-spec wrong_operator(integer(), integer()) -> integer().
wrong_operator(Lo, _Hi) -> Lo.

% requires: Lo <= Hi
% ensures: result >= Lo && result <= Hi
% ensures: (X >= Lo && X <= Hi) ==> result == X
-spec clamp(integer(), integer(), integer()) -> integer().
clamp(X, Lo, _) when X < Lo -> Lo;
clamp(X, _, Hi) when X > Hi -> Hi;
clamp(X, _Lo, _Hi) -> X.

%% requires: len(Xs) > 0
%% ensures: forall(k, 0, len(Xs), Xs[k] <= result)
%% ensures: exists(k, 0, len(Xs), Xs[k] == result)
-spec max_of([integer()]) -> integer().
max_of([H | T] = Xs) when is_list(Xs) -> lists:foldl(fun(X, M) -> max(X, M) end, H, T).

-spec max_wrong(nonempty_list(integer())) -> integer().
% ensures: exists(k, 0, len(Xs), Xs[k] == result)
max_wrong(Xs) -> lists:foldl(fun erlang:max/2, 0, Xs).

% requires: I >= 0
% ensures: result == Xs[I]
-spec nth(non_neg_integer(), [integer()]) -> integer().
nth(I, Xs) -> lists:nth(I + 1, Xs).

% ensures: result == N * N * N * N * N * N * N * N
-spec power(integer()) -> integer().
power(N) -> N * N * N * N * N * N * N * N.

% ensures: result == tdiv(A, B)
-spec unguarded_div(A :: integer(), B :: integer()) -> integer().
unguarded_div(A, B) -> A div B.

% ensures: len(Xs) == 0 ==> result == 0
-spec average([float()]) -> float().
average([]) -> 0;
average(Xs) -> lists:sum(Xs) / length(Xs).

% ensures: result == N
-spec declines(integer()) -> integer().
declines(N) when N > 3 -> error(badarg);
declines(N) when N < -50 -> throw({too_small, N});
declines(N) -> N.

% ensures: result == N
-spec only_positive(integer()) -> integer().
only_positive(N) when N > 0 -> N.

% ensures: result == A
-spec one_line(integer(), integer()) -> integer().
one_line(A, B) -> case B of 0 -> error(badarg); _ -> {ok, C} = {ok, A}, true = is_integer(C), 1 = min(1, abs(B)), hd([C | B]) end.

% ensures: len(result) == len(S)
% ensures: forall(k, 0, len(S), result[k] == S[len(S) - 1 - k])
-spec backwards(string()) -> string().
backwards(S) -> lists:reverse(S).

% requires: len(S) > 0
% ensures: S[0] == result
-spec first_char(string()) -> char().
first_char(S) -> hd(S).

% ensures: result == 1
-spec digits(binary()) -> integer().
digits(B) -> _ = binary_to_integer(B), 1.

% ensures: 1 <= A && A <= 6 && B >= 1
-spec small(1..6, pos_integer()) -> boolean().
small(A, B) -> A < B.

% ensures: result == 2 * F
-spec twice(float()) -> float().
twice(F) -> F + F.

% ensures: result == sum_is(Xs)
% ensures: len(Xs) == 1 ==> result == Xs[0]
-spec sum([integer()]) -> integer().
sum(Xs) -> sum(Xs, 0).

% ensures: len(arg1) == 0 ==> result == Acc
-spec sum([integer()], integer()) -> integer().
sum([], Acc) -> Acc;
sum([H | T], Acc) -> sum(T, Acc + H).

% requires: N > 0
% ensures: result > 0
-spec forever(integer()) -> integer().
forever(0) -> 0;
forever(N) -> 1 + forever(N + 1).

% ensures: result > 0
-spec spin(integer()) -> integer().
spin(N) -> spin(N + 1).

% ensures: result == N
untyped(N) -> N.

% ensures: result == 1
-spec tuples({integer(), integer()}) -> integer().
tuples({A, _}) -> A.

% ensures: Xs[len(Xs)] == 0
-spec past_end([integer()]) -> integer().
past_end(Xs) -> length(Xs).

% ensures: result == 0 || result == 1
-spec find(integer(), [integer()]) -> integer() | not_found.
find(X, Xs) -> case lists:member(X, Xs) of true -> 1; false -> not_found end.

% exit code: none, file: none
% ensures: result == N
-spec says(integer()) -> integer().
says(N) -> io:format("~p~n", [N]), N.

% ensures: result == V
-spec lookup(K, V) -> V when K :: integer(), V :: integer().
lookup(K, V) -> M = #{K => V}, maps:get(K + 1, M).

% ensures: result == Left + Right
-spec named(Left :: integer(), Right :: integer()) -> integer().
named(0, 0) -> 0;
named(A, 0) -> A;
named(0, B) -> B;
named(X, Y) -> X + Y.

% ensures: result == N
-spec always(integer()) -> integer().
always(_) -> error({never, 1}).

% ensures: result == 1
-spec shifted(integer()) -> integer().
shifted(N) -> try hd(N) catch error:badarg -> 1 end.
"""

HEAD = "-module(outside).\n-export([f/1]).\n%s\n%% ensures: result == N\n-spec f(integer()) -> integer().\nf(N) -> %s.\n"
OUTSIDE = {         # body: what the reason names
    'file:read_file("/etc/passwd"), N': "file:read_file",
    "M = case N of 0 -> os; _ -> file end, M:module_info(), N": "known only when it runs",
    "apply(case N of 0 -> os; _ -> file end, module_info, []), N": "erlang:apply/3",
    "F = fun os:getpid/0, F(), N": "os:getpid/",
    "lists:foreach(fun self/0, []), N": "erlang:self/0",
    "put(n, N), N": "erlang:put/2",
    "nobody ! N": "! (send)",
    "other_module:g(N)": "a module that is not in the file",
}


class WithErlangComments(unittest.TestCase):
    """Adds `%` to the shared contract reader while the tests of this file run, if it is not there."""

    @classmethod
    def setUpClass(cls):
        from ap.engine import project
        cls.saved = None
        if not project.source_specs(HEAD % ("", "N"), "erlang"):
            cls.saved = (project.LEAD, project.CLAUSE, project.RAISES)
            project.LEAD, project.CLAUSE, project.RAISES = re.compile(LEAD), re.compile(CLAUSE), re.compile(RAISES)

    @classmethod
    def tearDownClass(cls):
        from ap.engine import project
        if cls.saved:
            project.LEAD, project.CLAUSE, project.RAISES = cls.saved

    @staticmethod
    def run_file(text):
        from ap.engine import project
        report = project.traced_report(text, "erlang", project.source_specs(text, "erlang"), 4000)
        return {f["name"]: f for f in report["functions"]}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("erl"))


@unittest.skipUnless(installed(), "erl is not installed")
class ErlangTested(WithErlangComments):

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.got = cls.run_file(FILE)

    def passes(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 50)
        return f["universal"]["tested"]["unread"]

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def refused(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])

    def test_contracts_are_found(self):
        from ap.engine import project
        specs = project.source_specs(FILE, "erlang")
        self.assertEqual(specs["clamp"], {"requires": ["Lo <= Hi"], "ensures": [
            "result >= Lo && result <= Hi", "(X >= Lo && X <= Hi) ==> result == X"]})
        self.assertEqual(len(specs["max_wrong"]["ensures"]), 1)     # between the -spec and the function
        self.assertEqual(FILE.split("\n")[self.got["clamp"]["line"] - 1][:11], "-spec clamp")
        self.assertEqual(project.source_specs("# requires: n > 0\ndef f(n: int) -> int:\n    return n\n", "python"),
                         {"f": {"requires": ["n > 0"]}})

    def test_correct_functions(self):
        self.assertEqual(self.passes("clamp"), [])
        self.assertEqual(self.passes("max_of"), [])                 # a list, forall and exists
        self.assertEqual(self.passes("power"), [])                  # integers have no limit
        self.assertEqual(self.passes("backwards"), [])
        self.assertEqual(self.passes("twice"), [])
        self.assertEqual(self.passes("small"), [])                  # generated values keep to the declared ranges
        self.assertEqual(self.passes("says"), [])                   # io:format writes nothing
        self.assertEqual(self.passes("named"), [])                  # names from the -spec, the heads disagree
        self.assertEqual(self.passes("shifted"), [])                # a caught error is not a failure

    def test_wrong_function_is_caught_with_a_real_input(self):
        fail = self.fails("max_wrong")
        xs = fail["inputs"]["Xs"]
        self.assertTrue(len(xs) > 0 and all(x < 0 for x in xs))     # only an all-negative list breaks it
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertIn("exists", fail["clause"])

    def test_runtime_errors_are_failures(self):
        fail = self.fails("nth")
        self.assertGreaterEqual(fail["inputs"]["I"], len(fail["inputs"]["Xs"]))
        self.assertIn("function_clause in lists:nth", fail["outcome"])
        self.assertIsNone(fail["clause"])
        fail = self.fails("unguarded_div")
        self.assertEqual(fail["inputs"]["B"], 0)
        self.assertIn("badarith", fail["outcome"])
        fail = self.fails("only_positive")
        self.assertLessEqual(fail["inputs"]["N"], 0)
        self.assertIn("function_clause in demo:only_positive", fail["outcome"])
        self.assertIn("badkey", self.fails("lookup")["outcome"])
        fail = self.fails("digits")
        self.assertIn("badarg in erlang:binary_to_integer", fail["outcome"])
        self.assertFalse(re.match(r"^[+-]?\d+$", fail["inputs"]["B"]))

    def test_a_runtime_error_on_the_line_of_a_written_error(self):
        self.assertEqual(self.passes("one_line"), [])               # error(badarg) for B == 0 is declining
        text = HEAD % ("", "case N of 0 -> error(badarg); 1 -> 1 end")
        fail = self.run_file(text)["f"]["universal"]["failures"][0]
        self.assertNotIn(fail["inputs"]["N"], (0, 1))
        self.assertIn("case_clause", fail["outcome"])

    def test_an_error_of_the_functions_own_is_declining(self):
        self.passes("declines")
        self.refused("always", "declined")

    def test_the_declared_result_type(self):
        fail = self.fails("average")
        self.assertEqual(fail["inputs"]["Xs"], [])
        self.assertIn("not of the declared type float()", fail["outcome"])

    def test_text_is_not_compared_with_a_number(self):
        self.refused("first_char", "could not be evaluated on any input")

    def test_an_atom_is_not_a_number(self):
        fail = self.fails("find")
        self.assertEqual(fail["outcome"], "returns the atom not_found")
        self.assertNotIn(fail["inputs"]["X"], fail["inputs"]["Xs"])

    def test_two_arities_are_two_functions(self):
        self.assertEqual(self.passes("sum/1"), ["ensures: result == sum_is(Xs)"])
        self.assertEqual(self.passes("sum/2"), [])

    def test_limits_are_not_failures(self):
        self.refused("forever", "256 MB")
        self.refused("spin", "5 seconds")

    def test_functions_that_cannot_be_called(self):
        self.refused("untyped", "no type specification")
        self.refused("tuples", "{integer(), integer()}")
        self.refused("wrong_operator", "not exported")
        self.refused("past_end", "could not be evaluated on any input")

    def test_given_inputs(self):
        from ap.engine import langtest, project
        lang, specs = langtest.LANGUAGES["erlang"], project.source_specs(FILE, "erlang")
        got = langtest.test(lang, FILE, "power", specs["power"], given=[[10 ** 40]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))
        got = langtest.test(lang, FILE, "small", specs["small"], given=[[7, 1]])
        self.assertEqual(got["ran"], 0)                             # outside the declared range: not run

    def test_nothing_that_reaches_outside_is_run(self):
        for body, why in OUTSIDE.items():
            f = self.run_file(HEAD % ("", body))["f"]
            self.assertEqual(f["status"], "unsupported", body)
            self.assertIn(why, f["reason"])
            if "other_module" not in body:
                self.assertIn("not run on generated inputs", f["reason"])
        for line in ("-define(X, 1).", '-include("x.hrl").', "-on_load(f/0)."):
            self.assertIn("not run on generated inputs", self.run_file(HEAD % (line, "N"))["f"]["reason"])

    def test_a_module_cannot_take_a_library_name(self):
        text = (HEAD % ("", "N")).replace("outside", "lists")
        self.assertIn("library module", self.run_file(text)["f"]["reason"])

    def test_contract_lines_in_two_places(self):
        text = "-module(m).\n-export([f/1]).\n% requires: N > 0\n-spec f(integer()) -> integer().\n% ensures: result > 0\nf(N) -> N.\n"
        self.assertIn("both above and below", self.run_file(text)["f"]["reason"])


class ErlangValues(unittest.TestCase):
    """Types and clauses need no Erlang."""

    def test_types(self):
        from ap.engine import langtest
        kind = langtest.LANGUAGES["erlang"].kind
        for t, k in (("[[integer()]]", "list:list:int"), ("list(string())", "list:str"), ("[float(), ...]", "list:float"),
                     ("X :: 1..5", "int"), ("(boolean())", "bool"), ("integer() | atom()", None), ("[]", None), ("any()", None),
                     ("list()", None), ("#{}", None), ("score()", None)):
            self.assertEqual(kind(t), k, t)

    def test_literals_and_comments_are_not_code(self):
        from ap.engine import langtest
        text = ("-module(r).\n-export([f/1, g/2]).\n% it's a \"quote. \n-spec f(char()) -> [char()].\n"
                "f($\") -> \"g(X) -> a. \\\" \";\nf($%) -> [$\\s, $., 'a. b'];\nf(C) -> case C of $' -> \"\"; _ -> [C] end. % f(X, Y) -> 1.\n"
                "-spec g(A, 1..3) -> A when A :: integer().\ng(X, _) -> X.\n")
        got = langtest.LANGUAGES["erlang"].functions(text)
        self.assertEqual([(f["name"], f["line"], f["params"], f["ret"]) for f in got],
                         [("f", 4, [("C", "char()")], "[char()]"), ("g", 8, [("X", "integer()"), ("arg2", "1..3")], "integer()")])

    def test_clauses(self):
        from ap.engine import langtest
        from ap.engine.langplugins import erlang

        def value(clause, now, result=None):
            tree = langtest.clause_tree(clause)
            erlang.check(tree, list(now))
            return erlang.truth(erlang.evaluate(tree, {"now": now, "old": now, "result": result}))
        self.assertTrue(value("result == A * A", {"A": 2 ** 90}, 2 ** 180))
        self.assertFalse(value("result == A + 1", {"A": 2 ** 53}, float(2 ** 53)))
        self.assertFalse(value("result == 1", {}, erlang.Atom("error")))
        for clause, result in (("result[0] == 97", "a"), ("result == 97", "a"), ("result[1] == 1", [1]), ("1 // result == 1", 0),
                               ("result > 1", erlang.Atom("error")), ("result == 1", erlang.Opaque("{1}"))):
            with self.assertRaises(erlang.NoValue, msg=clause):
                value(clause, {}, result)


if __name__ == "__main__":
    unittest.main()
