"""Dafny: the declaration reader, the printing of comment clauses as native clauses, and the Dafny
verifier as the proof method (toolplugins/dafny.py). The verifier tests are skipped when `dafny`
is not installed."""
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, langtest, project  # noqa: E402
from ap.engine.langplugins import dafny as plug  # noqa: E402
from ap.engine.toolplugins import dafny as tool  # noqa: E402

HAVE = tool.BACKEND.detect() is not None
TIMES = []

SOURCE = '''// a file for the reader
method Abs(x: int) returns (r: int)
  ensures r >= 0
  ensures r == x || r == -x
{
  if x < 0 { r := -x; } else { r := x; }
}

// requires: lo <= hi
// ensures: lo <= result && result <= hi
function Clamp(x: int, lo: int, hi: int): int
{
  if x < lo then lo else if x > hi then hi else x
}

ghost predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

lemma Helper(x: int) ensures x * x >= 0 { }

function Decl(x: nat): nat
  ensures Decl(x) in {1, 2}

module M {
  class C {
    var f: int
    static method Inc(x: int, ghost g: bool) returns (y: int) ensures y == x + 1 { y := x + 1; }
    method Inst() {}
    constructor () { f := 0; }
  }
  module Inner { function Dbl<T>(x: int, a: array<int>, m: map<int, seq<bool>>): (r: int) { 2 * x } }
  trait T { function InTrait(): int }
  method Two(a: int) returns (p: int, q: int) { p, q := a, a; }
}
'''


def check(source, name="unit.dfy"):
    with tempfile.TemporaryDirectory() as d:
        Path(d, name).write_text(source, encoding="utf-8")
        started = time.time()
        rep = project.check_file(d, name, fresh=True, backend="dafny")
        TIMES.append((time.time() - started, len(rep.get("functions", []))))
    return rep, {f["name"]: f for f in rep["functions"]}


def said(f):
    """(status of the Dafny adapter, its reason) for one function of a report."""
    b = f.get("backend") or {}
    return b.get("status"), b.get("reason") or ""


class Reader(unittest.TestCase):
    def test_file_type_is_registered(self):
        from ap.engine import api
        self.assertEqual(api.LANGS.get(".dfy"), "dafny")
        self.assertIn("dafny", langtest.LANGUAGES)
        self.assertIn("dafny", [b.name for b in backends.REGISTRY if "dafny" in b.langs and b.adapter])

    def test_signatures(self):
        fns = {f["name"]: f for f in plug.LANGUAGE.functions(SOURCE)}
        self.assertEqual(sorted(fns), ["Abs", "Clamp", "Decl", "M.C.Inc", "M.Inner.Dbl", "M.Two", "Sorted"])
        self.assertEqual(fns["Abs"]["params"], [("x", "int")])
        self.assertEqual(fns["Abs"]["ret"], "int")
        self.assertEqual(fns["Abs"]["line"], 2)
        self.assertEqual(fns["Clamp"]["params"], [("x", "int"), ("lo", "int"), ("hi", "int")])
        self.assertEqual(fns["Sorted"]["ret"], "bool")
        self.assertEqual(fns["M.C.Inc"]["params"], [("x", "int"), ("g", "bool")])
        self.assertEqual(fns["M.Inner.Dbl"]["params"], [("x", "int"), ("a", "array<int>"), ("m", "map<int, seq<bool>>")])
        self.assertEqual(fns["M.Inner.Dbl"]["ret"], "int")
        self.assertIsNone(fns["M.Two"]["ret"])
        rows = SOURCE.split("\n")
        self.assertTrue(rows[fns["M.C.Inc"]["line"] - 1].strip().startswith("static method Inc"))
        self.assertTrue(rows[fns["Clamp"]["line"] - 1].startswith("function Clamp"))

    def test_bodies_and_native_clauses(self):
        decls = {d["qual"]: d for d in plug.declarations(SOURCE)}
        quiet = plug.blank(SOURCE)
        self.assertEqual(plug.clauses(SOURCE, quiet, decls["Abs"]), {"ensures": ["r >= 0", "r == x || r == -x"]})
        self.assertIsNotNone(decls["Abs"]["body"])
        # a set display after the last clause is not a body
        self.assertIsNone(decls["Decl"]["body"])
        self.assertEqual(plug.clauses(SOURCE, quiet, decls["Decl"]), {"ensures": ["Decl(x) in {1, 2}"]})
        self.assertIsNone(decls["M.T.InTrait"]["body"])
        self.assertEqual(decls["Helper"]["kind"], "lemma")
        self.assertIn("M.C.Inst", decls)
        self.assertEqual(SOURCE[decls["Clamp"]["insert"]], "{")

    def test_declarations_are_not_read_out_of_comments_and_strings(self):
        text = '/* method a() {} */\n// function b(): int { 1 }\n' \
               'method c(s: string) returns (t: string) { t := "method d() { }"; var q := \'{\'; }\n'
        fns = plug.LANGUAGE.functions(text)
        self.assertEqual([f["name"] for f in fns], ["c"])
        self.assertEqual(fns[0]["params"], [("s", "string")])
        self.assertIsNotNone(fns[0]["dafny"]["body"])

    def test_by_method_and_old_function_syntax(self):
        text = "function F(n: nat): nat { n } by method { return n; }\nmethod G() { }\n"
        decls = plug.declarations(text)
        self.assertEqual([d["qual"] for d in decls], ["F", "G"])
        self.assertEqual(text[decls[0]["body"][0]:decls[0]["body"][1]], "{ n }")

    def test_kinds(self):
        k = plug.LANGUAGE.kind
        self.assertEqual([k("int"), k("nat"), k("bool"), k("seq<int>"), k("array<bool>")],
                         ["int", "int", "bool", "list:int", "list:bool"])
        self.assertEqual([k("int32"), k("bv8"), k("real"), k("string"), k("map<int, int>")], [None] * 5)

    def test_contract_comments_are_found_with_the_readers_lines(self):
        specs = project.source_specs(SOURCE, "dafny")
        self.assertEqual(specs, {"Clamp": {"requires": ["lo <= hi"], "ensures": ["lo <= result && result <= hi"]}})

    def test_no_test_runner(self):
        got = langtest.test(plug.LANGUAGE, SOURCE, "Clamp", {"ensures": ["result >= lo"]})
        self.assertIn("no test runner for Dafny", got["skipped"])


class Clauses(unittest.TestCase):
    def setUp(self):
        text = ("method M(a: array<int>, s: seq<int>, n: nat, b: bool, w: bv8) returns (r: int) { r := 0; }\n"
                "function F(x: int, y: int): int { x }\n")
        self.m, self.f = plug.declarations(text)

    def both(self, d, requires=(), ensures=()):
        return plug.LANGUAGE.contract(d, {"requires": list(requires), "ensures": list(ensures)})

    def test_result_lengths_and_quantifiers(self):
        req, ens = self.both(self.m, ["len(a) > 0 and len(s) >= n"], [
            "forall(k, 0, len(a), a[k] <= result)", "all(x >= 0 for x in s) ==> result >= 0",
            "any(s[k] == result for k in range(n))", "b or not b"])
        self.assertEqual(req, ["(((a.Length > 0)) && ((|s| >= n)))"])
        self.assertEqual(ens[0], "(forall k: int :: 0 <= k < a.Length ==> ((a[k] <= r)))")
        self.assertEqual(ens[1], "((forall x :: x in s ==> ((x >= 0))) ==> ((r >= 0)))")
        self.assertEqual(ens[2], "(exists k: int :: 0 <= k < n && ((s[k] == r)))")
        self.assertEqual(ens[3], "(b || (!b))")

    def test_old_and_array_equality_are_about_contents(self):
        _, ens = self.both(self.m, [], ["a[0] == old(a[0]) + 1", "old(a) == a", "len(old(a)) == len(a)"])
        self.assertEqual(ens, ["((a[0] == (old(a[0]) + 1)))", "((old(a[..]) == a[..]))", "((|old(a[..])| == a.Length))"])
        with self.assertRaises(langtest.Unreadable):
            self.both(self.m, ["old(n) == n"])

    def test_a_function_result_is_its_own_application(self):
        _, ens = self.both(self.f, [], ["result == old(x)"])
        self.assertEqual(ens, ["((F(x, y) == x))"])

    def test_floor_division_is_exact_for_every_divisor(self):
        _, ens = self.both(self.f, [], ["result == x // 4", "result == x // y", "result == x % y"])
        self.assertEqual(ens[0], "((F(x, y) == (x / 4)))")
        self.assertEqual(ens[1], "((F(x, y) == (if y > 0 then x / y else (-x) / (-y))))")
        self.assertEqual(ens[2], "((F(x, y) == (if y > 0 then x % y else -((-x) % (-y)))))")
        # the printed forms, evaluated with Euclidean division, are Python's floor division and modulo
        ediv = lambda a, b: (a - a % abs(b)) // b
        emod = lambda a, b: a % abs(b)
        for a in range(-7, 8):
            for b in (-3, -2, -1, 1, 2, 3):
                self.assertEqual(ediv(a, b) if b > 0 else ediv(-a, -b), a // b)
                self.assertEqual(emod(a, b) if b > 0 else -emod(-a, -b), a % b)

    def test_what_is_not_printed(self):
        for clause in ("w > 0", "unknown > 0", "len(n) > 0", "result == 1.5", "a < s", "s[0:1] == s", "b + 1 > 0"):
            with self.assertRaises(langtest.Unreadable, msg=clause):
                self.both(self.m, [], [clause])


NATIVE = '''method Abs(x: int) returns (r: int)
  ensures r >= 0
  ensures r == x || r == -x
{
  if x < 0 { r := -x; } else { r := x; }
}

method Bad(x: int) returns (r: int)
  requires x > 3
  ensures r > x + 1
{
  r := x + 1;
}

function Tri(n: nat): nat
{
  if n == 0 then 0 else n + Tri(n - 1)
}

method Sum(n: nat) returns (s: nat)
  ensures s == Tri(n)
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s == Tri(i)
  {
    i := i + 1;
    s := s + i;
  }
}

method SumNoInv(n: nat) returns (s: nat)
  ensures s == Tri(n)
{
  s := 0;
  var i := 0;
  while i < n
  {
    i := i + 1;
    s := s + i;
  }
}

method Cheat(x: int) returns (r: int)
  ensures r > x
{
  assume x < 0;
  r := 0;
}

method Contra(x: int) returns (r: int)
  requires x > 0 && x < 0
  ensures r == 42
{
  r := 0;
}

module M {
  class C {
    static method Inc(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
  }
}
'''

RESTS = '''lemma {:axiom} Ax(x: int)
  ensures x * x >= 0

method UsesAx(x: int) returns (r: int)
  ensures r >= 0
{
  Ax(x);
  r := x * x;
}

lemma Wrong(x: int)
  ensures x > 0
{ }

method UsesWrong(x: int) returns (r: int)
  ensures r > 0
{
  Wrong(x);
  r := x;
}

function NoBody(x: int): int
  ensures NoBody(x) > x

method UsesNoBody(x: int) returns (r: int)
  ensures r > x
{
  r := NoBody(x);
}

method {:verify false} Skipped(x: int) returns (r: int)
  ensures r > x
{ r := x; }

method UsesSkipped(x: int) returns (r: int)
  ensures r > x
{
  r := Skipped(x);
}

method Expects(x: int) returns (r: int)
  ensures r > 0
{
  expect x > 0;
  r := x;
}

method Forever(x: int) returns (r: int)
  decreases *
  ensures false
{
  while true decreases * { }
}

method Collatz(x: int) returns (steps: nat)
  requires x >= 1
  decreases *
  ensures steps >= 0
{
  var n := x;
  steps := 0;
  while n != 1
    invariant n >= 1
    decreases *
  {
    n := if n % 2 == 0 then n / 2 else 3 * n + 1;
    steps := steps + 1;
  }
}

newtype int32 = x: int | -0x8000_0000 <= x < 0x8000_0000

method Add32(a: int32, b: int32) returns (r: int32)
{
  r := a + b;
}

method Clean(x: int) returns (r: int)
  ensures r == x + 1
{
  r := x + 1;
}
'''

COMMENTS = '''// requires: lo <= hi
// ensures: lo <= result && result <= hi
// ensures: (lo <= x && x <= hi) ==> result == x
function Clamp(x: int, lo: int, hi: int): int
{
  if x < lo then lo else if x > hi then hi else x
}

// ensures: result > x
method Up(x: int) returns (r: int)
  ensures r <= x + 1
{
  r := x + 1;
}

// ensures: result > x + 1
method UpWrong(x: int) returns (r: int)
{
  r := x + 1;
}

// requires: x > 0 and x < 0
// ensures: result == 42
method Never(x: int) returns (r: int)
{
  r := 0;
}

// requires: b != 0
// ensures: result == a // b
method Quot(a: int, b: int) returns (r: int)
{
  r := a / b;
}

// requires: b > 0
// ensures: result == a // b and a % b == a - b * result
method QuotPos(a: int, b: int) returns (r: int)
{
  r := a / b;
}

// requires: len(a) > 0
// ensures: a[0] == old(a[0]) + 1
// ensures: forall(k, 1, len(a), a[k] == old(a[k]))
method Bump(a: array<int>)
  modifies a
{
  a[0] := a[0] + 1;
}

// requires: len(a) > 0
// ensures: forall(k, 0, len(a), a[k] <= result)
// ensures: result in a
method Max(a: array<int>) returns (m: int)
{
  m := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall k :: 0 <= k < i ==> a[k] <= m
    invariant m in a[..]
  {
    if a[i] > m { m := a[i]; }
    i := i + 1;
  }
}

newtype small = x: int | 0 <= x < 100

// ensures: result >= x
method Small(x: small) returns (r: small)
{
  r := x;
}
'''


@unittest.skipUnless(HAVE, "dafny is not installed")
class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rep, cls.fns = check(NATIVE)

    def test_a_correct_method_is_proved_by_dafny(self):
        f = self.fns["Abs"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertEqual(f["backend"]["tool"], "dafny")
        self.assertEqual(f["backend"]["method"], backends.DEDUCTIVE)
        self.assertEqual(f["backend"]["native_contract"], {"ensures": ["r >= 0", "r == x || r == -x"]})
        self.assertIn("nothing assumed", f["reason"])
        self.assertEqual(self.rep["chosen_method"], "dafny")

    def test_a_wrong_method_is_not_proved_and_the_input_violates_its_contract(self):
        f = self.fns["Bad"]
        self.assertEqual(f["status"], "potential_counterexample")
        fail = f["backend"]["failures"][0]
        x = fail["inputs"]["x"]
        self.assertGreater(x, 3)                      # the requires clause holds
        self.assertFalse(x + 1 > x + 1)               # the body returns x + 1, which is not > x + 1
        self.assertIn("postcondition", fail["what"])
        self.assertEqual(fail["line"], 11)

    def test_a_loop_with_its_invariant_is_proved_and_relies_on_the_function(self):
        f = self.fns["Sum"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertEqual(f["backend"]["relies_on"], ["Tri"])

    def test_the_same_loop_without_the_invariant_is_not_proved(self):
        f = self.fns["SumNoInv"]
        status, reason = said(f)
        self.assertEqual(status, "inconclusive")
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIn("postcondition could not be proved", reason)
        self.assertIn("line 35", reason)
        self.assertIn("not a counterexample", reason)

    def test_assume_is_refused_with_the_reason(self):
        f = self.fns["Cheat"]
        status, reason = said(f)
        self.assertEqual(status, "inconclusive")
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIn("assume statement at line 49", reason)

    def test_contradictory_requires_prove_nothing(self):
        f = self.fns["Contra"]
        status, reason = said(f)
        self.assertEqual(status, "inconclusive")
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIn("ensures false", reason)

    def test_the_adapter_answers_the_absurd_query_from_dafny(self):
        # the registry's own check of an empty contract asks for `1 == 0`: provable only where Dafny proves false
        b = tool.BACKEND
        self.assertNotEqual(b.check(NATIVE, "dafny", "Abs", {"ensures": ["1 == 0"]}, {})["status"], "tool_proved")
        self.assertNotEqual(b.check(NATIVE, "dafny", "Contra", {"ensures": ["1 == 0"]}, {})["status"], "tool_proved")

    def test_a_function_without_clauses_says_what_was_proved(self):
        f = self.fns["Tri"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertIn("no clause", f["reason"])

    def test_a_static_method_in_a_module_is_checked_under_its_qualified_name(self):
        self.assertEqual(self.fns["M.C.Inc"]["status"], "tool_proved")

    def test_an_assumption_elsewhere_in_the_file_is_not_about_this_method(self):
        # Cheat's `assume` makes Dafny warn about the file; Abs cannot reach Cheat
        self.assertEqual(self.fns["Abs"]["status"], "tool_proved")


@unittest.skipUnless(HAVE, "dafny is not installed")
class WhatAProofRestsOn(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rep, cls.fns = check(RESTS)

    def not_proved(self, name, *words):
        f = self.fns[name]
        status, reason = said(f)
        self.assertEqual(status, "inconclusive", reason)
        self.assertNotEqual(f["status"], "tool_proved")
        for w in words:
            self.assertIn(w, reason)

    def test_an_axiom_lemma(self):
        self.not_proved("UsesAx", "Ax, which has no body", "{:axiom}")

    def test_a_lemma_whose_proof_fails(self):
        self.not_proved("UsesWrong", "Wrong, which UsesWrong can reach")

    def test_a_function_without_a_body(self):
        self.not_proved("UsesNoBody", "NoBody, which has no body")
        self.not_proved("NoBody", "no body")

    def test_verify_false(self):
        self.not_proved("UsesSkipped", "{:verify false}")
        self.not_proved("Skipped", "{:verify false}")

    def test_expect(self):
        self.not_proved("Expects", "expect statement")

    def test_a_method_that_never_returns_proves_nothing(self):
        self.not_proved("Forever", "ensures false", "no run returns")

    def test_decreases_star_is_stated(self):
        f = self.fns["Collatz"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertIn("termination is not proved", f["reason"])
        self.assertIn("runs that return", f["backend"]["claim"])
        self.assertTrue(f["backend"]["notes"])

    def test_a_bounded_integer_type_is_checked_by_dafny(self):
        self.not_proved("Add32", "newtype constraint")

    def test_a_clean_method_in_the_same_file_is_proved(self):
        self.assertEqual(self.fns["Clean"]["status"], "tool_proved")
        self.assertIn("terminates", self.fns["Clean"]["backend"]["claim"])


@unittest.skipUnless(HAVE, "dafny is not installed")
class CommentClauses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rep, cls.fns = check(COMMENTS)

    def test_comment_clauses_of_a_function_are_proved_as_native_clauses(self):
        f = self.fns["Clamp"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertEqual(f["backend"]["translated_contract"]["requires"], ["((lo <= hi))"])
        self.assertIn("Clamp(x, lo, hi)", f["backend"]["translated_contract"]["ensures"][0])
        self.assertEqual(self.rep["specs"]["Clamp"]["requires"], ["lo <= hi"])

    def test_comment_clauses_are_added_to_the_native_ones(self):
        f = self.fns["Up"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertEqual(f["backend"]["native_contract"], {"ensures": ["r <= x + 1"]})
        self.assertEqual(f["backend"]["translated_contract"]["ensures"], ["((r > x))"])

    def test_a_wrong_comment_clause_is_not_proved(self):
        f = self.fns["UpWrong"]
        self.assertNotEqual(f["status"], "tool_proved")
        b = f["backend"]
        self.assertIn(b["status"], ("potential_counterexample", "inconclusive"))
        if b["status"] == "potential_counterexample":
            self.assertIn("result > x + 1", b["failures"][0]["what"])
            self.assertIn("x", b["failures"][0]["inputs"])

    def test_contradictory_comment_requires_prove_nothing(self):
        f = self.fns["Never"]
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIn("ensures false", said(f)[1])

    def test_floor_division_is_not_dafnys_division_for_a_negative_divisor(self):
        # a / b in Dafny is Euclidean: 7 / -2 == -3, while 7 // -2 == -4
        self.assertNotEqual(self.fns["Quot"]["status"], "tool_proved")
        self.assertEqual(self.fns["QuotPos"]["status"], "tool_proved")

    def test_old_contents_of_an_array(self):
        f = self.fns["Bump"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertIn("old(a[0])", f["backend"]["translated_contract"]["ensures"][0])

    def test_a_loop_over_an_array_with_comment_clauses(self):
        self.assertEqual(self.fns["Max"]["status"], "tool_proved")

    def test_a_clause_over_a_newtype_is_not_stated_so_dafny_is_not_asked(self):
        f = self.fns["Small"]
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIsNone(f.get("backend"))


@unittest.skipUnless(HAVE, "dafny is not installed")
class Refusals(unittest.TestCase):
    def test_a_counterexample_dafny_cannot_confirm_is_not_shown(self):
        # Dafny prints values for this (nonlinear arithmetic it cannot decide); with the parameters
        # fixed to them the method verifies, so they are not a counterexample
        _, fns = check("method P(x: int, y: int, z: int) returns (r: int)\n  requires x > 2 && y > 2 && z > 2\n"
                       "  ensures r != 0\n{\n  r := x * x * x + y * y * y - z * z * z;\n}\n")
        status, reason = said(fns["P"])
        self.assertEqual(status, "inconclusive", reason)
        self.assertIn("postcondition could not be proved", reason)

    def test_files_that_change_what_is_verified(self):
        for lead, word in (('include "other.dfy"\n', "include"), ("method {:only} Q() { }\n", "{:only}")):
            _, fns = check(lead + "method A(x: int) returns (r: int) ensures r == x { r := x; }\n")
            status, reason = said(fns["A"])
            self.assertEqual(status, "inconclusive")
            self.assertIn(word, reason)

    def test_a_file_dafny_cannot_read(self):
        _, fns = check("method A(x: int) returns (r: int) ensures r == x { r := x +; }\n")
        status, reason = said(fns["A"])
        self.assertEqual(status, "inconclusive")
        self.assertIn("could not read or resolve", reason)

    def test_a_raises_clause_is_not_stated(self):
        self.assertIsNone(tool.BACKEND.check(NATIVE, "dafny", "Abs", {"raises": {"E": "x < 0"}}, {}))


def tearDownModule():
    if TIMES:
        total, n = sum(t for t, _ in TIMES), sum(k for _, k in TIMES)
        print("\ndafny: %d declarations in %d files, %.1f s, %.2f s per declaration" % (n, len(TIMES), total, total / max(n, 1)),
              file=sys.stderr)


if __name__ == "__main__":
    unittest.main()
