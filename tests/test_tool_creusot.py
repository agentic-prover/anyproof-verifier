"""Creusot as a plug-in: a proof only when why3find proved every goal of the function as written, and
only of the contract as written. Every function here is one traced execution leaves open (it uses
`as`, a path such as i64::MIN, or a parameter type the tracer does not take).

A goal that is not provable costs Creusot's provers about 15 s each at their normal limits. The tests
that go through project.check_file use the normal limits; the others lower them (`-H 1`), which can
only lose proofs. For that reason every expected refusal of an unprovable function is also one that
was seen at the normal limits when the adapter was written."""
import os
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project, testing
from ap.engine.toolplugins import creusot

SOURCE = """
// ensures: forall(k, 0, v.len(), result >= v[k])
fn vmax(v: &Vec<i64>) -> i64 {
    let mut m: i64 = i64::MIN;
    let mut i: usize = 0;
    // invariant: i <= v.len() && forall(k, 0, i, m >= v[k])
    while i < v.len() {
        if v[i] > m { m = v[i]; }
        i += 1;
    }
    m
}

// ensures: result == x + y
fn add_free(x: i32, y: i32) -> i32 {
    let s: i32 = x + y;
    s as i32
}

// ensures: result == x + y && x + y + 1 > result
fn add_wide(x: i64, y: i64) -> i128 {
    x as i128 + y as i128
}

// requires: y != 0
// ensures: result == x // y
fn quot(x: u32, y: u32) -> u64 {
    (x / y) as u64
}

// requires: x > 5 && x < 3
// ensures: result == 77
fn never(x: i32) -> i64 {
    x as i64
}

// requires: i < a.len() && a[i] < 100
// ensures: a[i] == old(a[i]) + 1
// ensures: forall(k, 0, a.len(), k == i || a[k] == old(a[k]))
fn bump(a: &mut Vec<i32>, i: usize) {
    a[i] = a[i] + 1;
}

fn widen(x: u8, y: u8) -> u16 {
    x as u16 + y as u16
}
"""

# Rust that Creusot itself must not prove, whatever the adapter does: the claim rests on these
MUST_FAIL = """extern crate creusot_std;
use creusot_std::prelude::*;
pub fn add(x: i32, y: i32) -> i32 { x + y }
pub fn sub(x: usize, y: usize) -> usize { x - y }
pub fn mul(x: u64, y: u64) -> u64 { x * y }
pub fn neg(x: i32) -> i32 { -x }
pub fn shl(x: u32, y: u32) -> u32 { x << y }
pub fn shr(x: u32, y: u32) -> u32 { x >> y }
#[requires(y@ != 0)] pub fn div(x: i32, y: i32) -> i32 { x / y }
#[requires(y@ != 0)] pub fn rem(x: i32, y: i32) -> i32 { x % y }
pub fn divz(x: u32, y: u32) -> u32 { x / y }
pub fn idx(a: &[u8], i: usize) -> u8 { a[i] }
pub fn vidx(a: &mut Vec<u8>, i: usize) { a[i] = 0; }
pub fn stop(x: i32) -> i32 { if x > 0 { panic!("no") } x }
#[ensures(result@ == x@)] pub fn cast(x: i64) -> i32 { x as i32 }
"""

POSITIVE = ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")
INSTALLED = creusot.BACKEND.detect()


def quick():
    return mock.patch.object(creusot.BACKEND, "effort", ("-H", "1"))


@unittest.skipUnless(INSTALLED, "Creusot (with its provers) is not installed")
class CreusotTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        Path(cls.dir.name, "unit.rs").write_text(SOURCE)
        with mock.patch.dict(testing.RUNNERS):
            testing.RUNNERS.pop("rust", None)        # what Creusot answers, without the Rust test runner
            cls.report = project.check_file(cls.dir.name, "unit.rs", fresh=True, backend="creusot")
        cls.f = {x["name"]: x for x in cls.report["functions"]}

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "creusot")
        self.assertEqual(f["backend"]["method"], "deductive")
        self.assertIn(f["engine_status"], ("unsupported", "inconclusive"))
        return f

    def open(self, name, *words):
        f = self.f[name]
        self.assertNotIn(f["status"], POSITIVE, (name, f.get("reason")))
        self.assertEqual(f["backend"]["tool"], "creusot", name)
        self.assertEqual(f["backend"]["status"], "inconclusive", name)
        for w in words:
            self.assertIn(w, f["backend"]["reason"], name)

    def test_correct_functions_are_proved(self):
        self.assertIsNone(self.report.get("backend_error"))
        f = self.proved("vmax")
        self.assertIn("ermination of the loops is not claimed", f["reason"])
        self.assertIn("forall<k: Int>", f["backend"]["translated_contract"]["ensures"][0])
        self.proved("add_wide")
        f = self.proved("bump")
        self.assertIn("(^a)@[i@]@", f["backend"]["translated_contract"]["ensures"][0])
        self.assertIn("(*a)@[i@]@", f["backend"]["translated_contract"]["ensures"][0])

    def test_overflow_and_contradiction(self):
        self.open("add_free", "in_bounds", "not a counterexample")          # i32::MAX + 1
        self.open("never", "no input meets the requires clauses")

    def test_contract_that_cannot_be_stated_is_not_checked(self):
        f = self.f["quot"]
        self.assertNotIn(f["status"], POSITIVE)
        self.assertNotEqual((f.get("backend") or {}).get("tool"), "creusot")

    def test_no_contract_means_no_failure_only(self):
        self.assertNotIn("ensures", self.proved("widen")["backend"]["claim"])


@unittest.skipUnless(INSTALLED, "Creusot (with its provers) is not installed")
class CreusotAnswers(unittest.TestCase):
    def ask(self, text, spec, name="f"):
        with quick():
            return creusot.BACKEND.check(text, "rust", name, spec, {})

    def said(self, text, spec, status, *words):
        got = self.ask(text, spec)
        self.assertIsNotNone(got, (text, spec))
        self.assertEqual(got["status"], status, (text, spec, got["reason"]))
        for w in words:
            self.assertIn(w, got["reason"])
        return got

    def test_creusot_checks_what_is_claimed(self):
        b = creusot.BACKEND
        at = b.layout()
        with tempfile.TemporaryDirectory() as d:
            env = b.environment(at, d)
            files, code, errors = b.translate(at, d, env, MUST_FAIL, 60)
            self.assertEqual((code, errors), (0, []))
            names = [r.split("fn ")[1].split("(")[0] for r in MUST_FAIL.split("\n") if "pub fn" in r]
            self.assertEqual(sorted(files), sorted(names))
            code, out = b.call([at["find"], "prove", "-j", "4", "-H", "0", "-t", "0.3", "--no-cache", "--no-autodetect",
                                "--no-autoload", "coma"], d, env, 100)
        self.assertNotEqual(code, 0)
        for n in names:
            self.assertRegex(out, r'/%s\.coma", line \d+, characters \d+-\d+: proof failed' % n)

    def test_wrong_functions_are_not_proved(self):
        self.said("fn f(x: i32) -> i64 { x as i64 - 1 }\n", {"ensures": ["result >= x"]}, "inconclusive",
                  "not a counterexample")
        # -7 / 2 is -3 in Rust, and -7 // 2 is -4
        self.said("fn f(x: i32) -> i64 { (x / 2) as i64 }\n", {"ensures": ["result == x // 2"]}, "inconclusive")
        # true only if x + 1 wrapped
        self.said("fn f(x: i64) -> bool { x == i64::MAX }\n", {"ensures": ["result == (x + 1 < x)"]}, "inconclusive")
        # the clause reads a[0] of an empty slice
        self.said("fn f(a: &[u8]) -> u8 { if a.len() > 0 { a[0] } else { 0 } }\n",
                  {"ensures": ["result == a[0] || a.len() == 0"]}, "inconclusive")

    def test_loops(self):
        text = "fn f(n: u32) -> u64 {\n    let mut c: u64 = 0;\n    %s\n    for i in 0..n { c += 2; }\n    c\n}\n"
        spec = {"ensures": ["result == 2 * n"]}
        self.said(text % "// invariant: c == 2 * i", spec, "tool_proved", "1 written invariant")
        self.said(text % "// none written", spec, "inconclusive", "// invariant:")
        # a false invariant is proved, not assumed
        self.said(text % "// invariant: c == 3 * i", {"ensures": ["result == 3 * n"]}, "inconclusive")

    def test_a_nested_loop_and_a_mutable_slice(self):
        text = ("fn f(a: &mut [i32], n: usize) {\n    let mut j: usize = 0;\n"
                "    // invariant: j <= n\n    // invariant: a.len() > 0 && j > 0 ==> a[0] == 0\n    while j < n {\n"
                "        let mut i: usize = 0;\n"
                "        // invariant: i <= a.len() && forall(k, 0, i, a[k] == 0)\n"
                "        while i < a.len() { a[i] = 0; i += 1; }\n        j += 1;\n    }\n}\n")
        self.said(text, {"ensures": ["n > 0 && a.len() > 0 ==> a[0] == 0"]}, "tool_proved", "3 written invariant")

    def test_the_clause_language_means_the_same(self):
        true = ("-7 // 2 == -4 && -7 % 2 == 1", "1 - 2 - 3 == -4", "1 - (2 - 3) == 2", "x // 3 * 3 + x % 3 == x",
                "x > 0 ==> x > 1 ==> x > 1", "abs(x) >= 0 && max(x, 0) - min(x, 0) == abs(x)", "0 <= x < 10 or x < 0 or x >= 10",
                "(1 if x > 0 else 0) >= 0", "x == old(x)", "x * 4294967296 // 4294967296 == x",
                "exists(k, 0, 3, k == 2)", "forall(k, 3, 0, k == 9)", "result == (1 < 2)", "len(a) >= 0",
                "x + 9223372036854775807 + 1 > 9223372036854775807 or x < 0", "all(a[k] == a[k] for k in range(len(a)))")
        text = "fn f(x: i32, a: &[u8]) -> bool { true }\n"
        self.said(text, {"ensures": list(true)}, "tool_proved")
        for false in ("-7 // 2 == -3", "-7 % 2 == -1"):
            self.said(text, {"ensures": [false]}, "inconclusive")

    def test_requires_that_cannot_be_met(self):
        # through a quantifier, and through the range of the type
        self.said("fn f(a: &[i32]) -> i64 { 0 }\n", {"requires": ["forall(k, 0, len(a), a[k] == 0)", "len(a) > 3 && a[2] == 1"],
                                                     "ensures": ["result == 77"]}, "inconclusive", "no input meets")
        self.said("fn f(x: u8) -> i64 { 0 }\n", {"requires": ["x > 300"], "ensures": ["result == 77"]}, "inconclusive",
                  "no input meets")

    def test_only_the_function_asked_about_counts(self):
        # Creusot is silent about a trusted function: no file for it, and nothing to fail
        made = dict(creusot.generate("fn f(x: i32) -> i64 { x as i64 }\n", "f", {"ensures": ["result == 77"]}))
        made["program"] = made["program"].replace("pub fn f", "#[trusted] pub fn f") + "pub fn g() { }\n"
        with mock.patch.object(creusot, "generate", return_value=made):
            self.said("", {}, "inconclusive", "did not translate exactly the function")

    def test_what_does_not_compile_is_not_proved(self):
        self.said("fn f(x: i32) -> i64 { x }\n", {"ensures": ["result == x"]}, "inconclusive", "line 1: mismatched types")
        self.said("const N: i64 = 3;\nfn f(x: i32) -> i64 { N }\n", {"ensures": ["result == 3"]}, "inconclusive", "line 2")

    def test_a_time_limit_is_not_a_proof(self):
        start = time.time()
        got = creusot.BACKEND.check("fn f(x: i32) -> i32 { x + 1 }\n", "rust", "f", {"ensures": ["result > x"]}, {"timeout": 1})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("timed out", got["reason"])
        self.assertLess(time.time() - start, 20)

    def test_the_callers_variables_change_nothing(self):
        with mock.patch.dict(os.environ, {"CREUSOT_ARGS": "{}", "WHY3CONFIG": "/nonexistent", "RUSTFLAGS": "-Awarnings",
                                          "CREUSOT_DATA_HOME": "/nonexistent", "OUTPUT_DIR": "/nonexistent"}):
            self.said("fn f(x: i32) -> i64 { x as i64 + 1 }\n", {"ensures": ["result == x + 1"]}, "tool_proved")


@unittest.skipUnless(INSTALLED, "Creusot (with its provers) is not installed")
class CreusotRefusals(unittest.TestCase):
    def none(self, text, spec=None):
        self.assertIsNone(creusot.BACKEND.check(text, "rust", "f", spec or {"ensures": ["result >= 0"]}, {}), (text, spec))

    def test_foreign_constructs_are_refused(self):
        for body in ("helper(x) as i64", "proof_assert!(x@ > 0); x as i64", "assert!(x > 0); x as i64", "panic!()",
                     "unsafe { x as i64 }", "loop { }", "let r = &x; *r as i64", "x.abs() as i64", "x as f64 as i64",
                     "#[trusted] fn g() -> i64 { 7 } g()", "let produced = 1; produced", "let resolve = 1; resolve"):
            self.none("fn f(x: i32) -> i64 { %s }\n" % body)
        for head in ("#[trusted]\nfn f(x: i32) -> i64", "#[logic]\nfn f(x: i32) -> i64", "#[ensures(true)]\nfn f(x: i32) -> i64",
                     "#[check(ghost)]\nfn f(x: i32) -> i64", "unsafe fn f(x: i32) -> i64", "fn f<T>(x: i32) -> i64",
                     "fn f(mut (x, y): (i32, i32)) -> i64", "fn f(x: f64) -> i64", "fn f(x: Int) -> i64", "fn f(x: i32) -> Option<i64>"):
            self.none(head + " { 0 }\n")
        # the same names with another meaning in the user's file
        for item in ("type i32 = i64;", "struct Vec<T>(T);", "use std::num::Wrapping as i32;", "use other::*;", "use other::Vec;",
                     "mod m { pub type i32 = i64; } use m::*;", "macro_rules! m { ($n:ident) => { type $n = i64; } } m!(i32);"):
            self.none(item + "\nfn f(x: i32) -> i64 { 0 }\n")
        self.none("mod m { fn f(x: i32) -> i64 { 0 } }\n")

    def test_clauses_that_are_not_stated(self):
        text = "fn f(x: i32, a: &[i32]) -> i64 { 0 }\n"
        for clause in ("result == x // y", "result == x // -2", "result == x / 2", "result == x // 0", "result == x ** 2",
                       "result == helper(x)", "result == a[0:1]", "a", "x", "result == x << 1", "old(result) == 0", "x@ == 0",
                       "all(v > 0 for v in a)", "result == sum(a)", "result == 1.5", "forall(x, 0, 3, x >= 0)",
                       "forall(result, 0, 3, result >= 0)", "forall(k, 0, 3, forall(k, 0, 2, a[k] == 0))"):
            self.none(text, {"ensures": [clause]})
        self.none(text, {"requires": ["old(x) > 0"]})
        self.none(text, {"requires": ["result > 0"]})
        self.none(text, {"ensures": ["result >= 0"], "raises": {"panic": "x < 0"}})

    def test_source_is_carried_over_unchanged(self):
        text = ("fn f(x : i32,\n     n: u32) -> i64 // note\n{\n    let mut i: u32 = 0; // {\n    // invariant: i <= n\n"
                "    while i < n { i += 1; }\n    x as i64\n}\n")
        made = creusot.generate(text, "f", {"requires": ["x > 0"], "ensures": ["result == x"]})
        self.assertEqual(made["program"].count("#[invariant((i@ <= n@))] "), 1)
        self.assertIn(text, made["program"].replace("#[invariant((i@ <= n@))] ", ""))
        self.assertNotIn("trusted", made["program"])


if __name__ == "__main__":
    unittest.main()
