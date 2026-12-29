"""Flux as a plug-in: a proof only when Flux checked the function as written, with strict overflow
checking, and only of a contract its refinement types state exactly. Every function here is one
traced execution leaves open (it uses `as`, a path such as i64::MIN, or a parameter type the
tracer does not take)."""
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project, testing
from ap.engine.toolplugins import flux

SOURCE = """
// requires: x + y <= 2147483647 && x + y >= -2147483648
// ensures: result == x + y
fn add(x: i32, y: i32) -> i32 {
    let s: i32 = x + y;
    s as i32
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

// wrong for every x
// ensures: result >= x
fn dec(x: i32) -> i64 {
    x as i64 - 1
}

// requires: x >= 0
// ensures: result == x // 2 && x - 2 * (x // 2) == x - 2 * result
fn half(x: i32) -> i64 {
    (x / 2) as i64
}

// wrong for odd negative x: Rust rounds toward zero, // rounds down
// ensures: result == x // 2
fn half_any(x: i32) -> i64 {
    (x / 2) as i64
}

// requires: y != 0
// ensures: result == x // y
fn quot(x: u32, y: u32) -> u64 {
    (x / y) as u64
}

// requires: y != 0
// ensures: result == result
fn quot_min(x: i32, y: i32) -> i64 {
    (x / y) as i64
}

// requires: x > 5 && x < 3
// ensures: result == 77
fn never(x: i32) -> i64 {
    x as i64
}

// outside the type of x, so no input meets it
// requires: x > 300
// ensures: result == 77
fn never_u8(x: u8) -> i64 {
    x as i64
}

// ensures: result == 2 * n
fn twice(n: u32) -> u64 {
    let mut c: u64 = 0 as u64;
    let mut i: u32 = 0;
    // invariant: c == 2 * i
    while i < n {
        c += 2;
        i += 1;
    }
    c
}

// the same loop with no invariant written, which Flux does not find
// ensures: result == 2 * n
fn twice_bare(n: u32) -> u64 {
    let mut c: u64 = 0 as u64;
    let mut i: u32 = 0;
    while i < n {
        c += 2;
        i += 1;
    }
    c
}

// a false invariant is a hint that cannot be proved, not an assumption
// ensures: result == 3 * n
fn thrice(n: u32) -> u64 {
    let mut c: u64 = 0 as u64;
    let mut i: u32 = 0;
    // invariant: c == 3 * i
    while i < n {
        c += 2;
        i += 1;
    }
    c
}

// ensures: result <= len(a)
fn positives(a: &[i64]) -> usize {
    let mut c: usize = 0;
    let mut i: usize = 0;
    // invariant: c <= i && i <= len(a)
    while i < a.len() {
        if a[i] > 0 as i64 { c += 1; }
        i += 1;
    }
    c
}

// one step too far
// ensures: result <= len(a)
fn past(a: &[i64]) -> usize {
    let mut c: usize = 0;
    let mut i: usize = 0;
    while i <= a.len() {
        if a[i] > 0 as i64 { c = i; }
        i += 1;
    }
    c
}

// the elements of a slice have no index in Flux's types
// ensures: a.len() > 0 ==> result == a[0]
fn head(a: &[u8]) -> u8 {
    if a.len() > 0 { a[0] } else { 0 }
}

// ensures: result == (x > 3)
fn big(x: i64) -> bool {
    x > 3 as i64
}

// ensures: result == x
fn cut(x: i64) -> i32 {
    x as i32
}

fn widen(x: u8, y: u8) -> u16 {
    x as u16 + y as u16
}

fn narrow(x: u8, y: u8) -> u8 {
    (x + y) as u8
}

// Flux says nothing about the range of y
fn shift(x: u32, y: u32) -> u64 {
    (x << y) as u64
}
"""

POSITIVE = ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")
INSTALLED = flux.BACKEND.detect()


@unittest.skipUnless(INSTALLED, "Flux (with its Rust toolchain) is not installed")
class FluxTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        Path(cls.dir.name, "unit.rs").write_text(SOURCE)
        start = time.time()
        with mock.patch.dict(testing.RUNNERS):
            testing.RUNNERS.pop("rust", None)        # what Flux answers, without the Rust test runner
            cls.report = project.check_file(cls.dir.name, "unit.rs", fresh=True, backend="flux")
        cls.seconds = time.time() - start
        cls.f = {x["name"]: x for x in cls.report["functions"]}

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "flux")
        self.assertEqual(f["backend"]["method"], "deductive")
        self.assertIn(f["engine_status"], ("unsupported", "inconclusive"))
        return f

    def open(self, name, *words):
        """Flux was asked and did not accept it: the function is not reported as checked."""
        f = self.f[name]
        self.assertNotIn(f["status"], POSITIVE, (name, f.get("reason")))
        self.assertEqual(f["backend"]["tool"], "flux", name)
        self.assertEqual(f["backend"]["status"], "inconclusive", name)
        for w in words:
            self.assertIn(w, f["backend"]["reason"], name)
        return f

    def not_asked(self, name):
        f = self.f[name]
        self.assertNotIn(f["status"], POSITIVE, (name, f.get("reason")))
        self.assertNotEqual((f.get("backend") or {}).get("tool"), "flux", name)

    def test_no_engine_fault_and_time(self):
        self.assertIsNone(self.report.get("backend_error"))
        self.assertLess(self.seconds, 90)

    def test_clause_arithmetic_is_mathematical(self):
        f = self.proved("add")
        self.assertIn("(ap_x + ap_y)", f["backend"]["translated_contract"]["requires"][0])
        self.proved("add_wide")
        self.proved("big")

    def test_overflow_is_checked(self):
        self.open("add_free", "line 11", "overflow")        # i32::MAX + 1
        self.open("narrow", "overflow")                     # 255u8 + 1u8
        self.proved("widen")
        self.open("quot_min", "division with overflow")     # i32::MIN / -1

    def test_wrong_function_is_not_proved(self):
        self.assertFalse(0 - 1 >= 0)                        # dec(0) breaks its clause
        self.open("dec", "result >= x", "not a counterexample")
        self.open("cut", "result == x")                     # 2**31 as i32 is negative

    def test_floor_division_is_not_rust_division(self):
        self.proved("half")
        self.assertNotEqual(int(-7 / 2), -7 // 2)
        self.open("half_any", "was not proved")

    def test_requires_no_input_meets(self):
        self.open("never", "no input meets the requires clauses")
        self.open("never_u8", "no input meets the requires clauses")

    def test_loops(self):
        f = self.proved("twice")
        self.assertIn("ermination of the loops is not claimed", f["reason"])
        self.assertIn("only hints", f["reason"])
        self.open("twice_bare", "not a counterexample")
        self.open("thrice", "result == 3 * n")              # thrice(1) is 2
        self.proved("positives")
        self.open("past", "out-of-bounds")

    def test_what_flux_cannot_state_is_not_asked(self):
        for name in ("quot", "shift"):
            self.not_asked(name)
        self.assertNotEqual((self.f["head"].get("backend") or {}).get("tool"), "flux")      # AnyProof's own method proves it

    def test_no_contract_means_no_failure_only(self):
        self.assertNotIn("ensures", self.f["widen"]["backend"]["claim"])
        self.assertIn("every ensures clause holds", self.f["add"]["backend"]["claim"])


@unittest.skipUnless(INSTALLED, "Flux (with its Rust toolchain) is not installed")
class FluxRefusals(unittest.TestCase):
    """What is never sent to Flux, and what Flux itself does with what is sent."""

    def ask(self, text, spec, name="f"):
        return flux.BACKEND.check(text, "rust", name, spec, {})

    def none(self, text, name="f", spec=None):
        self.assertIsNone(self.ask(text, spec or {"ensures": ["result >= 0"]}, name), (text, spec))

    def test_foreign_constructs_are_refused(self):
        for body in ("helper(x) as i64", "assert!(x > 0); x as i64", "panic!()", "unsafe { x as i64 }", "loop { }",
                     "let r = &x; *r as i64", "x.abs() as i64", "x as f64 as i64", "(x << 3) as i64", "x as i64 >> x",
                     "flux_rs::assume(x > 0); x as i64", "#[flux::trusted] fn g() -> i64 { 7 } g()",
                     "let mut y: i64 = 1; y <<= x; y"):
            self.none("fn f(x: i32) -> i64 { %s }\n" % body)
        for head in ("#[flux::trusted]\nfn f(x: i32) -> i64", "#[flux_rs::ignore]\nfn f(x: i32) -> i64",
                     "#[flux::sig(fn(i32) -> i64{v: v == 7})]\nfn f(x: i32) -> i64",
                     "#[flux::opts(check_overflow = \"none\")]\nfn f(x: i32) -> i64", "unsafe fn f(x: i32) -> i64",
                     "fn f<T>(x: i32) -> i64", "fn f(mut (x, y): (i32, i32)) -> i64", "fn f(a: &mut Vec<i32>) -> i64",
                     "fn f(x: f64) -> i64", "fn f(x: i32) -> Option<i64>", "fn f(x: i32) -> Vec<i64>"):
            self.none(head + " { 0 }\n")
        # the same names with another meaning in the user's file
        for item in ("type i32 = i64;", "struct Vec<T>(T);", "use std::num::Wrapping as i32;", "use other::*;", "use other::Vec;",
                     "mod m { pub type i32 = i64; } use m::*;", "macro_rules! m { ($n:ident) => { type $n = i64; } } m!(i32);"):
            self.none(item + "\nfn f(x: i32) -> i64 { 0 }\n")
        self.none("mod m { fn f(x: i32) -> i64 { 0 } }\n")

    def test_clauses_that_are_not_stated(self):
        text = "fn f(x: i32, a: &[i32]) -> i64 { 0 }\n"
        for clause in ("result == x // y", "result == x // -2", "result == x / 2", "result == x // 0", "result == x ** 2",
                       "result == a[0]", "forall(k, 0, len(a), a[k] == 0)", "forall(k, 0, 3, k >= 0)", "a == a",
                       "exists(k, 0, 3, k == x)", "result == x << 1", "result == helper(x)", "old(result) == 0", "a",
                       "x", "result == 1.5", "result == sum(a)", "result == (x == x)", "0 < len(x)", "y > 0"):
            self.none(text, spec={"ensures": [clause]})
        self.none(text, spec={"requires": ["result > 0"]})
        self.none(text, spec={"requires": ["old(x) > 0"]})
        self.none(text, spec={"ensures": ["result >= 0"], "raises": {"panic": "x < 0"}})

    def test_a_clause_near_the_limits_does_not_wrap(self):
        text = "fn f(x: i64) -> bool { x == i64::MAX }\n"
        got = self.ask(text, {"ensures": ["result == (x + 1 > 9223372036854775807)", "x + 1 > x"]})
        self.assertEqual(got["status"], "tool_proved", got["reason"])
        got = self.ask(text, {"ensures": ["result == (x + 1 < x)"]})        # true only if x + 1 wrapped
        self.assertEqual(got["status"], "inconclusive", got["reason"])
        text = "fn f(x: u128) -> bool { x == u128::MAX }\n"
        got = self.ask(text, {"ensures": ["result == (x + 1 > 340282366920938463463374607431768211455)"]})
        self.assertEqual(got["status"], "tool_proved", got["reason"])

    def test_the_clause_language_means_the_same(self):
        text = "fn f(x: i32) -> bool { true }\n"
        for clause, holds in (("-7 // 2 == -4 && -7 % 2 == 1", True), ("-7 // 2 == -3", False), ("-7 % 2 == -1", False),
                              ("1 - 2 - 3 == -4", True), ("1 - (2 - 3) == 2", True), ("2 + 3 * 4 == 14", True),
                              ("x // 3 * 3 + x % 3 == x", True), ("x > 0 ==> x > 1 ==> x > 1", True),
                              ("x > 0 ==> x > 1", False), ("abs(x) >= 0 && max(x, 0) - min(x, 0) == abs(x)", True),
                              ("0 <= x < 10 or x < 0 or x >= 10", True), ("not (x == 3) or x - 3 == 0", True),
                              ("(1 if x > 0 else 0) >= 0", True), ("x == old(x)", True), ("result == (1 < 2)", True),
                              ("result != (1 < 2)", False)):
            got = self.ask(text, {"ensures": [clause]})
            self.assertEqual(got["status"], "tool_proved" if holds else "inconclusive", (clause, got["reason"]))

    def test_an_unsound_configuration_is_noticed(self):
        # without the option Flux accepts x + 1 for every x; the plug-in must see that and prove nothing
        weak = flux.Flux()
        args = [a if "overflow" not in a else "-Fcheck-overflow=none" for a in flux.ARGS]
        with mock.patch.object(flux, "ARGS", args):
            got = weak.check("fn f(x: i32) -> i32 { x + 1 }\n", "rust", "f", {"ensures": ["result == x + 1"]}, {})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("must reject", got["reason"])
        self.assertTrue(flux.BACKEND.sound())

    def test_the_callers_variables_change_nothing(self):
        with mock.patch.dict("os.environ", {"FLUXFLAGS": "-Fcheck-overflow=none -Ftrusted=true", "FLUX_ENCODED_FLAGS": "-Ftrusted",
                                            "FLUX_HOME": "/nonexistent", "RUSTFLAGS": "-Awarnings"}):
            got = self.ask("fn f(x: i32) -> i32 { x + 1 }\n", {"ensures": ["result == x + 1"]})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("overflow", got["reason"])

    def test_only_one_checked_function_counts(self):
        # Flux exits with status 0 for a trusted or ignored function and for an empty file
        with tempfile.TemporaryDirectory():
            for text, counts in (("#[flux::trusted] fn f(x: i32) -> i32 { x + 1 }\n", (1, 0, 1, 0)),
                                 ("#[flux::ignore] fn f(x: i32) -> i32 { x + 1 }\n", (1, 0, 0, 1)), ("", (0, 0, 0, 0))):
                self.assertEqual(flux.BACKEND.run(text, 30)[:2], (0, counts))
        made = {"program": "#[flux::trusted] fn f(x: i32) -> i32 { x + 1 }\n", "where": {}, "reach": None, "requires": [],
                "ensures": [], "loops": 0, "written": 0, "hints": [], "size": False}
        with mock.patch.object(flux, "generate", return_value=made):
            got = self.ask("", {})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("did not report the function as checked", got["reason"])

    def test_flux_really_accepts_what_is_refused(self):
        # why shifts and panics are refused: this Flux says nothing about them (if it starts to, relax the rule)
        got = flux.BACKEND.run("fn f(x: u32, y: u32) -> u32 { if x > 7 { panic!() } x << y }\n", 30)
        self.assertEqual(got, (0, (1, 1, 0, 0), []))

    def test_a_comment_about_a_type_is_no_definition(self):
        text = "use std::collections::*;\n// the type i32 and the mod bool\nfn f(x: i32) -> i32 { x }\n"
        self.assertEqual(self.ask(text, {"ensures": ["result == x"]})["status"], "tool_proved")

    def test_source_is_carried_over_unchanged(self):
        text = "fn f(x : i32,\n     y: i32) -> i64 // note\n{\n    let z = x as i64; // {\n    z + y as i64\n}\n"
        made = flux.generate(text, "f", {"ensures": ["result == x + y"]})
        self.assertTrue(made["program"].endswith(text), made["program"])
        self.assertEqual(self.ask(text, {"requires": ["x > 0"], "ensures": ["result == x + y"]})["status"], "tool_proved")


if __name__ == "__main__":
    unittest.main()
