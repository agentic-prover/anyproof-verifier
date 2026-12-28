"""Verus as a plug-in: a proof only when Verus verified the function as written, and only of the
contract as written. Every function here is one traced execution leaves open (it uses `as`, a
path such as i64::MIN, or a parameter type the tracer does not take), so Verus is the one asked."""
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project, testing
from only_tool import only_tool
from ap.engine.toolplugins import verus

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

// the same loop with no invariant written: none is invented
// ensures: forall(k, 0, v.len(), result >= v[k])
fn vmax_bare(v: &Vec<i64>) -> i64 {
    let mut m: i64 = i64::MIN;
    let mut i: usize = 0;
    while i < v.len() {
        if v[i] > m { m = v[i]; }
        i += 1;
    }
    m
}

// the clause is over mathematical integers: x + y here is not an i32 sum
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

// ensures: result == x + y && result > x + y - 1 && x + y + 1 > result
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

// requires: x > 5 && x < 3
// ensures: result == 77
fn never(x: i32) -> i64 {
    x as i64
}

// ensures: a.len() > 0 ==> result == a[0]
fn head(a: &[u8]) -> u8 {
    if a.len() > 0 { a[0] } else { 0 }
}

// the clause reads a[0] of an empty slice
// ensures: result == a[0] || a.len() == 0
fn head_loose(a: &[u8]) -> u8 {
    if a.len() > 0 { a[0] } else { 0 }
}

// ensures: forall(k, 0, a.len(), a[k] == 0)
fn zero(a: &mut [i32]) {
    let mut i: usize = 0;
    // invariant: i <= a.len() && forall(k, 0, i, a[k] == 0)
    while i < a.len() {
        a[i] = 0;
        i = i + 1;
    }
}

// requires: i < a.len() && a[i] < 100
// ensures: a[i] == old(a[i]) + 1
// ensures: forall(k, 0, a.len(), k == i || a[k] == old(a[k]))
fn bump(a: &mut Vec<i32>, i: usize) {
    a[i] = a[i] + 1;
}

// requires: i < a.len()
// ensures: a[i] == old(a[i]) + 1
fn bump_free(a: &mut Vec<i32>, i: usize) {
    a[i] = a[i] + 1;
}

// wrong: the element is left as it was
// requires: i < a.len()
// ensures: a[i] == old(a[i]) + 1
fn bump_not(a: &mut Vec<i32>, i: usize) {
    a[i] = a[i] + 0;
}

// ensures: result == x + 1
fn mutp(mut x: u8) -> u64 {
    x = x / 2;
    x as u64 + 1
}

// ensures: result == (lo + hi) // 2
fn mid(lo: u32, hi: u32) -> u32 {
    let s: u64 = lo as u64 + hi as u64;
    (s / 2) as u32
}

fn widen(x: u8, y: u8) -> u16 {
    x as u16 + y as u16
}

fn narrow(x: u8, y: u8) -> u8 {
    (x + y) as u8
}
"""

POSITIVE = ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")


@unittest.skipUnless(verus.BACKEND.detect(), "Verus (with its Rust toolchain) is not installed")
class VerusTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        Path(cls.dir.name, "unit.rs").write_text(SOURCE)
        start = time.time()
        with mock.patch.dict(testing.RUNNERS):
            testing.RUNNERS.pop("rust", None)        # what Verus answers, without the Rust test runner
            with only_tool():
                cls.report = project.check_file(cls.dir.name, "unit.rs", fresh=True, backend="verus")
        cls.seconds = time.time() - start
        cls.f = {x["name"]: x for x in cls.report["functions"]}

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "verus")
        self.assertEqual(f["backend"]["method"], "deductive")
        self.assertIn(f["engine_status"], ("unsupported", "inconclusive"))
        return f

    def open(self, name, *words):
        """Verus was asked and did not prove it: the function is not reported as checked."""
        f = self.f[name]
        self.assertNotIn(f["status"], POSITIVE, (name, f.get("reason")))
        self.assertEqual(f["backend"]["tool"], "verus", name)
        self.assertEqual(f["backend"]["status"], "inconclusive", name)
        for w in words:
            self.assertIn(w, f["backend"]["reason"], name)
        return f

    def test_no_engine_fault_and_time(self):
        self.assertIsNone(self.report.get("backend_error"))
        self.assertLess(self.seconds, 90)

    def test_loop_with_written_invariant_is_proved(self):
        f = self.proved("vmax")
        self.assertIn("ermination of the loops is not claimed", f["reason"])
        self.assertIn("forall|k: int|", f["backend"]["translated_contract"]["ensures"][0])
        self.assertIn("(result as int)", f["backend"]["translated_contract"]["ensures"][0])

    def test_no_invariant_is_invented(self):
        self.open("vmax_bare", "was not proved", "not a counterexample")

    def test_clause_arithmetic_is_mathematical(self):
        # x + y in the requires clause is not an i32 sum: with it, the i32 addition cannot overflow
        self.proved("add")
        self.proved("add_wide")
        self.assertIn("((x as int) + (y as int))", self.f["add"]["backend"]["translated_contract"]["requires"][0])

    def test_overflow_is_checked(self):
        # i32::MAX + 1 overflows: Verus must not prove the function without the bound
        f = self.open("add_free", "overflow")
        self.assertTrue(2147483647 + 1 > 2 ** 31 - 1)
        self.assertIn("line", f["backend"]["reason"])
        self.open("narrow", "overflow")        # 255u8 + 1u8
        self.proved("widen")

    def test_wrong_function_is_not_proved(self):
        # dec(0) == -1, and -1 >= 0 is false: the clause fails on a real input, so no proof may appear
        self.assertFalse(0 - 1 >= 0)
        self.open("dec", "result >= x", "not a counterexample")
        self.open("bump_not", "was not proved")

    def test_floor_division_is_not_rust_division(self):
        self.proved("half")
        # half_any(-7) is -3 in Rust, and -7 // 2 is -4
        self.assertNotEqual(int(-7 / 2), -7 // 2)
        self.open("half_any", "was not proved")

    def test_contract_that_cannot_be_stated_is_not_checked(self):
        for name in ("quot", "mutp"):       # division by a variable in a clause; a `mut` parameter
            f = self.f[name]
            self.assertNotIn(f["status"], POSITIVE, name)
            self.assertNotEqual((f.get("backend") or {}).get("tool"), "verus", name)

    def test_requires_no_input_meets(self):
        self.open("never", "no input meets the requires clauses")

    def test_index_in_a_clause_must_be_in_range(self):
        self.proved("head")
        self.open("head_loose", "not shown to be in range")

    def test_mutable_slices(self):
        self.proved("zero")
        f = self.proved("bump")
        self.assertIn("final(a)@", f["backend"]["translated_contract"]["ensures"][0])
        self.assertIn("old(a)@", f["backend"]["translated_contract"]["ensures"][0])
        self.open("bump_free", "overflow")

    def test_no_contract_means_no_failure_only(self):
        f = self.proved("mid")
        self.assertIn("every ensures clause holds", f["backend"]["claim"])
        self.assertNotIn("ensures", self.f["widen"]["backend"]["claim"])


@unittest.skipUnless(verus.BACKEND.detect(), "Verus (with its Rust toolchain) is not installed")
class VerusRefusals(unittest.TestCase):
    """What is never sent to Verus, and what is sent."""

    def none(self, text, name="f", spec=None):
        self.assertIsNone(verus.BACKEND.check(text, "rust", name, spec or {"ensures": ["result >= 0"]}, {}), text)

    def test_cheating_and_foreign_constructs_are_refused(self):
        for body in ("assume(x > 0); x as i64", "admit(); x as i64", "assert(x > 0); x as i64",
                     "proof { } x as i64", "let int = x; int as i64", "helper(x) as i64",
                     "assert!(x > 0); x as i64", "unsafe { x as i64 }", "let r = &x; *r as i64",
                     "x.abs() as i64", "loop { }", "if let 1 = x { 0 } else { 1 }", "(|| x as i64)()",
                     "x as f64 as i64", "let result = forall; 0"):
            self.none("fn f(x: i32) -> i64 { %s }\n" % body)
        for head in ("#[verifier::external_body]\nfn f(x: i32) -> i64", "#[inline]\nfn f(x: i32) -> i64",
                     "unsafe fn f(x: i32) -> i64", "fn f<T>(x: i32) -> i64", "fn f(mut x: i32) -> i64",
                     "fn f(x: &i32) -> i64", "fn f(x: f64) -> i64", "fn f(x: i32, old: i32) -> i64",
                     "fn f(x: i32) -> Option<i64>", "const fn f(x: i32) -> i64"):
            self.none(head + " { 0 }\n")
        self.none("fn main() -> i64 { 0 }\n", "main")
        self.none("mod m { fn f(x: i32) -> i64 { 0 } }\n")

    def test_clauses_that_are_not_stated(self):
        text = "fn f(x: i32, a: &[i32]) -> i64 { 0 }\n"
        for clause in ("result == x // y", "result == x // -2", "result == x / 2", "result == x ** 2",
                       "result == x // 0", "result == helper(x)", "result == a[0:1]", "a", "result == x << 1",
                       "old(result) == 0", "all(v > 0 for v in a)", "result == sum(a)", "result == 1.5",
                       "forall(result, 0, 3, result >= 0)", "forall(x, 0, 3, x >= 0)",
                       "forall(k, 0, 3, forall(k, 0, 2, a[k] == 0))"):
            self.none(text, spec={"ensures": [clause]})
        self.none(text, spec={"requires": ["old(x) > 0"]})
        self.none(text, spec={"ensures": ["result >= 0"], "raises": {"panic": "x < 0"}})

    def test_body_is_carried_over_unchanged(self):
        text = SOURCE
        for name, spec in (("vmax", {"ensures": ["forall(k, 0, v.len(), result >= v[k])"]}), ("mid", {}),
                           ("zero", {"ensures": ["forall(k, 0, a.len(), a[k] == 0)"]})):
            made = verus.generate(text, name, spec)
            start = text.index("fn %s(" % name)
            body = text[text.index("{", start):text.index("\n}\n", start) + 2]
            rows, kept, k = made["program"].split("\n"), [], 0
            while k < len(rows):
                # the only rows added inside a body: `invariant` and its clauses, between a loop's
                # head and its block; taking them out must give back the user's bytes
                if rows[k] == "        invariant":
                    k += 1
                    while rows[k].startswith("            ") and rows[k].endswith(","):
                        k += 1
                    self.assertTrue(rows[k].startswith("    {"), rows[k])
                    kept[-1] += rows[k][4:]
                else:
                    kept.append(rows[k])
                k += 1
            self.assertIn(body, "\n".join(kept), name)
            self.assertEqual(made["invariants"], 0 if name == "mid" else 1)
            self.assertNotIn("assume", made["program"])
            self.assertNotIn("external", made["program"])

    def test_verus_rejects_unbounded_increment(self):
        # the soundness point the whole plug-in rests on, asked of Verus directly
        got = verus.BACKEND.check("fn inc(x: i32) -> i32 { x + 1 }\n", "rust", "inc", {"ensures": ["result == x + 1"]}, {})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("overflow", got["reason"])
        got = verus.BACKEND.check("fn inc(x: i32) -> i32 { x + 1 }\n", "rust", "inc",
                                  {"requires": ["x < 2147483647"], "ensures": ["result == x + 1"]}, {})
        self.assertEqual(got["status"], "tool_proved")
        # near the limits: the clause's x + 1 is one more than i64::MAX, not a wrapped value
        got = verus.BACKEND.check("fn top(x: i64) -> bool { x == i64::MAX }\n", "rust", "top",
                                  {"ensures": ["result == (x + 1 > 9223372036854775807)", "x + 1 > x"]}, {})
        self.assertEqual(got["status"], "tool_proved", got.get("reason"))
        got = verus.BACKEND.check("fn top(x: i64) -> bool { x == i64::MAX }\n", "rust", "top",
                                  {"ensures": ["result == (x + 1 < x)"]}, {})
        self.assertEqual(got["status"], "inconclusive", got.get("reason"))      # true only if x + 1 wrapped


if __name__ == "__main__":
    unittest.main()
