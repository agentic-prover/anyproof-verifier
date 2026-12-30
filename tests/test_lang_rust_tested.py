"""Rust where traced execution has no answer (strings, nested collections): tested, never called
proved. Each tested function is one rustc run, so the main file is checked once and shared."""
import unittest

from ap.engine import api, langtest, project, testing
from ap.engine.backends import find_tool

FILE = r'''use std::collections::HashMap;

// ensures: len(result) == len(s)
// ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
pub fn reverse(s: &str) -> String {
    s.chars().rev().collect()
}

// requires: len(words) > 0
// ensures: exists(k, 0, len(words), words[k] == result)
// ensures: forall(k, 0, len(words), len(words[k]) <= len(result))
fn longest(words: Vec<String>) -> String {
    let mut best = words[0].clone();
    for w in words.iter() { if w.len() > best.len() { best = w.clone(); } }
    best
}

// requires: len(words) > 0
// ensures: exists(k, 0, len(words), words[k] == result)
fn longest_wrong(words: Vec<String>) -> String {
    let mut best = String::from("a");
    for w in words.iter() { if w.len() > best.len() { best = w.clone(); } }
    best
}

// ensures: len(xs) == len(old(xs))
// ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
fn sort_it(xs: &mut [i16], label: &str) { xs.sort(); }

// ensures: result == xs[0] + xs[1] + xs[2]
fn sum3(xs: [i8; 3], label: &str) -> i32 { xs.iter().map(|x| *x as i32).sum() }

// ensures: result == len(s)
fn first_word(s: &str) -> usize {
    let at = s.find(' ').unwrap();
    s[..at].len()
}

// overflow panics in this build, as in a debug build
// requires: n >= 0
// ensures: result == len(s) + n
fn padded(s: &str, n: i32) -> i32 { s.len() as i32 + n }

// a cast cuts silently; the clause is about integers
// ensures: result == x
fn narrow(s: &str, x: i64) -> i64 { (x as i8) as i64 + (s.len() as i64) * 0 }

// its own word for an input it does not accept: it declines
// ensures: result >= 0
fn root(label: &str, n: i64) -> i64 {
    assert!(n >= 0, "precondition: n >= 0");
    (n as f64).sqrt() as i64
}

// a clause reads `result`, so Err breaks it
// ensures: result >= 0
fn parse(s: &str) -> Result<i32, String> {
    s.parse::<i32>().map_err(|e| e.to_string())
}

// no clause reads `result`: Err is the function declining
// ensures: len(s) >= 0
fn save(s: &str) -> Result<(), String> { if s.len() > 2 { Err(String::from("long")) } else { Ok(()) } }

// ensures: xs[result] == x
fn find(xs: &[i32], x: i32, label: &str) -> Option<usize> { xs.iter().position(|v| *v == x) }

// ensures: result == len(s)
fn none(s: &str) -> Option<usize> { None }

// ensures: result >= 0
fn depth(s: &str, n: u64) -> u64 { if n == 0 { s.len() as u64 } else { 1 + depth(s, n - 1) } }

// ensures: result >= 0
fn generic<T>(xs: &[T]) -> usize { xs.len() }

// ensures: result >= 0
fn optional(x: Option<i32>, s: &str) -> usize { s.len() }

// ensures: result == a + b
fn add(a: u8, b: u8) -> u8 { a.wrapping_add(b) }
'''


def found():
    return bool(find_tool("rustc"))


def functions(text):
    report = project.traced_report(text, "rust", project.source_specs(text, "rust"), 4000)
    return {f["name"]: f for f in report["functions"]}


class RustReading(unittest.TestCase):
    """No compiler is needed to read signatures."""

    def test_registered_beside_the_proof_method(self):
        self.assertIn("rust", langtest.EXTRA)
        self.assertNotIn("rust", langtest.LANGUAGES)
        self.assertIn("rust", testing.RUNNERS)

    def test_same_functions_and_lines_as_the_tracing_reader(self):
        mine = [(f["name"], f["line"]) for f in langtest.EXTRA["rust"].functions(FILE)]
        self.assertEqual(mine, [(f["name"], f["line"]) for f in api.parse_source(FILE, "rust")])
        self.assertEqual(project.source_specs(FILE, "rust")["longest"]["requires"], ["len(words) > 0"])

    def test_kinds(self):
        kind = langtest.EXTRA["rust"].kind
        self.assertEqual([kind(t) for t in ("i32", "u8", "usize", "i128", "bool", "f64", "&str", "String", "&[i64]", "&mut [u8]",
                                            "Vec<Vec<i32>>", "&Vec<String>", "[i8; 3]", "Vec<&str>")],
                         ["int"] * 4 + ["bool", "float", "str", "str", "list:int", "list:int", "list:list:int", "list:str",
                                        "list:int", "list:str"])
        self.assertEqual([kind(t) for t in ("Option<i32>", "&dyn Fn(i32) -> i32", "impl Iterator<Item = i32>", "&'a str",
                                            "char", "&[&[i32]]", "[i32; 1000]", "T")], [None] * 8)

    def test_values_are_made_for_the_declared_type(self):
        from ap.engine.langplugins import rust
        self.assertEqual(rust.shape(-7, rust.parse_type("u8")), 0)                   # clipped to the type
        self.assertEqual(rust.shape(100000, rust.parse_type("i16")), 2 ** 15 - 1)
        self.assertEqual(rust.shape([1, 2], rust.parse_type("[i8; 5]")), [1, 2, 1, 2, 1])    # exactly N long
        self.assertEqual(rust.shape([], rust.parse_type("[bool; 2]")), [False, False])


@unittest.skipUnless(found(), "rustc is not installed")
class RustTested(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(FILE)

    def fail_of(self, name):
        return self.got[name]["universal"]["failures"][0]

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "reverse": "tested_no_violation", "longest": "tested_no_violation", "sort_it": "tested_no_violation",
            "sum3": "tested_no_violation", "root": "tested_no_violation", "save": "tested_no_violation",
            "find": "tested_no_violation",
            "longest_wrong": "counterexample_confirmed", "first_word": "counterexample_confirmed",
            "padded": "counterexample_confirmed", "narrow": "counterexample_confirmed", "parse": "counterexample_confirmed",
            "depth": "counterexample_confirmed", "add": "counterexample_confirmed",
            "none": "unsupported", "generic": "unsupported", "optional": "tested_no_violation"})

    def test_what_tracing_does_not_analyse_is_tested_and_says_so(self):
        for name in ("reverse", "longest", "sort_it", "sum3", "root", "save", "find"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("Not proved because", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])         # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.fail_of("longest_wrong")
        words = fail["inputs"]["words"]
        self.assertTrue(words and all(len(w) <= 1 for w in words) and "a" not in words)     # "a" is answered, and is not there
        self.assertEqual(fail["outcome"], 'returns "a"')
        self.assertIn("found by testing", fail["evidence"])

    def test_panic_is_a_failure(self):
        fail = self.fail_of("first_word")
        self.assertNotIn(" ", fail["inputs"]["s"])
        self.assertIsNone(fail["clause"])
        self.assertIn("unwrap()", fail["outcome"])

    def test_overflow_fails_as_in_a_debug_build(self):
        fail = self.fail_of("padded")
        self.assertGreater(len(fail["inputs"]["s"]) + fail["inputs"]["n"], 2 ** 31 - 1)
        self.assertIsNone(fail["clause"])
        self.assertIn("attempt to add with overflow", fail["outcome"])
        self.assertIn("as in a debug build", fail["outcome"])

    def test_silent_cut_of_a_cast_breaks_a_clause_about_integers(self):
        fail = self.fail_of("narrow")
        x = fail["inputs"]["x"]
        self.assertFalse(-128 <= x <= 127)
        self.assertEqual(fail["outcome"], "returns %d" % ((x + 128) % 256 - 128))
        fail = self.fail_of("add")                              # u8: the generated values are 0..255
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertTrue(0 <= a <= 255 and 0 <= b <= 255 and a + b > 255)
        self.assertEqual(fail["outcome"], "returns %d" % (a + b - 256))

    def test_declining_is_neither_a_failure_nor_a_pass(self):
        self.assertGreater(self.got["root"]["universal"]["tested"]["ran"], 0)      # negative n: its own "precondition" panic
        self.assertGreater(self.got["save"]["universal"]["tested"]["ran"], 0)      # Err, and no clause reads the result

    def test_err_breaks_a_clause_about_the_result(self):
        fail = self.fail_of("parse")
        self.assertEqual(fail["clause"], "result >= 0")
        self.assertIn("returns Err(", fail["outcome"])
        with self.assertRaises(ValueError):
            int(fail["inputs"]["s"])

    def test_none_leaves_the_clause_unevaluated(self):
        f = self.got["none"]
        self.assertNotIn("failures", f["universal"])
        self.assertIn("could not be evaluated", f["reason"])
        self.assertIn("the contract was not tested", f["reason"])

    def test_stack_overflow_is_attributed_to_its_input(self):
        fail = self.fail_of("depth")
        self.assertGreater(fail["inputs"]["n"], 10000)
        self.assertIn("overflows the stack", fail["outcome"])

    def test_uncallable_functions_are_not_run(self):
        self.assertIn("type or lifetime parameter", self.got["generic"]["reason"])
        got = functions("fn call(x: &dyn Fn(i32) -> i32) -> i32 { x(1) }\n")
        self.assertIn("no values can be made for the type of x", got["call"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions("use std::fs;\n// ensures: result >= 0\nfn size(p: &str) -> usize { fs::read(p).map(|b| b.len()).unwrap_or(0) }\n")
        self.assertEqual(got["size"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["size"]["reason"])
        self.assertIn("std::fs", got["size"]["reason"])
        got = functions("static mut N: usize = 0;\n// ensures: result >= 0\nfn next(p: &str) -> usize { unsafe { N += p.len(); N } }\n"
                        "// ensures: result >= 0\nfn apart(p: &str) -> usize { p.len() }\n")
        self.assertIn("not run on generated inputs", got["next"]["reason"])
        self.assertEqual(got["apart"]["status"], "tested_no_violation")

    def test_given_input_is_run(self):
        spec = project.source_specs(FILE, "rust")["padded"]
        lang = langtest.EXTRA["rust"]
        got = langtest.test(lang, FILE, "padded", spec, given=[["ab", 2147483646]])
        self.assertEqual(got["failure"]["inputs"], {"s": "ab", "n": 2147483646})
        self.assertIn("overflow", got["failure"]["outcome"])
        got = langtest.test(lang, FILE, "padded", spec, given=[["ab", 2147483645]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))

    def test_a_tools_counterexample_is_confirmed_only_by_a_failing_run(self):
        spec = project.source_specs(FILE, "rust")["longest_wrong"]
        got = testing.confirm(FILE, "rust", "longest_wrong", spec, {"words": ["", "b"]})
        self.assertEqual((got["inputs"], got["outcome"]), ({"words": ["", "b"]}, 'returns "a"'))
        self.assertIsNone(testing.confirm(FILE, "rust", "longest_wrong", spec, {"words": ["", "bcd"]}))


if __name__ == "__main__":
    unittest.main()
