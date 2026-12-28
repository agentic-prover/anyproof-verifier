"""proptest as a chosen method for Rust: a test, never a proof, and never a pass for something not evaluated.

`RustTestTool` holds the checks shared by the four Rust test tools (see test_tool_quickcheck_rs, _bolero, _cargo_fuzz)."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.langplugins import rust as plug
from ap.engine.toolplugins import proptest

FILE = r'''use std::collections::HashMap;

// ensures: len(result) == len(s) + len(t)
fn join(s: &str, t: String) -> String { let mut r = s.to_string(); r.push_str(&t); r }

// requires: len(xs) > 0
// ensures: len(xs) == len(old(xs))
// ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
fn sort_it(xs: &mut Vec<String>) { xs.sort(); }

// ensures: len(result) == len(rows)
// ensures: forall(k, 0, len(rows), result[k] == len(rows[k]))
fn sizes(rows: &[Vec<&str>], fixed: [i16; 3], b: bool, d: f64) -> Vec<usize> { rows.iter().map(|r| r.len()).collect() }

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
fn max_wrong(name: &str, xs: Vec<i32>) -> i32 { let mut m = 0; for x in xs { if x > m { m = x; } } m }

// overflow panics in a debug build
// requires: a > 0 && b > 0
// ensures: result > 0
fn total(s: &str, a: i64, b: i64) -> i64 { a + b }

// only the smallest value has no absolute value
// ensures: result >= 0
fn size_of(s: &str, a: i128) -> i128 { if a < 0 { -a } else { a } }

// ensures: result != 200
fn largest(s: &str, a: u8) -> u8 { if a == 255 { 200 } else { 1 } }

// requires: n >= 0
// ensures: result >= 0
fn depth(s: &str, n: i64) -> i64 { if n == 0 { 0 } else { 1 + depth(s, n - 1) } }

// ensures: result >= 0
fn root(s: &str, n: i32) -> i32 { assert!(n >= 0, "precondition: n >= 0"); n / 2 }

// ensures: result >= 0
fn never(s: &str) -> i32 { panic!("invalid argument: always") }

// requires: len(s) < 0
// ensures: result == 12345
fn nobody(s: &str) -> usize { s.len() }

// ensures: result == len(s)
// ensures: s[len(s)] == s[0]
fn beyond(s: &str) -> usize { s.chars().count() }

// ensures: s[0] == result
fn first(s: &str) -> String { s.chars().take(1).collect() }

// ensures: result == n
fn endless(s: &str, n: i32) -> i32 { let mut i = n; while i > 5 { i = std::cmp::max(i, 6); } n }

// ensures: result == len(s)
fn hidden(s: &str, a: i32) -> usize { if a == 48213 { 1000 } else { s.chars().count() } }

// ensures: result == approximately(s)
fn unknown(s: &str) -> usize { s.len() }
'''
ONE = "// ensures: result == 1\nfn f(s: &str) -> i32 { %s }\n"
REFUSED = {
    "a file": ONE % 'std::fs::read(s).unwrap().len() as i32',
    "unsafe": ONE % 'unsafe { 1 }',
    "state": "static mut N: i32 = 0;\n" + ONE % "1",
    "another cfg": '#[cfg(not(fuzzing))]\nfn g() -> i32 { 2 }\n#[cfg(fuzzing)]\nfn g() -> i32 { 1 }\n' + ONE % "g()",
    "cfg!": ONE % "if cfg!(fuzzing) { 1 } else { 2 }",
    "a macro": "macro_rules! one { () => { 1 } }\n" + ONE % "one!()",
    "a harness name": "fn ap_step() {}\n" + ONE % "1",
    "main": "fn main() {}\n" + ONE % "1",
}
RENAMED = "type i32 = i64;\n// ensures: result == a + 1\nfn f(s: &str, a: i32) -> i32 { a + 1 }\n"


class RustTestTool:
    BACKEND = None
    SECONDS = {}

    def ask(self, name, requires=(), ensures=(), source=FILE, **options):
        """The adapter alone, without the steps AnyProof runs before and after it."""
        return self.BACKEND.check(source, "rust", name, {"requires": list(requires), "ensures": list(ensures)},
                                  dict(self.SECONDS, **options))

    def failure(self, *args, **more):
        got = self.ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def test_through_the_project(self):
        cut = lambda a, b: FILE[FILE.index(a):FILE.index(b)]
        source = (cut("// ensures: len(result) == len(s) + len(t)", "// requires: len(xs) > 0\n// ensures: len(xs) == len(old")
                  + cut("// requires: len(xs) > 0\n// ensures: exists", "// overflow panics"))
        with tempfile.TemporaryDirectory() as d:
            for name, body in (("unit.rs", source), ("renamed.rs", RENAMED)):
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            r = project.check_file(d, "unit.rs", fresh=True, backend=self.BACKEND.name)
            other = project.check_file(d, "renamed.rs", fresh=True, backend=self.BACKEND.name)
        self.assertFalse(r.get("error"))
        got = {f["name"]: f for f in r["functions"]}
        f = got["join"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", self.BACKEND.name), f.get("reason"))
        self.assertIn("not a proof", f["reason"].lower())
        self.assertGreater(f["backend"]["examples"], 500)
        f = got["max_wrong"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0, xs)
        for f in other.get("functions", []):
            self.assertNotEqual((f.get("backend") or {}).get("status"), "tested_no_violation")

    def test_passes_count_only_evaluated_inputs(self):
        got = self.ask("sort_it", ["len(xs) > 0"], ["len(xs) == len(old(xs))", "forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["unmet"], 0)
        self.assertGreater(got["extremes"], 0)
        self.assertLessEqual(got["examples"] + got["unmet"], got["generated"])
        got = self.ask("sizes", [], ["len(result) == len(rows)", "forall(k, 0, len(rows), result[k] == len(rows[k]))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        got = self.ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)
        got = self.ask("first", [], ["s[0] == result"])
        self.assertEqual((got["status"], got["not_evaluated"]), ("tested_no_violation", 1), got["reason"])

    def test_the_limits_of_the_types(self):
        f = self.failure("total", ["a > 0 && b > 0"], ["result > 0"])
        self.assertGreater(f["inputs"]["a"] + f["inputs"]["b"], 2 ** 63 - 1)
        self.assertIn("overflow", f["outcome"])
        f = self.failure("size_of", [], ["result >= 0"])
        self.assertEqual(f["inputs"]["a"], -2 ** 127)
        f = self.failure("largest", [], ["result != 200"])
        self.assertEqual(f["inputs"]["a"], 255)

    LONG = {}               # a fuzzer gets the number of inputs it has in real use

    def test_a_constant_of_the_file_is_found(self):
        f = self.failure("hidden", [], ["result == len(s)"], **self.LONG)
        self.assertEqual(f["inputs"]["a"], 48213)

    def test_a_stack_overflow_is_a_failure(self):
        f = self.failure("depth", ["n >= 0"], ["result >= 0"])
        self.assertIn("overflows the stack", f["outcome"])
        self.assertGreater(f["inputs"]["n"], 1000)

    def test_nothing_evaluated_is_never_a_pass(self):
        for name, requires, ensures, said in (
                ("nobody", ["len(s) < 0"], ["result == 12345"], "none was both accepted"),
                ("never", [], ["result >= 0"], "declined"),
                ("beyond", [], ["result == len(s)", "s[len(s)] == s[0]"], "had no value")):
            got = self.ask(name, requires, ensures, seconds=2)
            self.assertEqual(got["status"], "inconclusive", name)
            self.assertIn(said, got["reason"])

    def test_a_call_that_does_not_return(self):
        got = self.ask("endless", [], ["result == n"])
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("did not return", got["reason"])

    def test_a_file_that_does_not_compile(self):
        got = self.ask("f", [], ["result == 1"], source=ONE % "s.size()")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("compiled", got["reason"])

    def test_what_is_not_stated_is_not_run(self):
        self.assertIsNone(self.ask("unknown", [], ["result == approximately(s)"]))
        self.assertIsNone(self.ask("join", [], ["len(result) >= 0", "result == approximately(s)"]))
        self.assertIsNone(self.ask("join"))
        for why, source in REFUSED.items():
            self.assertIsNone(self.ask("f", [], ["result == 1"], source=source), why)
        self.assertIsNone(self.BACKEND.check(FILE, "rust", "join", {"ensures": ["len(result) >= 0"], "raises": {"E": "len(s) > 3"}}, {}))


@unittest.skipUnless(proptest.BACKEND.detect(), "proptest is not installed")
class ProptestTool(RustTestTool, unittest.TestCase):
    BACKEND = proptest.BACKEND

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = proptest.TOOL
        try:
            for change in (("let got = runner.run(", "std::process::exit(0); #[allow(unreachable_code)] let got = runner.run("),
                           ("3 => Err(TestCaseError::fail(\"the contract is broken\")),", "3 => Ok(()),")):
                proptest.TOOL = old.replace(*change)
                self.assertNotEqual(old, proptest.TOOL)
                got = self.ask("max_wrong", ["len(xs) > 0"], ["exists(k, 0, len(xs), xs[k] == result)"])
                self.assertNotEqual(got["status"], "tested_no_violation", change)
        finally:
            proptest.TOOL = old

    def test_same_verdict_as_the_language_plug_in(self):
        for name, requires, ensures in (("root", [], ["result >= 0"]), ("never", [], ["result >= 0"]),
                                        ("max_wrong", ["len(xs) > 0"], ["exists(k, 0, len(xs), xs[k] == result)"])):
            mine = self.ask(name, requires, ensures)["status"]
            theirs = langtest.test(plug.LANGUAGE, FILE, name, {"requires": requires, "ensures": ensures})
            self.assertEqual({"potential_counterexample": "failure", "tested_no_violation": "pass"}.get(mine, "open"),
                             "failure" if theirs.get("failure") else "pass" if theirs.get("ran") else "open", name)


if __name__ == "__main__":
    unittest.main()
