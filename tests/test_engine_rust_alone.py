"""A Rust function is tested with what it reaches, whatever else stands in its file."""
import shutil
import unittest

from ap.engine import api, langtest, project      # noqa: F401  (api registers the languages)

FILE = '''#![allow(dead_code)]
use std::fmt::Write as _;
use std::io::{self, Read};
use tools::twice;
mod tools {
    pub fn twice(x: u8) -> u8 { x * 2 }
    pub fn load() -> String { std::fs::read_to_string("x").unwrap() }
}
mod clean {
    pub fn half(x: u8) -> u8 { x / 2 }
}
use clean::half;

trait Ext { fn up(&self) -> i32; }
impl Ext for i32 { fn up(&self) -> i32 { self + 1 } }

static mut COUNT: u32 = 0;
macro_rules! sq { ($x:expr) => { $x * $x }; }

pub fn dirty(x: u8) -> u8 { twice(x) }
pub fn fine(x: u8) -> u8 { half(x) }
pub fn ext(x: i32) -> i32 { x.up() }
pub fn text(x: i32) -> String { let mut s = String::new(); write!(s, "{x}é").unwrap(); s }
pub fn mac(x: i32) -> i32 { sq!(x) }
pub fn state() -> u32 { unsafe { COUNT += 1; COUNT } }
pub fn input() -> String { let mut s = String::new(); io::stdin().read_to_string(&mut s).unwrap(); s }
fn main() {}
'''


@unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
class Alone(unittest.TestCase):
    def ask(self, name, text=FILE, spec=None):
        L = langtest.LANGUAGES.get("rust") or langtest.EXTRA["rust"]
        return langtest.test(L, text, name, spec or {}, wanted=60)

    def test_a_file_with_a_main_and_input(self):
        for name in ("fine", "text"):
            got = self.ask(name)
            self.assertEqual((got.get("ran"), got.get("failure")), (60, None), (name, got))
        got = self.ask("ext")["failure"]            # found through a method of a trait of the file; the line is the one in the file
        self.assertIn("overflow", got["outcome"])
        self.assertIn("line %d" % (FILE[:FILE.index("self + 1")].count("\n") + 1), got["outcome"])

    def test_what_the_function_reaches_still_counts(self):
        for name, why in (("dirty", "std::fs"), ("mac", "macro_rules"), ("state", "unsafe"), ("input", "std::io"), ("main", "main")):
            self.assertIn(why, self.ask(name).get("skipped", "ran"), name)

    def test_attributes_of_the_file(self):
        body = "fn f(x: u8) -> u8 { x / 2 }\n"
        for line in ("#![no_std]", '#![cfg_attr(not(feature = "std"), no_std)]', "#![deny(missing_docs)]", '#![doc(html_root_url = "x")]'):
            self.assertEqual(self.ask("f", line + "\n" + body).get("ran"), 60, line)
        for line in ("#![feature(core_intrinsics)]", "#![no_main]", '#![cfg_attr(test, feature(test))]'):
            self.assertIn("skipped", self.ask("f", line + "\n" + body), line)

    def test_nothing_is_lost_in_silence(self):
        # an operator, a conversion, a drop: used without their name
        text = """#[derive(Clone, Copy)]
struct M(i32);
impl std::ops::Add for M { type Output = M; fn add(self, o: M) -> M { M(self.0 - o.0) } }
impl From<i32> for M { fn from(x: i32) -> M { M(x % 100) } }
fn log() { println!("{:?}", std::env::args()); }
fn f(x: i32) -> i32 { let m: M = x.into(); (m + M(1)).0 }
"""
        self.assertEqual(self.ask("f", text, {"ensures": ["result == rem(x, 100) - 1"]}).get("ran"), 60)
        self.assertTrue(self.ask("f", text, {"ensures": ["result == rem(x, 100) + 1"]})["failure"])
        text = """struct G(i32);
impl Drop for G { fn drop(&mut self) { std::fs::remove_file("x").ok(); } }
fn f(x: i32) -> i32 { let g = G(x); g.0 }
"""
        self.assertIn("std::fs", self.ask("f", text).get("skipped", "ran"))


TYPES = '''use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub struct Row { pub n: i64, pub names: Vec<String> }
pub struct Point(pub i32, pub i32);
#[derive(Clone, Copy, PartialEq, Debug)]
enum Side { Left, Right }

pub struct Stack { items: Vec<i32>, cap: usize }
impl Stack {
    pub fn new(cap: usize) -> Self { Stack { items: Vec::new(), cap } }
    // ensures: len(self.items) <= self.cap
    pub fn push(&mut self, x: i32) -> bool {
        if self.items.len() > self.cap { return false; }
        self.items.push(x);
        true
    }
    // ensures: len(self.items) == len(old(self.items)) or len(self.items) == len(old(self.items)) - 1
    pub fn pop(&mut self) -> Option<i32> { self.items.pop() }
    // ensures: result == self.items[len(self.items) - 1]
    pub fn top(&self) -> i32 { self.items[self.items.len() - 1] }
}
pub fn first(r: &Row) -> char { r.names[0].chars().next().unwrap() }
// ensures: result == r.n + 1
pub fn up(r: Row) -> i64 { r.n + 1 }
// ensures: result == p.0 + p.1
pub fn sum(p: Point) -> i32 { p.0.wrapping_add(p.1) }
// ensures: result.n == n
fn row(n: i64) -> Row { Row { n, names: vec![] } }
fn pick(s: Side, a: Option<u8>, c: char, t: (i32, f32)) -> u32 { if s == Side::Left { a.unwrap_or(0) as u32 } else { c.to_digit(10).unwrap() + t.0 as u32 } }
pub struct Secret { key: std::cell::RefCell<Vec<f64>> }
impl Secret {
    pub fn open(&self) -> usize { self.key.borrow().len() }
    pub unsafe fn raw(&self) {}
}
fn total(m: &HashMap<String, u8>) -> u8 { m.values().sum() }
'''


@unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
class OwnTypes(unittest.TestCase):
    """Structs, enums, options, tuples, maps and methods: values are built, and clauses read fields."""

    def ask(self, name, *ensures, requires=()):
        got = langtest.test(langtest.EXTRA["rust"], TYPES, name, {"ensures": list(ensures), "requires": list(requires)}, wanted=60)
        self.assertFalse(got.get("skipped"), (name, got))
        self.assertEqual(got["unread"], [], (name, got))
        return got["failure"]

    def test_true_clauses_hold_and_false_ones_fail(self):
        for name, true, false in (
                ("up", "result == r.n + 1", "result == r.n"),
                ("row", "result.n == n and len(result.names) == 0", "result.n != n"),
                ("Stack.new", "result.cap == cap", "result.cap > cap"),
                ("Stack.pop", "len(self.items) == max(0, len(old(self.items)) - 1)", "len(self.items) == len(old(self.items)) - 1"),
                ("Stack::pop", "self.cap == old(self.cap)", "len(self.items) == len(old(self.items))")):
            self.assertIsNone(self.ask(name, true), name)
            self.assertEqual((self.ask(name, false) or {}).get("clause"), false, name)

    def test_failures_show_how_the_value_was_made(self):
        f = self.ask("Stack.push", "len(self.items) <= self.cap")
        self.assertTrue(any("::new" in k for k in f["inputs"]["self"]))
        self.assertIn("index out of bounds", self.ask("first")["outcome"])
        self.assertIsNone(self.ask("Stack.top", requires=["len(self.items) > 0"]))
        self.assertIn("overflow", self.ask("total")["outcome"])
        self.assertIn("unwrap", self.ask("pick")["outcome"])

    def test_a_reported_input_fails_again(self):
        lang = langtest.EXTRA["rust"]
        f = self.ask("Stack.top")
        again = langtest.test(lang, TYPES, "Stack.top", {}, given=[[f["inputs"]["self"]]])
        self.assertEqual(again["failure"]["outcome"], f["outcome"])

    def test_what_cannot_be_built_is_said(self):
        for name in ("Secret.open", "Secret.raw"):
            self.assertIn("no values", langtest.test(langtest.EXTRA["rust"], TYPES, name, {})["skipped"])

    def test_methods_in_the_report(self):
        got = project.traced_report(TYPES, "rust", project.source_specs(TYPES, "rust"), 4000)["functions"]
        self.assertEqual(len({e["line"] for e in got}), len(got))
        by = {e["name"]: e for e in got}
        self.assertEqual(by["Stack::push"]["status"], "counterexample_confirmed")
        self.assertEqual((by["row"]["status"], by["Stack::pop"]["status"]), ("tested_no_violation",) * 2)


if __name__ == "__main__":
    unittest.main()
