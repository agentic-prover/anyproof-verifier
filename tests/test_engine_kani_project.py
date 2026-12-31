"""Kani on functions inside a crate: what is reached, what is claimed, and attacks on the claims."""
import os
import shutil
import tempfile
import unittest

from ap.engine import backends, kani_project, project, rust_builds, universal

READY = bool(backends.find_tool("cargo-kani") and backends.find_tool("cargo"))
PASS = ("tool_proved", "bounded_proof", "bounded_no_violation")
FAIL = ("potential_counterexample", "counterexample_confirmed")


def crate(d, files, manifest="", name="sample"):
    files = dict({"Cargo.toml": '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2021"\n%s' % (name, manifest)}, **files)
    for f, text in files.items():
        full = os.path.join(d, f)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w") as fh:
            fh.write(text)


def ask(path, only=None, options=None):
    with open(path) as fh:
        text = fh.read()
    wanted = {}
    for f in kani_project.listed(text):
        if only is None or f["name"] in only:
            spec = project.spec_above(text.split("\n"), f["line"], "rust")
            wanted[f["name"]] = {k: [universal.c_ops(c) for c in v] for k, v in spec.items()} or None
    return kani_project.check_many(path, wanted, options)


def snapshot(d):
    return {os.path.join(b, f): open(os.path.join(b, f), "rb").read() for b, _, fs in os.walk(d) for f in fs}


class Case(unittest.TestCase):
    def same(self, got, want):
        for name, status in want.items():
            with self.subTest(name):
                self.assertIn(got[name]["status"], status if isinstance(status, tuple) else (status,), got[name])

    def tried(self, files, want, file="src/lib.rs", manifest="", options=None):
        with tempfile.TemporaryDirectory() as d:
            crate(d, files, manifest)
            before = snapshot(d)
            got = ask(os.path.join(d, file), None, options or {"tests": False})
            self.assertEqual(before, snapshot(d), "the project was written to")
        self.same(got, want)
        return got


LIB = r'''#![forbid(unsafe_code)]
#![deny(missing_docs, missing_debug_implementations)]
//! A crate.
mod inner;
use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};
/// p
#[derive(Debug)]
pub struct Open { /// a
    pub a: u32, /// b
    pub b: u8 }
#[derive(Debug)]
struct Small { n: u32 }
macro_rules! twice { ($e:expr) => { $e.wrapping_mul(2) } }
impl Small {
    fn new(n: u32) -> Option<Small> { if n < 10 { Some(Small { n }) } else { None } }
    fn next(&self) -> u32 { self.n + 1 }
    fn under(&self) -> u32 { 100 / (5 - self.n) }
    // ensures: result >= 1
    fn plus(&self, k: u8) -> u8 { k / 2 + 1 }
}
impl fmt::Display for Small { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("q") } }
impl Open { fn sum(&self) -> u32 { self.a + self.b as u32 } fn wrap(self) -> u32 { twice!(self.a) } }
fn first(s: &str) -> char { s.chars().next().unwrap() }
fn len<T: AsRef<[u8]>>(t: T) -> usize { t.as_ref().len() }
fn call(f: impl Fn(u8) -> u8, x: u8) -> u8 { f(x) }
fn cell(c: &std::cell::Cell<u8>) -> u8 { c.get() }
fn time() -> bool { std::time::Instant::now().elapsed().as_secs() > 3 }
// requires: a > 3 && a < 2
// ensures: result == 1
fn never(a: u8) -> u8 { a }
// requires: a < 100
// ensures: result == a + 1
fn inc(a: u8) -> u8 { a + 1 }
// ensures: result == a + 1
fn inc_wrong(a: u8) -> u8 { a.wrapping_add(1) }
// ensures: result == a
fn slow(a: u8) -> u8 { let mut i = 0; while i < a { i += 1 } i }
// ensures: result == 0
fn late(a: u8) -> u8 { let mut i = 0; while i < a { i += 1 } (i == 40) as u8 }
// ensures: result == 0
fn counted() -> u32 { SEEN.load(Ordering::SeqCst) }
static SEEN: AtomicU32 = AtomicU32::new(0);
// ensures: len(s) < 5
fn unsaid(s: &[u8]) -> u8 { 1 }
// ensures: result <= 4
fn short(s: &[u8]) -> usize { s.len() }
fn forever(a: u8) -> u8 { loop { std::hint::black_box(a); } }
fn stops(a: u8) -> u8 { panic!("{}", a) }
unsafe fn reads(p: &[u8], i: usize) -> u8 { *p.get(i).unwrap() }
async fn later() {}
trait T { fn given(&self) -> u8 { 1 } }
fn eight(v: &Vec<u8>) -> u8 { if v.len() == 4 && v[0] == 7 && v[3] == 9 { panic!() } 1 }
fn text(v: String) -> u8 { if v.len() == 3 && v.starts_with('a') { panic!() } 1 }
'''
INNER = r'''use super::*;
pub(crate) enum E<'a> { A(&'a [u8]), B { x: Option<Open> }, C }
impl<'a> E<'a> { fn n(&self) -> usize { match self { E::A(s) => s.len(), E::B { x } => x.as_ref().map_or(0, |p| p.b as usize), E::C => 1 } } }
mod deep { pub struct D(u8); impl D { fn d(&self, o: &super::Open) -> u32 { self.0 as u32 + o.a / 2 } } }
struct List { v: u8, next: Option<Box<List>> }
impl List { fn head(&self) -> u8 { self.v } }
'''


@unittest.skipUnless(READY, "cargo-kani is not installed")
class InACrate(Case):
    def test_what_is_reached_and_what_is_claimed(self):
        got = self.tried({"src/lib.rs": LIB, "src/inner.rs": INNER}, {
            "Small::new": "tool_proved", "Small::next": "bounded_no_violation", "Small::under": FAIL, "Small::plus": "tool_proved",
            "Small::fmt": "bounded_no_violation", "Open::sum": FAIL, "Open::wrap": "tool_proved", "first": "counterexample_confirmed",
            "len": "bounded_no_violation", "call": "bounded_no_violation", "cell": "bounded_no_violation", "time": "inconclusive",
            "never": "inconclusive", "inc": "tool_proved", "inc_wrong": "counterexample_confirmed", "slow": "bounded_no_violation",
            "late": "bounded_no_violation", "counted": "inconclusive", "unsaid": "bounded_no_violation", "short": "bounded_no_violation",
            "forever": "inconclusive", "stops": FAIL, "reads": "inconclusive", "later": "inconclusive", "T::given": "inconclusive",
            "eight": "counterexample_confirmed", "text": "counterexample_confirmed"}, options={"tests": False, "timeout": 90})
        for name in ("short", "unsaid"):        # both are false for five elements: the bound has to be said
            self.assertIn("not a proof", got[name]["reason"])
            self.assertIn("at most 4 elements", got[name]["reason"])
        self.assertIn("T is &[u8]", got["len"]["reason"])
        self.assertIn("a later call may meet", got["counted"]["reason"])
        self.assertIn("no input that meets", got["never"]["reason"])
        self.assertEqual(got["inc_wrong"]["failures"][0]["values"], {"a": "255"})

    def test_a_file_that_is_not_the_root(self):
        self.tried({"src/lib.rs": LIB, "src/inner.rs": INNER}, {"E::n": "bounded_no_violation", "D::d": "tool_proved", "List::head": "inconclusive"},
                   "src/inner.rs")

    def test_what_kani_leaves_open_is_run_on_inputs_made_by_chance(self):
        lib = """fn deep(s: &str) -> usize { let mut v: Vec<String> = Vec::new(); for w in s.split('-') { v.push(w.to_uppercase()); }
    let j = v.join("+"); if s.len() == 3 { panic!("found") } j.len() }
fn fine(s: &str) -> String { let mut v: Vec<String> = Vec::new(); for w in s.split('-') { v.push(w.to_uppercase()); } v.join("+") }
fn removes(s: &str) -> bool { let mut v: Vec<String> = Vec::new(); for w in s.split('-') { v.push(w.to_uppercase()); } std::fs::remove_file(v.join("+")).is_ok() }
"""
        late = "// ensures: result == 0\nfn late(a: u8) -> u8 { let mut i = 0; while i < a { i += 1 } (i == 40) as u8 }\n"     # behind Kani's bound
        self.tried({"src/lib.rs": late}, {"late": "counterexample_confirmed"}, options={"timeout": 20})
        got = self.tried({"src/lib.rs": lib}, {"deep": "counterexample_confirmed", "fine": "inconclusive"}, options={"timeout": 6})
        self.assertIn("by chance", got["deep"]["failures"][0]["reason"])
        self.assertGreater(got["fine"]["tests"]["inputs"], 50)
        self.assertIn("no proof", got["fine"]["reason"])
        self.assertNotIn("tests", got["removes"])           # it reaches the operating system: never run

    def test_a_failure_that_takes_kani_minutes(self):
        """Kani alone needs about nine minutes for this one; the inputs made by chance find it when Kani's time is over."""
        lib = '''fn accent(v: &str) -> &str { if v.is_empty() { "" } else { &v[1..] } }\n'''
        got = self.tried({"src/lib.rs": lib}, {"accent": "counterexample_confirmed"}, options={"timeout": 15})
        self.assertIn("char boundary", got["accent"]["failures"][0]["reason"])

    def test_programs_that_may_be_run(self):
        ok = 'f /* _RNv1 */\n  CALL x := __rust_alloc(1)\n CALL _RNv3(2)\n END_FUNCTION\n'
        self.assertTrue(kani_project.harmless(ok))
        for bad in ("", ok + " CALL y := unlink(p)\n", ok + ' ASSERT false // call to foreign "C" function `write` is not currently supported by Kani.\n',
                    ok + " ASSERT false // InlineAsm is not currently supported by Kani.\n", ok + " CALL system(p)\n"):
            self.assertFalse(kani_project.harmless(bad), bad)

    def test_a_module_declared_for_each_setting_of_a_feature(self):
        got = self.tried({"src/lib.rs": '#[cfg(feature = "open")]\npub mod far;\n#[cfg(not(feature = "open"))]\nmod far;\n',
                          "src/far.rs": "// ensures: result == 1\nfn f() -> u8 { 1 }\n"}, {"f": "tool_proved"}, "src/far.rs", "[features]\nopen = []\n")
        self.assertNotIn("feature open", got["f"]["reason"])

    def test_a_program_a_workspace_and_another_package(self):
        files = {"Cargo.toml": '[workspace]\nmembers = ["one", "two"]\nresolver = "2"\n',
                 "one/Cargo.toml": '[package]\nname = "one"\nversion = "0.1.0"\nedition = "2018"\n[dependencies]\ntwo = { path = "../two" }\n[dev-dependencies]\nnot-there = "9"\n',
                 "one/src/main.rs": "// ensures: result == 5\nfn f() -> u8 { two::five() }\nfn g(b: &two::Big) -> usize { 10 / (4 - b.n()) }\nfn main() {}\n",
                 "two/Cargo.toml": '[package]\nname = "two"\nversion = "0.1.0"\n', "two/src/lib.rs":
                 "pub fn five() -> u8 { 5 }\npub struct Big { v: Vec<u8> }\nimpl From<Vec<u8>> for Big { fn from(v: Vec<u8>) -> Big { Big { v: v } } }\n"
                 "impl Default for Big { fn default() -> Big { Big { v: Vec::new() } } }\nimpl Big { pub fn n(&self) -> usize { self.v.len() } }\n"}
        self.tried(files, {"f": "tool_proved", "g": "potential_counterexample"}, "one/src/main.rs")

    def test_a_crate_with_a_module_kani(self):
        text = "mod kani { pub fn any() -> u8 { 3 } }\n// ensures: result == 3\nfn f() -> u8 { kani::any() }\n%s"
        self.tried({"src/lib.rs": text % ""}, {"f": "tool_proved"})
        # Kani's own form of panic! asks for a name in that module: nothing compiles, nothing is claimed
        self.tried({"src/lib.rs": text % "fn g() { panic!() }\n"}, {"f": "inconclusive", "g": "inconclusive"})

    def test_what_cannot_be_built(self):
        self.tried({"src/lib.rs": "fn f() -> u8 { nothing() }\n"}, {"f": "inconclusive"})
        self.tried({"src/lib.rs": "fn f() -> u8 { 1 }\n"}, {"f": "inconclusive"}, manifest='[dependencies]\nno-such-package-here = "1"\n')
        self.tried({"src/lib.rs": "fn f() -> u8 { 1 }\n", "build.rs": "fn main() { panic!() }\n"}, {"f": "inconclusive"})
        self.tried({"src/lib.rs": "\n", "src/lost.rs": "fn f() -> u8 { 1 }\n"}, {"f": "inconclusive"}, "src/lost.rs")

    def test_the_file_changes_between_checks(self):
        with tempfile.TemporaryDirectory() as d:
            for body, status in (("1", "tool_proved"), ("2", FAIL), ("1", "tool_proved")):
                crate(d, {"src/lib.rs": "// ensures: result == 1\nfn f() -> u8 { %s }\n" % body})
                os.utime(os.path.join(d, "src/lib.rs"), (1, 1))         # an old file put back
                self.same(ask(os.path.join(d, "src/lib.rs")), {"f": status})

    def test_through_the_report(self):
        text = ("struct A { n: u8 }\nimpl A {\n    // ensures: result == 5\n    fn five(&self) -> u8 { far::five() }\n    fn add(&self, k: u8) -> u8 { k + 1 }\n}\n"
                "mod far;\n// ensures: result == 5\nfn f() -> u8 { far::five() }\nstatic mut N: u8 = 0;\n// ensures: result == 0\nfn g() -> u8 { unsafe { N } }\n")
        with tempfile.TemporaryDirectory() as d:
            crate(d, {"src/lib.rs": text, "src/far.rs": "pub fn five() -> u8 { 5 }\n"})
            got = {e["name"]: e for e in project.check_file(d, "src/lib.rs", backend="kani")["functions"]}
            self.same(got, {"A::five": "bounded_no_violation", "A::add": FAIL, "f": "bounded_no_violation", "g": ("unsupported", "inconclusive")})
            self.assertEqual(got["f"]["backend"]["tool"], "kani")
            self.assertIn("no proof here: the name far::five", got["f"]["reason"])      # code of another file is not looked through
            self.assertTrue(project.check_file(d, "src/lib.rs", backend="kani").get("reused"))
            crate(d, {"src/far.rs": "pub fn five() -> u8 { 6 }\n"})       # another file of the crate: the stored proof is not shown again
            got = {e["name"]: e for e in project.check_file(d, "src/lib.rs", backend="kani")["functions"]}
            self.same(got, {"A::five": FAIL, "f": FAIL})

    def test_a_file_without_a_crate_is_asked_as_before(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.rs"), "w") as fh:
                fh.write("fn f(a: u8) -> u8 { a.saturating_add(1) }\n")
            self.assertFalse(backends.Kani().in_project("rust", os.path.join(d, "a.rs")))


def switch(cond):
    """Functions that give 1 in the build Kani makes and 2 in the other one, by code in every place."""
    on, off = "#[cfg(%s)] " % cond, "#[cfg(not(%s))] " % cond
    return {"src/lib.rs": """mod other;
use other::*;
%(on)sfn callee() -> u8 { 1 }
%(off)sfn callee() -> u8 { 2 }
%(on)sconst LIMIT: u8 = 1;
%(off)sconst LIMIT: u8 = 2;
%(on)smacro_rules! pick { () => { 1 } }
%(off)smacro_rules! pick { () => { 2 } }
struct Held(u8);
%(on)simpl Default for Held { fn default() -> Held { Held(1) } }
%(off)simpl Default for Held { fn default() -> Held { Held(2) } }
// ensures: result == 1
fn inside() -> u8 { if cfg!(%(c)s) { 1 } else { 2 } }
// ensures: result == 1
fn statement() -> u8 { %(on)sreturn 1; #[allow(unreachable_code)] 2 }
// ensures: result == 1
fn called() -> u8 { callee() }
// ensures: result == 1
fn constant() -> u8 { LIMIT }
// ensures: result == 1
fn made() -> u8 { pick!() }
// ensures: result == 1
fn typed() -> u8 { std::mem::size_of::<Shape>() as u8 }
// ensures: result == 1
fn default() -> u8 { Held::default().0 }
// ensures: result == 1
fn far() -> u8 { far_away() }
// ensures: result == 1
fn steady() -> u8 { 1 }
""" % dict(on=on, off=off, c=cond), "src/other.rs": """%spub struct Shape(u8);
%spub struct Shape(u16);
pub fn far_away() -> u8 { deeper::value() }
mod deeper { pub fn value() -> u8 { if cfg!(%s) { 1 } else { 2 } } }
""" % (on, off, cond)}


NAMES = ("inside", "statement", "called", "constant", "made", "typed", "default", "far")


@unittest.skipUnless(READY, "cargo-kani is not installed")
class AnotherBuild(Case):
    def none_passes(self, files, names=NAMES, manifest=""):
        got = self.tried(files, {"steady": "tool_proved"}, manifest=manifest)
        for n in names:
            with self.subTest(n):
                self.assertNotIn(got[n]["status"], PASS, got[n])
        return got

    def test_kani(self):
        self.none_passes(switch("kani"))

    def test_debug_assertions(self):
        self.none_passes(switch("debug_assertions"))

    def test_a_test_build(self):
        self.none_passes(switch("not(test)"))

    def test_what_a_test_build_adds_or_runs_unseen(self):
        got = self.none_passes({"src/lib.rs": """mod far;
use far::*;
struct Table { n: u8 }
trait Size { fn size(&self) -> u8; }
impl Size for Table { fn size(&self) -> u8 { 1 } }
#[cfg(test)]
impl Table { fn size(&self) -> u8 { 2 } fn extra(&self) -> u8 { 2 } }
impl std::ops::Deref for Boxed { type Target = Inner; fn deref(&self) -> &Inner { &self.0 } }
struct Inner { a: u8 }
impl Inner { fn get(&self) -> u8 { 1 } }
struct Boxed(Inner);
#[cfg(test)]
impl Boxed { fn get(&self) -> u8 { 2 } }
type Other = Named;
struct Named { a: u8 }
impl Other { fn one(&self) -> u8 { if cfg!(test) { 2 } else { 1 } } }
struct Held<'a>(&'a mut u8);
#[cfg(test)]
impl<'a> Drop for Held<'a> { fn drop(&mut self) { *self.0 = 2; } }
const fn early() -> u8 { if cfg!(test) { 2 } else { 1 } }
const EARLY: u8 = early();
struct Valid { n: u8 }
impl Valid {
    fn checked(&self) -> u8 { self.valid(); 1 }
    #[cfg(not(test))] fn valid(&self) {}
    #[cfg(test)] fn valid(&self) { panic!() }
    // ensures: result == 1
    fn plain(&self) -> u8 { 1 }
}
// ensures: result == 1
fn shadowed() -> u8 { Table { n: 0 }.size() }
// ensures: result == 1
fn through() -> u8 { Boxed(Inner { a: 0 }).get() }
// ensures: result == 1
fn alias() -> u8 { Named { a: 0 }.one() }
// ensures: result == 1
fn dropped() -> u8 { let mut n = 1; { Held(&mut n); } n }
// ensures: result == 1
fn compiler() -> u8 { EARLY }
// ensures: result == 1
fn array() -> u8 { [0u8; early() as usize].len() as u8 }
// ensures: result == 1
fn valid() -> u8 { Valid { n: 0 }.checked() }
// ensures: result == 1
fn imported() -> u8 { pick() }
#[cfg(test)]
use far::two::pick;
// ensures: result == 1
fn steady() -> u8 { 1 }
""", "src/far.rs": "pub fn pick() -> u8 { 1 }\npub mod two { pub fn pick() -> u8 { 2 } }\n"},
                               ("shadowed", "through", "alias", "dropped", "compiler", "array", "valid", "imported"))
        self.assertEqual(got["Valid::plain"]["status"], "tool_proved", got["Valid::plain"])     # what it does not run does not count

    def test_modules_of_tests_made_by_a_macro(self):
        self.none_passes({"src/lib.rs": """macro_rules! make { ($n:ident, $t:ident, $v:expr) => {
    fn $n() -> u8 { $v }
    #[cfg(test)] mod $t { fn a() { assert!(super::$n() == $v); } }
} }
macro_rules! drops { ($t:ident) => { #[cfg(test)] mod $t { impl Drop for super::S { fn drop(&mut self) { panic!() } } } } }
make!(one, t1, 1);
drops!(t2);
struct S;
// ensures: result == 1
fn steady() -> u8 { one() }
// ensures: result == 1
fn dropped() -> u8 { let _s = S; 1 }
"""}, ("dropped",))

    def test_the_way_of_panicking(self):
        self.none_passes(switch('panic = "abort"'))

    def test_the_environment_and_the_place(self):
        self.none_passes({"src/lib.rs": """macro_rules! at { () => { line!() } }
// ensures: result == 2
fn line() -> u32 { at!() }
use at as place;
// ensures: result == 2
fn renamed() -> u32 { place!() }
// ensures: result == 4
fn caller() -> u32 { std::panic::Location::caller().line() }
// ensures: result == 1
fn asks() -> u8 { if option_env!("SOME_SWITCH").is_none() { 1 } else { 2 } }
// ensures: result == 10
fn file() -> usize { file!().len() }
// ensures: result == 1
fn steady() -> u8 { if env!("CARGO_PKG_NAME").len() == 6 { 1 } else { 2 } }
"""}, ("line", "renamed", "asks", "file", "caller"))

    def test_a_build_script(self):
        lib = "// ensures: result == 1\nfn f() -> u8 { if cfg!(fast) { 1 } else { 2 } }\n// ensures: result == 1\nfn g() -> u8 { 1 }\n"
        self.tried({"src/lib.rs": lib, "build.rs": 'fn main() { println!("cargo:rustc-cfg=fast"); }\n'}, {"f": "tool_proved", "g": "tool_proved"})
        self.tried({"src/lib.rs": lib, "build.rs": 'fn main() { if std::env::var("PROFILE").unwrap() == "debug" { println!("cargo:rustc-cfg=fast"); } }\n'},
                   {"f": "inconclusive"})
        self.tried({"src/lib.rs": lib, "build.rs": 'fn main() { if std::env::var_os("CARGO_ENCODED_RUSTFLAGS").map_or(false, |x| x.len() > 40) { println!("cargo:rustc-cfg=fast"); } }\n'},
                   {"f": "inconclusive"})
        # two compilers, two answers: whatever the script looks at
        self.tried({"src/lib.rs": lib, "build.rs": 'fn main() { if std::env::var("RUSTC").unwrap().contains("kani") { println!("cargo:rustc-cfg=fast"); } }\n'},
                   {"f": "inconclusive"})

    def test_debug_assertions_that_hold(self):
        self.tried({"src/lib.rs": """// ensures: result <= 127
fn half(a: u8) -> u8 { let r = a / 2; debug_assert!(r < 128); r }
fn moves(mut a: &[u8]) -> u8 { debug_assert!({ a = &[1]; true }); a[0] }
#[cfg_attr(test, derive(Debug))]
struct S { pub a: u8 }
impl S { fn get(&self) -> u8 { self.a } }
#[cfg(test)]
mod tests { fn get() {} }
"""}, {"half": "tool_proved", "moves": ("inconclusive",) + FAIL, "S::get": "tool_proved"})

    def test_the_projects_own_stubs_and_settings(self):
        self.none_passes({"src/lib.rs": """
#[cfg_attr(kani, kani::requires(a < 10))]
#[cfg_attr(kani, kani::ensures(|r| *r == 1))]
fn stated(a: u8) -> u8 { if a < 10 { 1 } else { 2 } }
// ensures: result == 1
fn uses(a: u8) -> u8 { stated(a) }
fn adds(a: u8) -> u8 { a + 1 }
fn goes(a: &[u8]) -> u8 { let mut n = 0u8; for _ in 0..9 { n += 1; } n + a.len() as u8 }
pub struct Lim { pub a: u8 }
#[cfg(kani)] impl kani::Arbitrary for Lim { fn any() -> Self { Lim { a: 1 } } }
// ensures: result == 1
fn lim(l: &Lim) -> u8 { l.a }
#[cfg(kani)]
mod proofs {
    use super::*;
    fn one(_: u8) -> u8 { 1 }
    #[kani::proof] #[kani::stub(stated, one)] fn p() { assert!(uses(kani::any()) == 1); }
    #[kani::proof_for_contract(stated)] fn q() { stated(kani::any()); }
    impl Drop for Lim { fn drop(&mut self) {} }
}
// ensures: result == 1
fn steady() -> u8 { 1 }
"""}, ("uses", "adds", "lim"), '[package.metadata.kani.flags]\nno-overflow-checks = true\nstubbing = true\ndefault-unwind = 2\n[package.metadata.kani.unstable]\nstubbing = true\n')


@unittest.skipUnless(READY, "Kani is not installed")
class FalseForOneInputOrALaterCall(Case):
    def test_all_of_them(self):
        self.tried({"src/lib.rs": """use std::sync::atomic::{AtomicI32, Ordering::SeqCst};
static N: AtomicI32 = AtomicI32::new(0);
static STEP: i32 = 3;
// ensures: result == 0
pub fn later(b: i32) -> i32 { let _ = b; N.fetch_add(1, SeqCst) }
// ensures: result == 3
pub fn fixed(b: i32) -> i32 { let _ = b; STEP }
// ensures: result == 0
pub fn cast(b: i32) -> i32 { if b == 48271903 && (3e10 + (b - 48271903) as f64) as i32 == i32::MAX { 1 } else { 0 } }
// ensures: result == 0
pub fn whole(b: i32) -> i32 { ((b as i64) - (b as i64)) as i32 }
"""}, {"later": ("inconclusive",) + FAIL, "fixed": PASS, "cast": ("inconclusive",) + FAIL, "whole": PASS})


SLICES = """
// requires: all(a[i] <= a[i + 1] for i in range(0, a.len() - 1))
// ensures: all(a[i] < key for i in range(0, result)) && all(a[i] >= key for i in range(result, a.len()))
pub fn first(a: &[i8], key: i8) -> usize { let mut k = 0; while k < a.len() && a[k] < key { k += 1; } k }
// ensures: all(a[i] < key for i in range(0, result)) && all(a[i] >= key for i in range(result, a.len()))
pub fn unsorted(a: &[i8], key: i8) -> usize { let mut k = 0; while k < a.len() && a[k] < key { k += 1; } k }
// ensures: a.len() < 1 || a[0] == 0
pub fn clear(a: &mut [i8]) { for x in a.iter_mut() { *x = 0; } }
// ensures: a.len() < 1 || a[0] == 0
pub fn clear_rest(a: &mut [i8]) { for x in a.iter_mut().skip(1) { *x = 0; } }
// ensures: any(a[i] == 5 for i in range(0, 2)) || true
pub fn beyond(a: &[i8]) -> bool { a.is_empty() }
// ensures: a[0 - 1] == 0 || true
pub fn before(a: &[i8]) -> bool { a.is_empty() }
// ensures: all(i >= 0 for i in range(0, 1000))
pub fn never_evaluated(x: i8) -> i8 { x }
// ensures: old(a[0]) == a[0]
pub fn entry(a: &mut [i8]) { }
// ensures: result <= s.len()
pub fn text(s: &str) -> usize { s.trim_end().len() }
"""


@unittest.skipUnless(READY, "cargo-kani is not installed")
class Slices(Case):
    def test_lengths_elements_and_ranges(self):
        b, no, bad = "bounded_no_violation", "inconclusive", "counterexample_confirmed"
        got = self.tried({"src/lib.rs": SLICES}, {"first": b, "unsorted": bad, "clear": b, "clear_rest": bad, "beyond": no, "before": no,
                                                  "never_evaluated": no, "entry": no, "text": b})
        if got:
            self.assertIn("evaluated to their end", got["never_evaluated"]["reason"])


class Versions(unittest.TestCase):
    def test_casts_of_numbers_out_of_range(self):
        for v, bad in {"0.67.0": True, "0.68.1": True, "0.69.0": False, "1.0": False, "": True, None: True}.items():
            self.assertEqual(bad, backends.Kani.cuts_floats(v), v)


class Reading(unittest.TestCase):
    def test_cfg_of_kani_is_taken_out(self):
        text = 'let a = "cfg(kani)"; // cfg(kani)\n#[cfg(all(kani, x))] #[cfg_attr(kani, kani::proof)] mod kani {}\ncfg!(not(kani))'
        got = rust_builds.without_kani(text)
        self.assertEqual(len(got), len(text))
        self.assertEqual(got.count("ap_x"), 3)
        self.assertIn('"cfg(kani)"; // cfg(kani)', got)
        self.assertIn("mod kani {}", got)

    def test_code_for_kani_in_a_dependency(self):
        self.assertTrue(rust_builds.harmless("#[cfg(kani)]\nmod proofs { use super::*; impl kani::Arbitrary for X {} fn a() {} }\n#[cfg(kani)] impl kani::Arbitrary for Y {}"))
        for bad in ("#[cfg(not(kani))] fn a() {}", "#[cfg(kani)] fn a() {}", "#[cfg(kani)] mod p { impl Drop for super::X {} }", "fn f() { if cfg!(kani) {} }",
                    "#[cfg(kani)] mod p;", "struct A { #[cfg(kani)] b: u8 }"):
            self.assertFalse(rust_builds.harmless(bad), bad)

    def test_names(self):
        got = [f["name"] for f in kani_project.listed("struct A; impl A { fn n() {} } impl X for A { fn n() {} } mod m { fn n() {} } #[test] fn t() {} "
                                                      "#[cfg(test)] mod tests { fn u() {} } #[cfg(any(test, feature = \"a\"))] fn both() {}")]
        self.assertEqual(got, ["A::n", "<A as X>::n", "m::n", "both"])


if __name__ == "__main__":
    unittest.main()
