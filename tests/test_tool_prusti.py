"""The Prusti adapter (ap/engine/toolplugins/prusti.py).

Two parts. The first needs no tool: how clauses are printed for Prusti, and which files are refused.
The second runs Prusti, through project.check_file for functions traced execution leaves open
(functions that write to a slice) and through the adapter directly for the soundness guards.

Prusti 0.3.0 prints no counterexample, so a wrong function is not reported as a failure by this
tool: the tests check that it is not reported as proved and that Prusti's message is passed on.
"""
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import backends, project, universal  # noqa: E402
from ap.engine.toolplugins import prusti  # noqa: E402

TOOL = prusti.BACKEND
FOUND = TOOL.detect()
POSITIVE = ("tool_proved", "paths_proved", "model_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")

SLICES = """
// requires: i < a.len() && j < a.len()
// ensures: a[i] == old(a[j]) && a[j] == old(a[i])
// ensures: a.len() == old(a.len())
fn swap(a: &mut [i32], i: usize, j: usize) {
    let t = a[i];
    a[i] = a[j];
    a[j] = t;
}

// requires: i < a.len() && j < a.len()
// ensures: a[i] == old(a[j]) && a[j] == old(a[i])
fn swap_wrong(a: &mut [i32], i: usize, j: usize) {
    let t = a[i];
    a[i] = a[j];
    a[j] = a[i];
}

// requires: i < a.len()
// ensures: a[i] == old(a[i]) + 1
fn bump(a: &mut [i32], i: usize) {
    a[i] = a[i] + 1;
}

// requires: i < a.len()
// ensures: a[i] == v * v * v * v * v
fn fifth(a: &mut [i32], i: usize, v: i32) {
    a[i] = v;
}

// ensures: forall(k, 0, a.len(), a[k] == 0)
fn zero(a: &mut [i32]) {
    let mut i = 0;
    // invariant: forall(k, 0, i, a[k] == 0)
    while i < a.len() {
        a[i] = 0;
        i += 1;
    }
}
"""


def ask(source, func):
    """The adapter's answer for one function, with the contract as the project passes it."""
    spec = project.source_specs(source, "rust").get(func)
    if spec:
        spec = dict(spec, requires=[universal.c_ops(c) for c in spec.get("requires", [])],
                    ensures=[universal.c_ops(c) for c in spec.get("ensures", [])])
    return TOOL.check(source, "rust", func, spec, {})


class Printing(unittest.TestCase):
    """No tool is run here."""
    ENV = {"x": ("int", "i32"), "n": ("int", "usize"), "i": ("int", "usize"), "u": ("int", "u64"),
           "ok": ("bool",), "a": ("slice", "i32")}

    def out(self, clause, **kw):
        return prusti.Printer(self.ENV, "i32", **kw).clause(universal.c_ops(clause))

    def test_registered_as_a_deductive_adapter(self):
        row = next(b for b in backends.REGISTRY if b.name == "prusti")
        self.assertIs(row, TOOL)
        self.assertTrue(row.adapter)
        self.assertEqual((row.method, row.langs, row.executes_code), (backends.DEDUCTIVE, ("rust",), False))

    def test_same_type_comparison_is_printed_without_casts(self):
        self.assertEqual(self.out("result >= x", post=True), "(result >= x)")
        self.assertEqual(self.out("i < a.len()"), "(i < a.len())")

    def test_arithmetic_is_printed_in_i128(self):
        self.assertEqual(self.out("result == x + 1", post=True), "((result as i128) == ((x as i128) + (1i128)))")

    def test_arithmetic_that_may_leave_i128_is_refused(self):
        # Prusti assumes a specification does not overflow: u64 * u64 can exceed the i128 range
        for clause in ("u * u >= 0", "x * x * x * x * x >= 0"):
            with self.assertRaises(prusti.Untranslatable):
                self.out(clause)
        self.out("x * x * x >= 0")

    def test_an_index_is_guarded_before_it_is_read(self):
        # Prusti assumes every index of a specification is in range: the guard is stated first
        self.assertEqual(self.out("result == a[i]", post=True), "((i < a.len())) && ((result == a[i]))")
        self.assertEqual(self.out("i < a.len() && a[i] > 0"), "((i < a.len()) && (a[i] > 0))")
        self.assertIn("(0i128) <= ((i as i128) - (1i128))", self.out("a[i - 1] > 0"))

    def test_quantifiers(self):
        self.assertEqual(self.out("forall(k, 0, a.len(), result >= a[k])", post=True),
                         "forall(|k: usize| (k < a.len()) ==> (result >= a[k]))")
        self.assertEqual(self.out("exists(k, 0, n, a[k] == x)"),
                         "(forall(|k: usize| (k < n) ==> (k < a.len()))) && (exists(|k: usize| (k < n) && (a[k] == x)))")
        self.assertEqual(self.out("all(a[k] <= x for k in range(len(a)))"),
                         "forall(|k: usize| (k < a.len()) ==> (a[k] <= x))")
        with self.assertRaises(prusti.Untranslatable):      # k is declared usize: x may be negative
            self.out("forall(k, x, n, k >= x)")

    def test_what_cannot_be_stated_exactly_is_refused(self):
        for clause, kw in (("result == x // 2", {"post": True}),        # Rust truncates, the clause floors
                           ("x / 2 > 0", {}), ("x ** 2 > 0", {}), ("old(x) > 0", {}), ("result > 0", {}),
                           ("sum(a) > 0", {}), ("y > 0", {}), ("ok < ok", {}), ("a > 0", {})):
            with self.assertRaises(prusti.Untranslatable, msg=clause):
                self.out(clause, **kw)
        self.assertEqual(self.out("u // 2 <= u"), "(((u as i128) / (2i128)) <= (u as i128))")

    def test_files_outside_the_checked_part_of_rust_are_refused(self):
        head = "// ensures: result >= 0\nfn f(x: i32) -> i32 { %s }\n%s"
        for body, rest in (("x.abs()", ""),                                     # library call: assumed not to panic
                           ("g(x)", "#[trusted]\nfn g(x: i32) -> i32 { 7 }"),
                           ("prusti_assume!(x > 0); x", ""),
                           ("assume(x > 0); x", "fn assume(c: bool) {}"),
                           ("unsafe { g(x) }", "unsafe fn g(x: i32) -> i32 { x }"),
                           ("println!(\"{}\", x); x", ""),
                           ("let v: Vec<i32> = Vec::new(); x", ""),
                           ("std::process::exit(x)", ""),
                           ("(x as f64) as i32", "")):
            with self.assertRaises((prusti.Refused, prusti.Untranslatable), msg=body):
                prusti.Plan(head % (body, rest), "f", {"ensures": ["result >= 0"]})
        self.assertIsNone(TOOL.check(head % ("x.abs()", ""), "rust", "f", {"ensures": ["result >= 0"]}, {})
                          if FOUND else None)

    def test_unreachable_functions_are_blanked_and_the_rest_is_annotated(self):
        src = ("// requires: x < 100\n// ensures: result == x + 1\nfn g(x: i32) -> i32 { x + 1 }\n"
               "fn other(x: i32) -> i32 { x.abs() }\n"
               "// requires: x < 10\n// ensures: result == x + 2\nfn f(x: i32) -> i32 { g(g(x)) }\n")
        plan = prusti.Plan(src, "f", {"requires": ["x < 10"], "ensures": ["result == x + 2"]})
        text = plan.source.decode()
        self.assertEqual(plan.kept, ["g", "f"])
        self.assertNotIn("abs", text)
        self.assertEqual(text.count("\n"), src.count("\n") + 2)         # line numbers are kept
        self.assertIn("#[requires((x < 100))] #[ensures(((result as i128) == ((x as i128) + (1i128))))] fn g", text)
        self.assertIn("#[requires((x < 10))]", text)
        self.assertTrue(text.rstrip().endswith("use prusti_contracts::*;"))

    def test_loop_condition_and_invariants_go_to_the_start_of_the_body(self):
        plan = prusti.Plan(SLICES, "zero", {"ensures": ["forall(k, 0, len(a), a[k] == 0)"]})
        self.assertIn("while i < a.len() { body_invariant!(i < a.len()); body_invariant!((forall(|k: usize| "
                      "(k < i) ==> (k < a.len()))) && (forall(|k: usize| (k < i) ==> (a[k] == 0))));",
                      plan.source.decode())


@unittest.skipUnless(FOUND, "Prusti is not installed (or its toolchain or Java is missing)")
class WithPrusti(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "slices.rs").write_text(SLICES)
            report = project.check_file(d, "slices.rs", fresh=True, backend="prusti")
        cls.fn = {f["name"]: f for f in report["functions"]}

    def test_checks_are_on(self):
        # overflow, index, division, assert and postcondition failures are all reported, and the
        # guard-before-index order is respected, in this installation
        self.assertIsNone(TOOL.checks_active())

    def test_correct_function_is_proved_by_the_tool(self):
        for name in ("swap",):
            f = self.fn[name]
            self.assertEqual(f["status"], "tool_proved", f)
            self.assertEqual(f["backend"]["tool"], "prusti")
            self.assertEqual(f["backend"]["method"], backends.DEDUCTIVE)
            self.assertIn("Termination is not claimed", f["reason"])
        self.assertEqual(self.fn["swap"]["backend"]["translated_contract"]["requires"],
                         ["((i < a.len()) && (j < a.len()))"])

    def test_no_proof_of_a_loop(self):
        # Prusti proves this false contract: 65534 for p = 4294836225. It takes the end of the loop to be unreachable there.
        root = ("// ensures: (result + 1) * (result + 1) > p\npub fn f(p: u32) -> u32 {\n    let mut low: u32 = 0;\n    let mut high: u32 = 65535;\n    while low + 1 < high {\n"
                "        let m = low + (high - low) / 2;\n        if m as u64 * m as u64 <= p as u64 { low = m; } else { high = m; }\n    }\n    low\n}\n")
        for source, name in ((root, "f"), (SLICES, "zero"), ("fn g(x: i32) -> i32 { let mut i = 0; while i < 3 { i += 1; } x }\n// ensures: true\nfn f(x: i32) -> i32 { g(x) }\n", "f")):
            got = ask(source, name)
            self.assertEqual(got["status"], "unsupported", got)
            self.assertIn("loop", got["reason"])

    def test_wrong_function_is_not_proved_and_not_called_a_counterexample(self):
        self.assertEqual(self.fn["swap_wrong"]["status"], "counterexample_confirmed")       # by a real run, before the tool is asked
        got = ask(SLICES, "swap_wrong")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("could not prove 'ensures: a[i] == old(a[j])", got["reason"])
        self.assertIn("not a counterexample", got["reason"])

    def test_overflow_on_machine_integers_blocks_the_proof(self):
        self.assertEqual(self.fn["bump"]["status"], "counterexample_confirmed")
        got = ask(SLICES, "bump")         # a[i] + 1 overflows when a[i] is i32::MAX
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("overflow", got["reason"])

    def test_contract_that_cannot_be_stated_is_not_answered(self):
        f = self.fn["fifth"]        # v^5 does not fit the i128 a specification is evaluated in
        self.assertNotIn(f["status"], POSITIVE)
        self.assertNotEqual((f.get("backend") or {}).get("tool"), "prusti")

    def test_soundness_guards(self):
        cases = {
            # raw Prusti proves this: it assumes a[i] of the specification is in range
            "undefined": "// ensures: result == a[i]\n"
                         "fn f(a: &[i32], i: usize) -> i32 { if i < a.len() { a[i] } else { 0 } }\n",
            # raw Prusti proves this: it assumes x + 1 does not overflow, which gives x < i32::MAX
            "overflow": "// ensures: x + 1 > x ==> result < 2147483647\nfn f(x: i32) -> i32 { x }\n",
            "vacuous": "// requires: x > 5 && x < 3\n// ensures: result == 7\nfn f(x: i32) -> i32 { x }\n",
            "diverges": "// ensures: result == 5\nfn f(x: i32) -> i32 { loop { } }\n",
            # the callee has no contract and overflows for some input
            "callee": "fn g(x: i32) -> i32 { x + 1 }\n"
                      "// requires: x < 10\n// ensures: result == x + 1\nfn f(x: i32) -> i32 { g(x) }\n",
            "modular": "// requires: x < 100\n// ensures: result == x + 1\nfn g(x: i32) -> i32 { x + 1 }\n"
                       "fn unrelated(x: i32) -> i32 { x + 1 }\n"
                       "// requires: x < 10\n// ensures: result == x + 2\nfn f(x: i32) -> i32 { g(g(x)) }\n",
        }
        with ThreadPoolExecutor(3) as pool:
            got = dict(zip(cases, pool.map(lambda s: ask(s, "f"), cases.values())))
        self.assertEqual(got.pop("diverges")["status"], "unsupported")
        for name in ("undefined", "overflow", "vacuous", "callee"):
            self.assertEqual(got[name]["status"], "inconclusive", (name, got[name]))
        self.assertIn("could not prove 'ensures: result == a[i]'", got["undefined"]["reason"])
        self.assertIn("ensures(false)", got["vacuous"]["reason"])
        self.assertIn("in g", got["callee"]["reason"])
        self.assertEqual(got["modular"]["status"], "tool_proved", got["modular"])
        self.assertEqual(got["modular"]["functions_verified"], ["g", "f"])


if __name__ == "__main__":
    unittest.main()
