"""Tests of the general engine (typed CFG, VC generation, invariant inference).

Three kinds of test:
  * expected verdicts on small programs in all five languages;
  * language semantics that must differ (the same text means different things);
  * a mutation campaign: every mutant the engine still reports as proved is
    executed on random inputs in the reference interpreter, and any violation
    is a false proof.
"""
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine.spec import SpecError
from ap.engine import ir, vc
from ap.engine.api import verify_source, lower_module, build_spec


def status(report, name):
    return next(f for f in report["functions"] if f["name"] == name)


def prop(entry, pid):
    return next(p for p in entry["properties"] if p["id"] == pid)


PY = '''
def largest(a: list[int]) -> int:
    m = a[0]
    for x in a:
        if x > m:
            m = x
    return m

def tri(n: int) -> int:
    s = 0
    i = 0
    while i < n:
        i += 1
        s += i
    return s

def first_neg(a: list[int]) -> int:
    i = 0
    while True:
        if i >= len(a):
            break
        if a[i] >= 0:
            i += 1
            continue
        return i
    return -1

def clamp(x: int, lo: int, hi: int) -> int:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x

def clamp_all(a: list[int], lo: int, hi: int) -> None:
    i = 0
    while i < len(a):
        a[i] = clamp(a[i], lo, hi)
        i += 1

def zeros(n: int) -> list[int]:
    out = [0] * n
    return out
'''
PY_SPEC = {
    "largest": {"requires": ["len(a) > 0"],
                "ensures": ["forall(k, 0, len(a), a[k] <= result)", "exists(k, 0, len(a), a[k] == result)"]},
    "tri": {"requires": ["n >= 0"], "ensures": ["result == n * (n + 1) // 2"]},
    "first_neg": {"ensures": ["result == -1 or (0 <= result < len(a) and a[result] < 0)",
                              "result == -1 ==> forall(k, 0, len(a), a[k] >= 0)"]},
    "clamp": {"requires": ["lo <= hi"], "ensures": ["lo <= result <= hi", "(lo <= x <= hi) ==> result == x"]},
    "clamp_all": {"requires": ["lo <= hi"], "ensures": ["forall(k, 0, len(a), lo <= a[k] <= hi)"]},
    "zeros": {"requires": ["n >= 0"], "ensures": ["len(result) == n", "forall(k, 0, n, result[k] == 0)"]},
}
C_SRC = '''
int mid(int lo, int hi) { return lo + (hi - lo) / 2; }
void reverse(int *a, int n) {
    int i = 0, j = n - 1;
    while (i < j) { int t = a[i]; a[i] = a[j]; a[j] = t; i++; j--; }
}
int count_below(const int *a, int n, int limit) {
    int c = 0;
    for (int i = 0; i < n; i++) { if (a[i] < limit) c++; }
    return c;
}
unsigned umax(unsigned a, unsigned b) { return a > b ? a : b; }
'''
C_SPEC = {
    "mid": {"requires": ["0 <= lo <= hi"], "ensures": ["lo <= result <= hi"]},
    "reverse": {"requires": ["0 <= n", "len(a) >= n"], "ensures": ["forall(k, 0, n, a[k] == old(a[n - 1 - k]))"]},
    "count_below": {"requires": ["0 <= n", "len(a) >= n"], "ensures": ["0 <= result <= n"]},
    "umax": {"ensures": ["result >= a", "result >= b", "result == a or result == b"]},
}
JAVA_SRC = '''
class S {
    static int find(int[] a, int key) {
        int lo = 0, hi = a.length - 1;
        while (lo <= hi) {
            int m = lo + (hi - lo) / 2;
            if (a[m] == key) return m;
            if (a[m] < key) lo = m + 1; else hi = m - 1;
        }
        return -1;
    }
    static long total(int[] a) {
        long s = 0;
        for (int x : a) { s += x; }
        return s;
    }
    static int[] doubled(int[] a) {
        int[] out = new int[a.length];
        for (int i = 0; i < a.length; i++) { out[i] = a[i] * 2; }
        return out;
    }
}
'''
JAVA_SPEC = {
    "find": {"requires": ["nonnull(a)"], "ensures": ["result == -1 or (0 <= result < len(a) and a[result] == key)"]},
    "total": {"requires": ["nonnull(a)"]},
    "doubled": {"requires": ["nonnull(a)"], "ensures": ["len(result) == len(a)"]},
}
RUST_SRC = '''
fn fill(a: &mut [i32], v: i32) {
    let mut i = 0;
    while i < a.len() {
        a[i] = v;
        i += 1;
    }
}
fn saturating_inc(x: u8) -> u8 {
    if x == 255 { 255 } else { x + 1 }
}
fn count_zero(a: &[u64]) -> usize {
    let mut c: usize = 0;
    for i in 0..a.len() {
        if a[i] == 0 { c += 1; }
    }
    c
}
'''
RUST_SPEC = {
    "fill": {"ensures": ["forall(k, 0, len(a), a[k] == v)"]},
    "saturating_inc": {"ensures": ["result >= x", "result <= x + 1"]},
    "count_zero": {"ensures": ["result <= len(a)"]},
}
CPP_SRC = '''
#include <vector>
#include <cstddef>
void copy(std::vector<int>& dst, const std::vector<int>& src) {
    for (std::size_t i = 0; i < src.size(); ++i) dst[i] = src[i];
}
long sum_at(const std::vector<long>& v, std::size_t i, std::size_t j) {
    return v.at(i) / 2 + v.at(j) / 2;
}
bool all_positive(const int* a, int n) {
    for (int i = 0; i < n; ++i) { if (a[i] <= 0) return false; }
    return true;
}
'''
CPP_SPEC = {
    "copy": {"requires": ["len(dst) >= len(src)"], "ensures": ["forall(k, 0, len(src), dst[k] == old(src[k]))"]},
    "sum_at": {"requires": ["i < len(v)", "j < len(v)"]},
    "all_positive": {"requires": ["0 <= n", "len(a) >= n"], "ensures": ["result ==> forall(k, 0, n, a[k] > 0)"]},
}
SUITES = [("python", PY, PY_SPEC), ("c", C_SRC, C_SPEC), ("java", JAVA_SRC, JAVA_SPEC),
          ("rust", RUST_SRC, RUST_SPEC), ("cpp", CPP_SRC, CPP_SPEC)]


class Verdicts(unittest.TestCase):
    def test_all_languages_prove_the_reference_programs(self):
        for lang, text, specs in SUITES:
            report = verify_source(text, lang, specs)
            for f in report["functions"]:
                with self.subTest(lang=lang, function=f["name"]):
                    self.assertEqual(f["status"], "model_proved", f)
                    for p in f["properties"]:
                        if p["kind"] == "termination" and f["name"] == "clamp_all":
                            self.assertEqual(p["status"], "unchecked")
                        else:
                            self.assertEqual(p["status"], "model_proved", p)

    def test_no_status_claims_more_than_a_model_result(self):
        report = verify_source(PY, "python", PY_SPEC)
        text = str(report)
        for word in ("kernel_checked", "end_to_end", "verified"):
            self.assertNotIn(word, text)
        self.assertTrue(any("not yet proved sound" in t for t in report["trusted_base"]))

    def test_missing_requirement_gives_a_reproduced_counterexample(self):
        entry = status(verify_source(PY, "python"), "largest")
        self.assertEqual(entry["status"], "counterexample_confirmed")
        fail = prop(entry, "safety")["failures"][0]
        self.assertEqual(fail["inputs"], {"a": []})
        self.assertEqual(fail["outcome"], "raise:IndexError")
        self.assertIn("reproduced on CPython", fail["evidence"])

    def test_wrong_postcondition_is_refuted_not_proved(self):
        spec = dict(PY_SPEC, tri={"requires": ["n >= 0"], "ensures": ["result == n * n"]})
        entry = status(verify_source(PY, "python", spec), "tri")
        p = prop(entry, "ensures-1")
        self.assertEqual(p["status"], "counterexample_confirmed")
        self.assertIn("CPython", p["evidence"])

    def test_unsatisfiable_requirements_are_reported_as_vacuous(self):
        spec = {"clamp": {"requires": ["lo < hi", "hi < lo"], "ensures": ["result == 12345"]}}
        self.assertEqual(status(verify_source(PY, "python", spec), "clamp")["status"], "vacuous")

    def test_postcondition_of_a_function_that_never_returns_is_vacuous(self):
        text = "def f(x: int) -> int:\n    raise ValueError('no')\n"
        spec = {"f": {"ensures": ["result == 1"], "raises": {"ValueError": "True"}}}
        entry = status(verify_source(text, "python", spec), "f")
        self.assertEqual(prop(entry, "ensures-1")["status"], "vacuous")

    def test_caller_is_conditional_when_the_callee_contract_fails(self):
        spec = dict(PY_SPEC, clamp={"requires": ["lo <= hi"], "ensures": ["lo <= result <= hi", "result == x"]})
        report = verify_source(PY, "python", spec)
        self.assertEqual(status(report, "clamp")["status"], "counterexample_confirmed")
        self.assertEqual(status(report, "clamp_all")["status"], "conditional")

    def test_caller_must_establish_callee_requirement(self):
        text = PY + "\ndef use(x: int, lo: int, hi: int) -> int:\n    return clamp(x, lo, hi)\n"
        entry = status(verify_source(text, "python", PY_SPEC), "use")
        self.assertEqual(entry["status"], "counterexample_confirmed")
        self.assertIn("clamp requires", prop(entry, "safety")["failures"][0]["what"])

    def test_callee_without_contract_is_inconclusive(self):
        text = "def g(x: int) -> int:\n    return x\n\ndef f(x: int) -> int:\n    return g(x)\n"
        self.assertEqual(status(verify_source(text, "python", {"f": {"ensures": ["result == x"]}}), "f")["status"], "inconclusive")

    def test_false_supplied_invariant_is_dropped_and_reported(self):
        spec = {"tri": {"requires": ["n >= 0"], "ensures": ["result == n * (n + 1) // 2"], "invariants": {"12": ["s == 7"]}}}
        entry = status(verify_source(PY, "python", spec), "tri")
        self.assertEqual(entry["status"], "model_proved")
        self.assertTrue(any("not inductive" in n for n in entry["notes"]))

    def test_unsupported_constructs_are_refused_with_a_reason(self):
        cases = [
                 ("python", "def f(x: int):\n    yield x\n"),
                 ("python", "def f(x: int) -> int:\n    if (y := x) > 0:\n        return y\n    return 0\n"),
                 ("python", "def f(x: int) -> int:\n    global g\n    g = x\n    return x\n"),
                 ("python", "def f(x: int) -> int:\n    y = x\n    del y\n    return x\n"),
                 ("python", "async def f(x: int) -> int:\n    return x\n"),
                 ("c", "double f(double x) { return x * 2; }"),
                 ("c", "int f(char *s) { return s[0]; }"),
                 ("c", "int g; int f(int x) { return x + g; }"),
                 ("c", "int f(int *p, int n) { return *(p + n); }"),
                 ("c", "int f(int x) { goto out; out: return x; }"),
                 ("java", "class A { int k; int f(int x) { return x + k; } }"),
                 ("java", "class A { static String f(String s) { return s; } }"),
                 ("rust", "fn f(x: f64) -> f64 { x }"),
                 ("rust", "fn f(a: &[i32]) -> i32 { let mut s = 0; for x in a.iter() { s += x; } s }"),
                 ("rust", "fn f(x: i64) -> i64 { let s = 0; let t = s; t + x }"),
                 ("cpp", "#include <string>\nint f(std::string s) { return s.size(); }"),
                 ("cpp", "#include <vector>\nint f(std::vector<int> v) { v[0] = 1; return v[0]; }")]
        for lang, text in cases:
            with self.subTest(text=text):
                report = verify_source(text, lang, {"f": {"ensures": ["True"]}})
                if not report["functions"]:
                    continue        # not even listed: nothing is claimed about it
                entry = status(report, "f")
                self.assertEqual(entry["status"], "unsupported", entry)
                self.assertTrue(entry["reason"])

    def test_unmodelled_python_is_conditional_never_proved(self):
        cases = ["def f(x: int) -> int:\n    return x / 2\n",
                 "def f(x: float) -> float:\n    return x / 2\n",
                 "def f(s: bytes) -> int:\n    return len(s)\n",
                 "def f(s: str) -> int:\n    return len(s.split())\n",
                 "import os\ndef f(x: int) -> int:\n    return os.getpid() + x\n"]
        for text in cases:
            with self.subTest(text=text):
                entry = status(verify_source(text, "python", {"f": {"ensures": ["True"]}}), "f")
                self.assertEqual(entry["status"], "conditional", entry)
                self.assertTrue(entry["assumed"])

    def test_syntax_errors_are_not_verified(self):
        self.assertIn("error", verify_source("int f(int x) { return x +; }", "c"))

    def test_non_terminating_loop_is_not_claimed_to_terminate(self):
        text = "def f(n: int) -> int:\n    i = 0\n    while i != n:\n        i += 2\n    return i\n"
        entry = status(verify_source(text, "python", {"f": {"ensures": ["result == n"]}}), "f")
        self.assertEqual(prop(entry, "ensures-1")["status"], "model_proved")
        self.assertEqual(prop(entry, "termination")["status"], "inconclusive")

    def test_bounded_search_finds_a_defect_the_abstraction_hides(self):
        text = "fn sum(a: &[i32]) -> i32 { let mut s = 0; for i in 0..a.len() { s += a[i]; } s }"
        fail = prop(status(verify_source(text, "rust"), "sum"), "safety")["failures"][0]
        self.assertEqual(fail["status"], "counterexample_confirmed")
        self.assertEqual(fail["outcome"], "panic:overflow")
        total = sum(fail["inputs"]["a"][:2])
        self.assertFalse(-2 ** 31 <= total <= 2 ** 31 - 1)


class LanguageSemantics(unittest.TestCase):
    def test_addition_means_four_different_things(self):
        spec = {"add": {"ensures": ["result == a + b"]}}
        py = status(verify_source("def add(a: int, b: int) -> int:\n    return a + b\n", "python", spec), "add")
        self.assertEqual(py["status"], "model_proved")
        java = status(verify_source("class A { static int add(int a, int b) { return a + b; } }", "java", spec), "add")
        self.assertEqual(prop(java, "safety")["status"], "model_proved")
        self.assertEqual(prop(java, "ensures-1")["status"], "counterexample_confirmed")
        c = status(verify_source("int add(int a, int b) { return a + b; }", "c", spec), "add")
        self.assertEqual(prop(c, "safety")["failures"][0]["outcome"], "ub:signed-overflow")
        rust = status(verify_source("fn add(a: i32, b: i32) -> i32 { a + b }", "rust", spec), "add")
        self.assertEqual(prop(rust, "safety")["failures"][0]["outcome"], "panic:overflow")
        cu = status(verify_source("unsigned add(unsigned a, unsigned b) { return a + b; }", "c", spec), "add")
        self.assertEqual(prop(cu, "safety")["status"], "model_proved")
        self.assertEqual(prop(cu, "ensures-1")["status"], "counterexample_confirmed")

    def test_division_and_remainder_round_differently(self):
        spec = {"f": {"requires": ["b != 0", "a > -1000", "b > -1000"], "ensures": ["result == a // b"]}}
        py = status(verify_source("def f(a: int, b: int) -> int:\n    return a // b\n", "python", spec), "f")
        self.assertEqual(py["status"], "model_proved")
        c = status(verify_source("int f(int a, int b) { return a / b; }", "c", spec), "f")
        self.assertEqual(prop(c, "ensures-1")["status"], "counterexample_confirmed")

    def test_signed_unsigned_comparison_in_c(self):
        text = "int f(int a, unsigned b) { return a < b; }"
        entry = status(verify_source(text, "c", {"f": {"requires": ["a == -1", "b == 1"], "ensures": ["result == 0"]}}), "f")
        self.assertEqual(entry["status"], "model_proved")

    def test_aliasing_is_possible_except_for_exclusive_rust_borrows(self):
        spec = {"f": {"requires": ["len(a) > 0", "len(b) > 0"], "ensures": ["a[0] == 1"]}}
        c = status(verify_source("void f(int *a, int *b) { a[0] = 1; b[0] = 2; }", "c", spec), "f")
        p = prop(c, "ensures-1")
        self.assertEqual(p["status"], "counterexample_confirmed")
        self.assertEqual(p["inputs"]["$aliases"], [["a", "b"]])
        py = status(verify_source("def f(a: list[int], b: list[int]) -> None:\n    a[0] = 1\n    b[0] = 2\n", "python", spec), "f")
        self.assertIn("CPython", prop(py, "ensures-1")["evidence"])
        rust = status(verify_source("fn f(a: &mut [i32], b: &mut [i32]) { a[0] = 1; b[0] = 2; }", "rust", spec), "f")
        self.assertEqual(rust["status"], "model_proved")

    def test_java_null_and_negative_size_are_exceptions(self):
        j = status(verify_source("class A { static int f(int[] a) { return a.length; } }", "java"), "f")
        self.assertEqual(prop(j, "safety")["failures"][0]["outcome"], "throw:NullPointerException")
        j = status(verify_source("class A { static int[] f(int n) { return new int[n]; } }", "java"), "f")
        self.assertEqual(prop(j, "safety")["failures"][0]["outcome"], "throw:NegativeArraySizeException")

    def test_declared_exception_is_allowed_only_under_its_condition(self):
        text = "def f(a: int, b: int) -> int:\n    if b == 0:\n        raise ValueError('b')\n    return a // b\n"
        ok = status(verify_source(text, "python", {"f": {"raises": {"ValueError": "b == 0"}}}), "f")
        self.assertEqual(ok["status"], "model_proved")
        bad = status(verify_source(text, "python", {"f": {"raises": {"ValueError": "b < 0"}}}), "f")
        self.assertEqual(bad["status"], "counterexample_confirmed")

    def test_python_negative_index_and_unbound_local(self):
        text = "def last(a: list[int]) -> int:\n    return a[-1]\n"
        entry = status(verify_source(text, "python", {"last": {"requires": ["len(a) > 0"], "ensures": ["result == a[len(a) - 1]"]}}), "last")
        self.assertEqual(entry["status"], "model_proved")
        text = "def f(n: int) -> int:\n    if n > 0:\n        y = n\n    return y\n"
        fail = prop(status(verify_source(text, "python"), "f"), "safety")["failures"][0]
        self.assertEqual(fail["outcome"], "raise:UnboundLocalError")
        self.assertIn("CPython", fail["evidence"])

    def test_c_uninitialised_read_and_missing_return(self):
        c = status(verify_source("int f(int n) { int y; if (n > 0) y = n; return y; }", "c"), "f")
        self.assertEqual(prop(c, "safety")["failures"][0]["outcome"], "ub:uninitialized-read")
        c = status(verify_source("int f(int n) { if (n > 0) return 1; }", "c"), "f")
        self.assertEqual(prop(c, "safety")["failures"][0]["outcome"], "ub:missing-return")


MUTATIONS = [("<=", "<"), ("<", "<="), (">=", ">"), (">", ">="), ("+ 1", "+ 2"), ("- 1", "- 2"), ("+ 1", ""),
             ("- 1", ""), ("== ", "!= "), ("0", "1"), ("i += 1", "i += 2"), ("/ 2", "/ 3"), ("lo", "hi"),
             ("i++", "i--"), ("a[i]", "a[j]"), ("* 2", "* 3"), (" and ", " or "), ("x > m", "x < m")]


def mutants(text):
    for old, new in MUTATIONS:
        start = 0
        while True:
            i = text.find(old, start)
            if i < 0:
                break
            yield text[:i] + new + text[i + len(old):]
            start = i + 1


def random_inputs(rng, fn):
    heap = ir.new_heap()
    args, made = [], {}
    for p, t in fn.params:
        if t.kind == "bool":
            args.append(rng.random() < 0.5)
        elif t.kind == "ref":
            same = [r for r, k in made.items() if k == t.elem.key]
            if same and p not in fn.exclusive and rng.random() < 0.25:
                args.append(rng.choice(same))
                continue
            if fn.lang in ("java", "c", "cpp") and rng.random() < 0.05:
                args.append(0)
                continue
            r = heap["next"]
            heap["next"] += 1
            n = rng.randint(0, 5)
            lo, hi = (t.elem.lo, t.elem.hi) if t.elem.kind == "bv" else (-10 ** 6, 10 ** 6)
            heap["len"][r] = n
            heap["el"][r] = [rng.choice([0, 1, -1, 2, 5, lo, hi, rng.randint(-9, 9)]) for _ in range(n)]
            heap["el"][r] = [min(max(v, lo), hi) for v in heap["el"][r]]
            made[r] = t.elem.key
            args.append(r)
        else:
            lo, hi = (t.lo, t.hi) if t.kind == "bv" else (-10 ** 6, 10 ** 6)
            v = rng.choice([0, 1, 2, 3, 4, 5, -1, -2, lo, hi, rng.randint(-12, 12)])
            args.append(min(max(v, lo), hi))
    return args, heap


class MutationSoundness(unittest.TestCase):
    """A mutant reported as proved must survive execution on random inputs."""

    def test_no_proved_mutant_is_falsified_by_execution(self):
        rng = random.Random(1)
        proved = killed = other = runs = 0
        for lang, text, specs in SUITES:
            seen = set()
            for m in mutants(text):
                if m in seen:
                    continue
                seen.add(m)
                try:
                    report = verify_source(m, lang, specs, timeout_ms=1500)
                    if "error" in report:
                        continue
                    module, unsupported, _ = lower_module(m, lang)
                except Exception as exc:
                    self.fail("engine crashed on a mutant: %r\n%s" % (exc, m))
                parsed = {}
                for n in specs:
                    if n in module:
                        try:
                            parsed[n] = build_spec(module[n], specs[n])
                        except SpecError:
                            pass        # the mutant no longer matches its contract: reported as invalid
                for f in report["functions"]:
                    if f["status"] == "counterexample_confirmed":
                        killed += 1
                    elif f["status"] not in ("model_proved", "conditional"):
                        other += 1
                    if f["name"] not in module or f["name"] not in parsed or "properties" not in f:
                        continue
                    good = {p["id"] for p in f["properties"] if p["status"] in ("model_proved", "conditional")}
                    if not good - {"termination"}:
                        continue
                    proved += 1
                    eng = vc.Engine(module[f["name"]], module, parsed)
                    for _ in range(60):
                        args, heap = random_inputs(rng, module[f["name"]])
                        try:
                            violation = eng.replay(args, heap)
                        except (ir.OutOfFuel, ir.Undecided):
                            continue
                        runs += 1
                        if violation is None:
                            continue
                        if "violates" in violation:
                            idx = [t for t, _ in parsed[f["name"]].ensures].index(violation["violates"])
                            broken = "ensures-%d" % (idx + 1)
                        else:
                            broken = "safety"
                        self.assertNotIn(broken, good, "FALSE PROOF in %s %s on %s: %s\n%s" % (lang, f["name"], args, violation, m))
        print("mutation campaign: %d function verdicts kept a proved property, %d refuted, %d other, %d executions"
              % (proved, killed, other, runs), file=sys.stderr)
        self.assertGreater(proved, 150)
        self.assertGreater(killed, 30)
        self.assertGreater(runs, 5000)


if __name__ == "__main__":
    unittest.main()
