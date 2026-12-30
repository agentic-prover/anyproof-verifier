"""Universal mode: verdicts from traced real executions.

The path explorer and the lowering-based engine are two separate
implementations of each language's meaning. They must never contradict each
other, and a path proof must survive direct testing of the real function.
"""
import os
import random
import re
import shutil
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import api, project, universal

os.environ.setdefault("ANYPROOF_FUNCTION_SECONDS", "900")     # the tests measure answers, not speed

PY = '''
# requires: lo <= hi
# ensures: lo <= result and result <= hi
def clamp(x: int, lo: int, hi: int) -> int:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x

# ensures: lo <= result and result <= hi
def clamp_bad(x: int, lo: int, hi: int) -> int:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x

# ensures: result * 2 <= x
def half(x: int) -> int:
    return x // 2

def ratio(a: int, b: int) -> int:
    return a // (b - 3)

# ensures: result >= 0
def tri(n: int) -> int:
    s = 0
    for i in range(n):
        s += i
    return s

# ensures: result == x + 1
def needle(x: int) -> int:
    if x == 12345:
        return 0
    return x + 1

# ensures: result >= 0
def sq(x: int, flag: bool) -> int:
    y = x * x
    if flag and x < 0:
        return y + 1
    return y

def typed(x: int) -> int:
    return x if type(x) is int else 0

def fl(x: int) -> int:
    return int(x / 2)
'''
PY_WANT = {"clamp": "paths_proved", "clamp_bad": "counterexample_confirmed", "half": "paths_proved",
           "ratio": "counterexample_confirmed", "tri": "paths_proved", "needle": "counterexample_confirmed",
           "sq": "paths_proved", "typed": "unsupported",
           "fl": "bounded_no_violation"}      # true division is exact within 2**53 and concrete beyond

VALUES = '''
def first(xs: list[int]) -> int:
    return xs[0]

# ensures: result >= 0
def first_or(xs: list[int]) -> int:
    if not xs:
        return 0
    return xs[0] if xs[0] > 0 else 0

# requires: 0 <= i and i < len(xs)
# ensures: result == xs[i]
def at(xs: list[int], i: int) -> int:
    return xs[i]

def last_char(s: str) -> str:
    return s[-1]

# ensures: len(result) == len(s) + 1
def bang(s: str) -> str:
    return s + "!"

# ensures: result >= 0
def score(name: str, bonus: int) -> int:
    if name.startswith("vip"):
        return 100
    if name == "":
        return 0
    return bonus

def price(d: dict[str, int], k: str) -> int:
    return d[k]

# ensures: result >= 0
def price_or(d: dict[str, int], k: str) -> int:
    v = d.get(k, 0)
    return v if v > 0 else 0

# ensures: result >= 0
def total(xs: list[int]) -> int:
    t = 0
    for x in xs:
        if x > 0:
            t += x
    return t

def kind(x: int) -> str:
    if isinstance(x, int) and x > 3:
        return "big"
    return "small".upper()

def shout(s: str) -> str:
    return s.upper()
'''
VALUES_WANT = {"first": "counterexample_confirmed", "first_or": "paths_proved", "at": "paths_proved",
               "last_char": "counterexample_confirmed", "bang": "paths_proved", "score": "counterexample_confirmed",
               "price": "counterexample_confirmed", "price_or": "paths_proved", "total": "paths_proved",
               "kind": "paths_proved", "shout": "bounded_no_violation"}

LOOPS = '''
# ensures: result >= 0
def total(xs: list[int]) -> int:
    t = 0
    i = 0
    # invariant: t >= 0 and 0 <= i and i <= len(xs)
    while i < len(xs):
        if xs[i] > 0:
            t += xs[i]
        i += 1
    return t

# ensures: result >= 0
def total_weak(xs: list[int]) -> int:
    t = 0
    i = 0
    # invariant: 0 <= i and i <= len(xs)
    while i < len(xs):
        if xs[i] > 0:
            t += xs[i]
        i += 1
    return t

# ensures: result >= 0
def total_bug(xs: list[int]) -> int:
    t = 0
    i = 0
    # invariant: 0 <= i and i <= len(xs)
    while i < len(xs):
        t += xs[i]
        i += 1
    return t

def off_by_one(xs: list[int]) -> int:
    t = 0
    i = 0
    # invariant: 0 <= i and i <= len(xs)
    while i <= len(xs):
        t += xs[i]
        i += 1
    return t

# requires: n >= 0
# ensures: result == n * 2
def twice(n: int) -> int:
    r = 0
    k = 0
    # invariant: 0 <= k and k <= n and r == 2 * k
    while k < n:
        r += 2
        k += 1
    return r

# requires: n >= 0
# ensures: result == n * 2
def twice_wrong_inv(n: int) -> int:
    r = 0
    k = 0
    # invariant: 0 <= k and k <= n and r == 3 * k
    while k < n:
        r += 2
        k += 1
    return r

# ensures: result == -1 or (0 <= result and result < len(xs) and xs[result] == key)
def find(xs: list[int], key: int) -> int:
    i = 0
    # invariant: 0 <= i and i <= len(xs)
    while i < len(xs):
        if xs[i] == key:
            return i
        i += 1
    return -1
'''
LOOPS_WANT = {"total": "paths_proved", "total_weak": "paths_proved",     # the missing t >= 0 is found
               "total_bug": "counterexample_confirmed",
              "off_by_one": "counterexample_confirmed", "twice": "paths_proved", "twice_wrong_inv": "inconclusive",
              "find": "paths_proved"}


def loop_function(rng):
    """A counting loop with a random body, invariant and postcondition; many combinations are wrong."""
    r0, step = rng.choice([0, 1, 5]), rng.choice([1, 2, -1, 3])
    body = rng.choice(["r = r + %d" % step, "r = r + a", "if a > 0:\n            r = r + a",
                       "if r < 100:\n            r = r + %d" % step])
    inv = rng.choice(["0 <= k and k <= n", "0 <= k and k <= n and r >= %d" % r0, "k <= n and r == %d + %d * k" % (r0, step),
                      "0 <= k and k <= n and r == %d + %d * k" % (r0, step), "r >= 0", "0 <= k and k <= n and r >= k"])
    post = rng.choice(["result >= %d" % r0, "result == %d + %d * n" % (r0, step), "result >= 0", "result >= n",
                       "result <= %d + 3 * n" % r0, "result != 7"])
    pre = rng.choice(["n >= 0", "n >= 0 and a >= 0", "n >= 0 and a > 0"])
    return ("# requires: %s\n# ensures: %s\ndef f(n: int, a: int) -> int:\n    r = %d\n    k = 0\n"
            "    # invariant: %s\n    while k < n:\n        %s\n        k = k + 1\n    return r\n"
            % (pre, post, r0, inv, body)), pre, post

C = '''
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
int mid(int a, int b) { return (a + b) / 2; }
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
int mid_ok(int a, int b) { return a + (b - a) / 2; }
// ensures: result <= hi
unsigned clampu(unsigned x, unsigned hi) { return x > hi ? hi : x; }
// ensures: result >= 0
int absx(int x) { if (x < 0) return -x; return x; }
// ensures: result == 6 * k
long six(int k) { long s = 0; for (int i = 0; i < 3; i++) s += 2 * (long)k; return s; }
int uninit(int x) { int y; if (x > 0) y = 1; return y; }
// ensures: result < x
unsigned dec(unsigned x) { return x - 1; }
// ensures: result == (a < b)
_Bool less(int a, unsigned b) { return a < b; }
int quot(int a, int b) { return a / b; }
int shifted(int a) { return a << 1; }
'''
C_WANT = {"mid": "counterexample_confirmed", "mid_ok": "paths_proved", "clampu": "paths_proved",
          "absx": "counterexample_confirmed", "six": "paths_proved", "dec": "counterexample_confirmed",
          "less": "counterexample_confirmed", "quot": "counterexample_confirmed", "shifted": "counterexample_confirmed"}


RUST = '''
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
fn mid(a: i32, b: i32) -> i32 { (a + b) / 2 }
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
fn mid_ok(a: i32, b: i32) -> i32 { a + (b - a) / 2 }
// ensures: result <= hi
fn clampu(x: u32, hi: u32) -> u32 { if x > hi { hi } else { x } }
fn dec(x: u32) -> u32 { x - 1 }
// ensures: result >= 0
fn absx(x: i64) -> i64 { if x < 0 { -x } else { x } }
// ensures: result == 3 * k
fn triple(k: i64) -> i64 { let mut s: i64 = 0; let mut i: i64 = 0; while i < 3 { s += k; i += 1; } s }
// ensures: result == (a < b)
fn less(a: i32, b: i32) -> bool { a < b }
fn checked(x: i32) -> i32 { assert!(x != 77); x }
fn wr(x: u8) -> u8 { x.wrapping_add(200) }
'''
RUST_WANT = {"mid": "counterexample_confirmed", "mid_ok": "paths_proved", "clampu": "paths_proved",
             "dec": "counterexample_confirmed", "absx": "counterexample_confirmed", "triple": "counterexample_confirmed",
             "less": "paths_proved", "checked": "counterexample_confirmed", "wr": "paths_proved"}


def rust_function(rng):
    ty = rng.choice(["i32", "u32", "i64", "u8"])
    ops, names = ["+", "-", "*", "/", "%"], ["a", "b"]
    lits = lambda t: t.replace("2147483647", "100")
    body = "let mut r: %s = %s; " % (ty, lits(term(rng, 2, names, ops)))
    for _ in range(rng.randint(0, 2)):
        body += "if %s { r = %s; } " % (lits(test_of(rng, names + ["r"], ops)), lits(term(rng, 1, names + ["r"], ops)))
    spec = rng.choice(["", "// ensures: result >= a\n", "// ensures: result != 7\n", "// requires: a >= 1 and b > 0\n"])
    return "%sfn f(a: %s, b: %s) -> %s { %sr }\n" % (spec, ty, ty, ty, body)


JAVA = '''
class T {
    // requires: 0 <= a and a <= b
    // ensures: a <= result and result <= b
    static int mid(int a, int b) { return (a + b) / 2; }
    // requires: 0 <= a and a <= b
    // ensures: a <= result and result <= b
    static int midOk(int a, int b) { return a + (b - a) / 2; }
    // ensures: result >= 0
    static int absx(int x) { if (x < 0) return -x; return x; }
    static int quot(int a, int b) { return a / b; }
    // ensures: result == 3 * k
    static long triple(int k) { long s = 0; for (int i = 0; i < 3; i++) { s += k; } return s; }
    // ensures: result == (a < b)
    static boolean less(int a, long b) { return a < b; }
    // ensures: result >= x
    static int inc(int x) { return x + 1; }
    // ensures: result >= x
    static long incl(int x) { return x + 1L; }
    static int viaHelper(int x) { return absx(x) > 5 ? 1 : quot(10, x - 3); }
    static int checked(int x) { if (x == 77) throw new IllegalArgumentException("no"); return x; }
    static int shifted(int x) { return x << 1; }
}
'''
JAVA_WANT = {"mid": "counterexample_confirmed", "midOk": "paths_proved", "absx": "counterexample_confirmed",
             "quot": "counterexample_confirmed", "triple": "paths_proved", "less": "paths_proved",
             "inc": "counterexample_confirmed", "incl": "paths_proved", "viaHelper": "counterexample_confirmed",
             "checked": "counterexample_confirmed", "shifted": "unsupported"}


def java_function(rng):
    ty = rng.choice(["int", "long"])
    ops, names = ["+", "-", "*", "/", "%"], ["a", "b"]
    body = "%s r = %s; " % (ty, term(rng, 2, names, ops))
    for _ in range(rng.randint(0, 2)):
        body += "if (%s) { r = %s; } " % (test_of(rng, names + ["r"], ops), term(rng, 1, names + ["r"], ops))
    spec = rng.choice(["", "// ensures: result >= a\n", "// ensures: result != 7\n", "// requires: a >= 1 and b > 0\n"])
    return "class T {\n%sstatic %s f(%s a, %s b) { %sreturn r; }\n}\n" % (spec, ty, ty, ty, body)


def term(rng, d, names, ops):
    if d == 0 or rng.random() < 0.3:
        return rng.choice(names) if rng.random() < 0.7 else str(rng.choice([0, 1, 2, 3, 7, 100, 2147483647]))
    return "(%s %s %s)" % (term(rng, d - 1, names, ops), rng.choice(ops), term(rng, d - 1, names, ops))


def test_of(rng, names, ops):
    return "%s %s %s" % (term(rng, 1, names, ops), rng.choice(["<", "<=", "==", "!=", ">", ">="]),
                         term(rng, 1, names, ops))


def c_function(rng):
    ty = rng.choice(["int", "unsigned", "long"])
    ops, names = ["+", "-", "*", "/", "%"], ["a", "b"]
    body = "%s r = %s; " % (ty, term(rng, 2, names, ops))
    for _ in range(rng.randint(0, 2)):
        body += "if (%s) { r = %s; } " % (test_of(rng, names + ["r"], ops), term(rng, 1, names + ["r"], ops))
    spec = rng.choice(["", "// ensures: result >= a\n", "// ensures: result != 7\n", "// requires: a >= 0 and b > 0\n"])
    return "%s%s f(%s a, %s b) { %sreturn r; }\n" % (spec, ty, ty, ty, body)


def py_function(rng):
    ops, names = ["+", "-", "*", "//", "%"], ["a", "b"]
    body = "    r = %s\n" % term(rng, 2, names, ops)
    for _ in range(rng.randint(0, 2)):
        body += "    if %s:\n        r = %s\n" % (test_of(rng, names + ["r"], ops), term(rng, 1, names + ["r"], ops))
    spec = rng.choice(["", "# ensures: result >= a\n", "# ensures: result != 7\n", "# requires: a >= 0 and b > 0\n"])
    return "%sdef f(a: int, b: int) -> int:\n%s    return r\n" % (spec, body)


class Named(unittest.TestCase):
    def test_python_cases(self):
        specs = project.source_specs(PY, "python")
        for name, want in PY_WANT.items():
            got = universal.check(PY, "python", name, specs.get(name), max_paths=25)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))

    def test_python_strings_lists_and_dicts(self):
        specs = project.source_specs(VALUES, "python")
        for name, want in VALUES_WANT.items():
            got = universal.check(VALUES, "python", name, specs.get(name), max_paths=25)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_cases(self):
        specs = project.source_specs(C, "c")
        for name, want in C_WANT.items():
            got = universal.check(C, "c", name, specs.get(name))
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        # Reading a local that was never assigned: the tracer fails, the compiled code does not. No claim.
        self.assertNotIn(universal.check(C, "c", "uninit")["status"], ("paths_proved", "bounded_proof", "bounded_no_violation"))

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust_cases(self):
        specs = project.source_specs(RUST, "rust")
        for name, want in RUST_WANT.items():
            got = universal.check(RUST, "rust", name, specs.get(name))
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        unsafe = "fn f(x: i32) -> i32 { std::process::exit(x) }\nfn g(p: &[i32]) -> i32 { p[0] }\n"
        self.assertEqual(universal.check(unsafe, "rust", "f")["status"], "unsupported")
        # A slice parameter is traced: indexing an empty one is a failure that a real run shows.
        self.assertEqual(universal.check(unsafe, "rust", "g")["status"], "counterexample_confirmed")

    @unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
    def test_java_cases(self):
        specs = project.source_specs(JAVA, "java")
        for name, want in JAVA_WANT.items():
            got = universal.check(JAVA, "java", name, specs.get(name))
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        outside = "class T { static int f(int x) { return Math.abs(x); }\n static int g(int x) { System.exit(x); return 0; } }\n"
        self.assertEqual(universal.check(outside, "java", "f")["status"], "unsupported")
        self.assertEqual(universal.check(outside, "java", "g")["status"], "unsupported")

    def test_a_failure_is_always_a_real_execution(self):
        got = universal.check(PY, "python", "needle", project.source_specs(PY, "python")["needle"])
        self.assertEqual(got["failures"][0]["inputs"], {"x": 12345})
        self.assertIn("real function was run", got["failures"][0]["evidence"])


GATED = '''
import os
LIMIT = 10
def rm(path: str) -> int:
    os.remove(path)
    return 0
def reads(path: str) -> int:
    return len(open(path).read())
def capped(x: int) -> int:
    return x if x < LIMIT else LIMIT
def helper(x: int) -> int:
    return capped(x) + 1
def dunder(x: int) -> int:
    return x.__class__.__name__ == "int"
'''


class Gate(unittest.TestCase):
    """A function is run on solver-chosen inputs only if it can touch nothing outside itself."""

    def test_only_self_contained_python_is_executed(self):
        for name in ("rm", "reads", "dunder"):
            got = universal.check(GATED, "python", name)
            self.assertEqual(got["status"], "unsupported", got)
            self.assertNotIn("paths", got)          # refused before any run
        self.assertEqual(universal.check(GATED, "python", "helper")["status"], "paths_proved")
        kept = universal.gate_python(GATED, "helper")
        self.assertNotIn("import os", kept)
        self.assertNotIn("os.remove", kept)
        self.assertEqual(kept.count("\n"), GATED.count("\n"))      # line numbers are preserved

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_functions_calling_a_library_are_not_executed(self):
        text = "#include <stdlib.h>\nint f(int x) { return system(\"true\") + x; }\nint g(int x) { return x; }\n"
        self.assertEqual(universal.check(text, "c", "f")["status"], "unsupported")
        self.assertEqual(universal.check(text, "c", "g")["status"], "paths_proved")


class Loops(unittest.TestCase):
    def test_loops_with_invariants(self):
        specs = project.source_specs(LOOPS, "python")
        for name, want in LOOPS_WANT.items():
            got = universal.check(LOOPS, "python", name, specs.get(name), max_paths=40)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        alone = universal.check(LOOPS, "python", "total_weak", specs["total_weak"], max_paths=40, infer=False)
        self.assertEqual(alone["status"], "inconclusive")       # the written invariant alone is too weak
        weak = universal.check(LOOPS, "python", "twice_wrong_inv", specs["twice_wrong_inv"])
        self.assertTrue(any("not kept" in f["problem"] for f in weak["feedback"]))

    def test_a_caller_says_no_more_than_the_called_function(self):
        """A loop closed by an invariant is proved for calls that return; so is every function that relies on it."""
        text = ("# requires: n >= 0\n# ensures: result == n\ndef g(n: int) -> int:\n    i = 0\n    # invariant: 0 <= i and i <= n\n    while i != n:\n        i = i + 1\n    return i\n\n\n"
                "# requires: n >= 0\n# ensures: result == n\ndef f(n: int) -> int:\n    return g(n)\n\n\n# requires: n >= 0\n# ensures: result == n + 1\ndef h(n: int) -> int:\n    return f(n) + 1\n\n\n"
                "# ensures: result == n\ndef p(n: int) -> int:\n    return n\n\n\n# ensures: result == n\ndef q(n: int) -> int:\n    return p(n)\n")
        specs = project.source_specs(text, "python")
        for name, open_end in (("g", True), ("f", True), ("h", True), ("p", False), ("q", False)):
            got = universal.check(text, "python", name, specs[name])
            self.assertEqual(got["status"], "paths_proved", name)
            self.assertEqual("calls that return" in project.headline({"status": got["status"], "universal": got}), open_end, name)

    def test_a_loop_proof_survives_direct_testing(self):
        """Wrong invariants and wrong postconditions are common here: none may be proved."""
        rng, tally, proved = random.Random(23), {}, 0
        for _ in range(150):
            text, pre, post = loop_function(rng)
            got = universal.check(text, "python", "f", project.source_specs(text, "python")["f"], max_paths=40)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            space = {}
            exec(text, space)
            for n in range(0, 7):
                for a in (-5, -1, 0, 1, 2, 9):
                    if not eval(pre.replace("and", " and "), {"n": n, "a": a}):
                        continue
                    result = space["f"](n, a)
                    holds = eval(post, {"n": n, "a": a, "result": result})
                    if got["status"] == "paths_proved":
                        self.assertTrue(holds, "%s\nwith n=%d a=%d returns %d" % (text, n, a, result))
                    if got["status"] == "counterexample_confirmed":
                        bad = got["failures"][0]["inputs"]
                        self.assertFalse(eval(post, dict(bad, result=space["f"](bad["n"], bad["a"]))), text)
        print("\nloop functions: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 8)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 8)


    def test_invariants_found_automatically_survive_direct_testing(self):
        """The same functions with the invariant comment removed: the search proposes clauses, the
        checker decides. No proof may be contradicted by running the function."""
        rng, tally = random.Random(31), {}
        for _ in range(90):
            text, pre, post = loop_function(rng)
            text = "\n".join(line for line in text.split("\n") if "# invariant:" not in line)
            got = universal.check(text, "python", "f", project.source_specs(text, "python")["f"], max_paths=30)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] != "paths_proved":
                continue
            self.assertTrue(got.get("invariants_found"), got)
            space = {}
            exec(text, space)
            for n in range(0, 12):
                for a in (-5, -1, 0, 1, 2, 9, 40):
                    if eval(pre, {"n": n, "a": a}):
                        result = space["f"](n, a)
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": result}),
                                        "%s\nwith n=%d a=%d returns %d\n%s" % (text, n, a, result, got["invariants_found"]))
            # The surviving clauses are a real invariant: checked again as if written by hand.
            line = min(got["invariants_found"])
            again = universal.check_once(text, "python", "f", project.source_specs(text, "python")["f"], 30, 4000,
                                         got["invariants_found"])
            self.assertEqual(again["status"], "paths_proved", text)
            self.assertTrue(line)
        print("\nloops without written invariants: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 8)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 8)

    def test_for_loops_are_proved_and_survive_direct_testing(self):
        """for loops over range and over a list, rewritten by the tracer into loops with a head."""
        with open(os.path.join(os.path.dirname(__file__), "data_for_loops.py")) as fh:
            text = fh.read()
        specs = project.source_specs(text, "python")
        want = {"count_pos": "paths_proved", "largest": "counterexample_confirmed", "triple": "paths_proved",
                "triple_wrong": "counterexample_confirmed", "pick": "counterexample_confirmed",
                "pick_ok": "paths_proved", "span": "paths_proved", "first_neg": "paths_proved",
                "with_break": "counterexample_confirmed"}
        for name, status in want.items():
            got = universal.check(text, "python", name, specs.get(name), max_paths=40)
            self.assertEqual(got["status"], status, "%s: %s" % (name, got))
        rng, tally = random.Random(47), {}
        for _ in range(70):
            src, pre, post = loop_function(rng)
            lines = [l for l in src.split("\n") if "# invariant:" not in l and l.strip() not in ("k = 0", "k = k + 1")]
            src = "\n".join(l.replace("while k < n:", "for k in range(n):") for l in lines)
            self.assertIn("for k in range(n):", src)
            got = universal.check(src, "python", "f", project.source_specs(src, "python")["f"], max_paths=30)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            space = {}
            exec(src, space)
            for n in range(0, 12):
                for a in (-5, -1, 0, 1, 2, 9, 40):
                    if eval(pre, {"n": n, "a": a}):
                        holds = eval(post, {"n": n, "a": a, "result": space["f"](n, a)})
                        if got["status"] == "paths_proved":
                            self.assertTrue(holds, "%s\nwith n=%d a=%d\n%s" % (src, n, a, got.get("invariants_found")))
            if got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertFalse(eval(post, dict(bad, result=space["f"](bad["n"], bad["a"]))), src)
        print("\nfor loops without written invariants: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 6)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 6)

    def test_a_guessed_clause_is_never_trusted(self):
        """A false candidate fed straight to the checker is refuted, not used."""
        text = ("# requires: n >= 0\n# ensures: result == 3 * n\ndef f(n: int) -> int:\n    r = 0\n    k = 0\n"
                "    while k < n:\n        r = r + 2\n        k = k + 1\n    return r\n")
        spec = project.source_specs(text, "python")["f"]
        forced = universal.check_once(text, "python", "f", spec, 30, 4000, {6: ["k <= n", "r == 3 * k"]})
        self.assertNotEqual(forced["status"], "paths_proved")
        self.assertEqual(universal.check(text, "python", "f", spec, max_paths=30)["status"], "counterexample_confirmed")


def c_loop_function(rng):
    """A C counting loop with a random body, bounds and postcondition; many are wrong, and some
    overflow int for inputs the requires clause still allows."""
    r0, step = rng.choice([0, 1, 5]), rng.choice([1, 2, -1, 3])
    body = rng.choice(["r = r + %d;" % step, "r = r + a;", "if (a > 0) r = r + a;", "if (r < 100) r = r + %d;" % step,
                       "r += %d; if (k == 3) r -= %d;" % (step, step)])
    post = rng.choice(["result >= %d" % r0, "result == %d + %d * n" % (r0, step), "result >= 0", "result >= n",
                       "result <= %d + 3 * n" % r0, "result != 7", "result == %d + a * n" % r0])
    pre = rng.choice(["n >= 0 && n <= 40", "n >= 0 && n <= 40 && a >= 0 && a <= 1000", "n >= 0 && n <= 40 && a > 0",
                      "n >= 0 && n <= 40 && a >= -50 && a <= 50", "n <= 40"])
    form = rng.choice(["for", "while"])
    loop = ("for (int k = 0; k < n; k++) { %s }" % body if form == "for" else
            "int k = 0;\n    while (k < n) { %s k = k + 1; }" % body)
    text = ("// requires: %s\n// ensures: %s\nint f(int n, int a) {\n    int r = %d;\n    %s\n    return r;\n}\n"
            % (pre, post, r0, loop))

    def model(n, a):
        """The function in exact arithmetic: its result, or None where C's int overflows."""
        r, k = r0, 0
        fits = lambda v: -2**31 <= v <= 2**31 - 1
        while k < n:
            if body.startswith("r = r + a") or (body.startswith("if (a > 0)") and a > 0):
                r += a
            elif body.startswith("r = r + %d" % step) or (body.startswith("if (r < 100)") and r < 100):
                r += step
            elif body.startswith("r +="):
                r += step
                if not fits(r):
                    return None
                if k == 3:
                    r -= step
            if not fits(r):
                return None
            k += 1
        return r
    py = lambda c: c.replace("&&", "and")
    model.parts = (r0, step, body)
    return text, py(pre), post, model


def java_loop_model(parts):
    """The same loop under Java's rules: int arithmetic wraps, nothing fails."""
    r0, step, body = parts
    wrap = lambda v: (v + 2**31) % 2**32 - 2**31

    def model(n, a):
        r, k = r0, 0
        while k < n:
            if body.startswith("r = r + a") or (body.startswith("if (a > 0)") and a > 0):
                r = wrap(r + a)
            elif body.startswith("r = r + %d" % step) or (body.startswith("if (r < 100)") and r < 100):
                r = wrap(r + step)
            elif body.startswith("r +="):
                r = wrap(r + step)
                if k == 3:
                    r = wrap(r - step)
            k += 1
        return r
    return model


class CLoops(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_loops_are_cut_at_their_heads(self):
        text = """
// requires: n >= 0 && n <= 1000
// ensures: result == n * 2
int twice(int n) { int r = 0; for (int i = 0; i < n; i++) r += 2; return r; }
// requires: n >= 0
// ensures: result == n * 2
int twice_big(int n) { int r = 0; for (int i = 0; i < n; i++) r += 2; return r; }
// requires: n >= 0 && n <= 1000
// ensures: result == n + 1
int count_wrong(int n) {
    int i = 0;
    while (i < n) { i = i + 1; }
    return i;
}
// requires: a >= 0 && a <= 100 && b >= 0 && b <= 100
// ensures: result == a * b
int mul(int a, int b) {
    int r = 0;
    int k = 0;
    // invariant: 0 <= k && k <= a && r == k * b
    while (k < a) { r = r + b; k++; }
    return r;
}
// requires: n >= 0 && n <= 100
// ensures: result == n
int unset(int n) {
    int last;
    int k = 0;
    while (k < n) { last = k; k++; }
    return k;
}
"""
        specs = project.source_specs(text, "c")
        got = {n: universal.check(text, "c", n, specs[n], max_paths=40) for n in specs}
        self.assertEqual(got["twice"]["status"], "paths_proved", got["twice"])
        self.assertTrue(got["twice"].get("invariants_found"))
        # 2 * n overflows int for an n the contract allows: found by running the real function
        # The failing run takes 2**30 iterations: on a busy machine it is not finished in time,
        # and the answer is then the bounded one. It is never a proof.
        self.assertIn(got["twice_big"]["status"], ("counterexample_confirmed", "bounded_no_violation"), got["twice_big"])
        if got["twice_big"]["status"] == "counterexample_confirmed":
            self.assertGreater(got["twice_big"]["failures"][0]["inputs"]["n"], 2**30 - 1)
        self.assertEqual(got["count_wrong"]["status"], "counterexample_confirmed")
        self.assertEqual(got["mul"]["status"], "paths_proved", got["mul"])
        # a local with no value at the head: the loop is not cut there, so there is no proof by invariant
        self.assertNotEqual(got["unset"]["status"], "counterexample_confirmed", got["unset"])
        self.assertFalse(got["unset"].get("invariants_found"), got["unset"])

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_no_c_loop_proof_is_contradicted_by_running_the_function(self):
        rng, tally = random.Random(61), {}
        probes = [(n, a) for n in range(0, 13) for a in (-50, -5, -1, 0, 1, 2, 9, 40, 1000)]
        probes += [(n, a) for n in (1, 2, 3, 40) for a in (2**31 - 1, 2**30, -2**31, 53687091)]
        for _ in range(70):
            text, pre, post, model = c_loop_function(rng)
            got = universal.check(text, "c", "f", project.source_specs(text, "c")["f"], max_paths=30)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for n, a in probes:
                    if eval(pre, {"n": n, "a": a}):
                        result = model(n, a)
                        self.assertIsNotNone(result, "%s\noverflows with n=%d a=%d" % (text, n, a))
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": result}),
                                        "%s\nwith n=%d a=%d returns %d\n%s" % (text, n, a, result, got.get("invariants_found")))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad)), "%s\n%s" % (text, bad))
                if bad["n"] <= 100000:
                    result = model(bad["n"], bad["a"])
                    self.assertTrue(result is None or not eval(post, dict(bad, result=result)), "%s\n%s" % (text, bad))
        print("\nC loops: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 8)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 8)


def c_array_function(rng):
    """A C loop over an array with random bounds, body, requires and ensures clauses. Many index
    one past the end, start below zero or overflow; the model says what C leaves undefined."""
    lo = rng.choice(["0", "0", "1", "-1"])
    cmp_ = rng.choice(["<", "<", "<="])
    body = rng.choice(["if (xs[i] > 0) c++;", "c += xs[i];", "if (xs[i] == a) c = i;", "if (xs[i] > a) c++;",
                       "c++;"])
    pre = rng.choice(["n >= 0 && n <= len(xs)", "n >= 0 && n <= len(xs)", "n >= 0", "n <= len(xs)",
                      "n >= 0 && n < len(xs)", "n >= 1 && n <= len(xs)"])
    post = rng.choice(["result >= 0", "result <= n", "result >= 0 && result <= n", "result == n", "result != 3"])
    text = ("// requires: %s\n// ensures: %s\nint f(const int *xs, int n, int a) {\n    int c = 0;\n"
            "    for (int i = %s; i %s n; i++) {\n        %s\n    }\n    return c;\n}\n" % (pre, post, lo, cmp_, body))
    fits = lambda v: -2**31 <= v <= 2**31 - 1

    def model(xs, n, a):
        """(result,) in exact arithmetic, or None where C's behaviour is undefined."""
        c, i = 0, int(lo)
        while (i < n) if cmp_ == "<" else (i <= n):
            if "xs[i]" in body and not 0 <= i < len(xs):
                return None
            if body.startswith("if (xs[i] > 0)"):
                c += xs[i] > 0
            elif body.startswith("c += xs[i]"):
                c += xs[i]
            elif body.startswith("if (xs[i] == a)"):
                c = i if xs[i] == a else c
            elif body.startswith("if (xs[i] > a)"):
                c += xs[i] > a
            else:
                c += 1
            if not fits(c):
                return None
            i += 1
        return (c,)
    return text, pre.replace("&&", "and"), post.replace("&&", "and"), model


def c_bits_function(rng):
    """A C function of two ints built from bitwise operators and shifts, with a random contract.
    The model gives the exact result, or None where C leaves the behaviour undefined."""
    def expr(depth):
        if depth == 0 or rng.random() < 0.3:
            return rng.choice(["a", "b", "a", "b", str(rng.choice([0, 1, 3, 7, 255, 4096, -1]))])
        op = rng.choice(["&", "|", "^", "<<", ">>", "+", "~"])
        if op == "~":
            return "(~%s)" % expr(depth - 1)
        return "(%s %s %s)" % (expr(depth - 1), op, expr(depth - 1))
    body = expr(2)
    pre = rng.choice(["a >= 0 && b >= 0 && b < 8", "a >= 0 && a < 1000 && b >= 0 && b < 5", "b >= 0 && b < 32",
                      "a >= 0", "a > -100 && a < 100 && b > -4 && b < 4"])
    post = rng.choice(["result >= 0", "result <= a", "result >= a", "result != 5", "result < 4096", "result >= -1"])
    text = "// requires: %s\n// ensures: %s\nint f(int a, int b) { return %s; }\n" % (pre, post, body)
    fits = lambda v: -2**31 <= v <= 2**31 - 1

    class Undefined(Exception):
        pass

    class V(int):
        def _mk(self, v):
            if not fits(v):
                raise Undefined()
            return V(v)
        __and__ = lambda x, y: x._mk(int(x) & int(y))
        __or__ = lambda x, y: x._mk(int(x) | int(y))
        __xor__ = lambda x, y: x._mk(int(x) ^ int(y))
        __add__ = lambda x, y: x._mk(int(x) + int(y))
        __invert__ = lambda x: x._mk(~int(x))

        def __lshift__(x, y):
            if not 0 <= y < 32 or x < 0:
                raise Undefined()
            return x._mk(int(x) << int(y))

        def __rshift__(x, y):
            if not 0 <= y < 32:
                raise Undefined()
            return x._mk(int(x) >> int(y))

    def model(a, b):
        try:
            return (int(eval(re.sub(r"(?<![\w)])(-?\d+)", r"V(\1)", body), {"a": V(a), "b": V(b), "V": V})),)
        except Undefined:
            return None
    return text, pre.replace("&&", "and"), post, model


class Cases(unittest.TestCase):
    """The per-path description of a proved function: on every input exactly one case applies,
    and it gives the value the function returns."""

    def agree(self, cases, fn, inputs, c_style=False):
        parsed = []
        for line in cases:
            head, _, ret = line.partition(": returns ")
            cond = "True" if head == "always" else head[len("when "):]
            if c_style:
                cond = cond.replace("&&", "and").replace("||", "or").replace("!", "not ").replace("not =", "!=")
            parsed.append((cond, ret))
        for args in inputs:
            hold = [ret for cond, ret in parsed if eval(cond, dict(args))]
            self.assertEqual(len(hold), 1, "%s on %s" % (cases, args))
            self.assertEqual(eval(hold[0], dict(args)), fn(**args), "%s on %s" % (cases, args))

    def test_python_cases_describe_the_function(self):
        text = ("# requires: b != 0\ndef f(a: int, b: int) -> int:\n    if a > 10 and b > 0:\n        return a // b\n"
                "    return -a\n\n"
                "def grade(score: int) -> int:\n    if score >= 90:\n        return 4\n    elif score >= 80:\n"
                "        return 3\n    return 0\n")
        scope = {}
        exec(text, scope)
        specs = project.source_specs(text, "python")
        got = universal.check(text, "python", "f", specs.get("f"))
        self.assertEqual(got["status"], "paths_proved", got)
        self.agree(got["cases"], scope["f"], [{"a": a, "b": b} for a in (-5, 0, 10, 11, 99) for b in (-3, -1, 1, 2, 7)])
        got = universal.check(text, "python", "grade", None)
        self.assertEqual(len(got["cases"]), 3, got)
        self.agree(got["cases"], scope["grade"], [{"score": v} for v in (-1, 0, 79, 80, 89, 90, 100)])

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_cases_and_no_case_text_where_it_would_be_inexact(self):
        text = ("// requires: lo <= hi\nint clamp(int x, int lo, int hi) { if (x < lo) return lo; if (x > hi) return hi; "
                "return x; }\n"
                "unsigned twice(unsigned a) { return a + a; }\n"
                "// requires: n >= 0 && n <= 3\nint tri(int n) { int t = 0; for (int i = 0; i <= n; i++) t += i; return t; }\n")
        specs = project.source_specs(text, "c")
        got = universal.check(text, "c", "clamp", specs["clamp"])
        self.assertEqual(got["status"], "paths_proved", got)
        self.agree(got["cases"], lambda x, lo, hi: max(lo, min(hi, x)),
                   [{"x": x, "lo": lo, "hi": hi} for x in (-9, 0, 4, 5, 6, 50) for lo in (-2, 0, 5) for hi in (5, 6, 40)],
                   c_style=True)
        # unsigned arithmetic wraps: its exact text is not written, so no case is given
        self.assertNotIn("cases", universal.check(text, "c", "twice", None))
        # a loop cut by an invariant has no per-path text
        self.assertNotIn("cases", universal.check(text, "c", "tri", specs["tri"]) if universal.check(
            text, "c", "tri", specs["tri"]).get("loops_with_invariants") else {})


class CutPoints(unittest.TestCase):
    """A function with too many paths is cut between its statements; an assertion at each cut
    is checked where it is reached and is all that is known after it."""

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_a_function_with_1024_paths_is_proved_by_cutting_it(self):
        ifs = "".join("    if (%s > 0) n++;\n" % v for v in "abcdefghij")
        params = ", ".join("int %s" % v for v in "abcdefghij")
        text = ("// ensures: result >= 0 && result <= 10\nint count(%s) {\n    int n = 0;\n%s    return n;\n}\n"
                "// ensures: result >= 0 && result <= 9\nint wrong(%s) {\n    int n = 0;\n%s    return n;\n}\n"
                % (params, ifs, params, ifs))
        specs = project.source_specs(text, "c")
        got = universal.check(text, "c", "count", specs["count"], max_paths=60)
        self.assertEqual(got["status"], "paths_proved", got)
        self.assertGreaterEqual(len(got["cut_points"]), 9)
        self.assertLess(got["paths"], 60)
        self.assertIn("cut points", got["reason"])
        # the same code with a bound that is one too small must never be proved
        bad = universal.check(text, "c", "wrong", specs["wrong"], max_paths=60)
        self.assertNotEqual(bad["status"], "paths_proved", bad)
        if bad["status"] == "counterexample_confirmed":
            self.assertTrue(all(v > 0 for v in bad["failures"][0]["inputs"].values()))

    def test_python_functions_are_cut_the_same_way(self):
        ifs = "".join("    if %s > 0:\n        n += 1\n" % v for v in "abcdefghij")
        params = ", ".join("%s: int" % v for v in "abcdefghij")
        text = ("# ensures: result >= 0 and result <= 10\ndef count(%s) -> int:\n    n = 0\n%s    return n\n\n"
                "# ensures: result >= 0 and result <= 9\ndef wrong(%s) -> int:\n    n = 0\n%s    return n\n\n"
                "# ensures: result >= 1\ndef h(a: int) -> int:\n    n = 0\n    if a > 0:\n        n = 1\n"
                "    # assert: n >= 1\n    return n\n" % (params, ifs, params, ifs))
        specs = project.source_specs(text, "python")
        got = universal.check(text, "python", "count", specs["count"], max_paths=60)
        self.assertEqual(got["status"], "paths_proved", got)
        self.assertGreaterEqual(len(got["cut_points"]), 9)
        self.assertLess(got["paths"], 60)
        scope = {}
        exec(text, scope)
        rng = random.Random(5)
        for _ in range(300):
            args = [rng.choice([-3, 0, 1, 7]) for _ in range(10)]
            self.assertTrue(0 <= scope["count"](*args) <= 10)
        bad = universal.check(text, "python", "wrong", specs["wrong"], max_paths=60)
        self.assertNotEqual(bad["status"], "paths_proved", bad)
        self.assertNotEqual(universal.check(text, "python", "h", specs["h"], max_paths=40)["status"], "paths_proved")

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_a_written_assertion_is_checked_before_it_is_relied_on(self):
        text = """
// ensures: result >= 1
int h(int a) {
    int n = 0;
    if (a > 0) n = 1;
    // assert: n >= 1
    return n;
}
// ensures: result >= 0 && result <= 1
int ok(int a) {
    int n = 0;
    if (a > 0) n = 1;
    // assert: n >= 0 && n <= 1
    return n;
}
"""
        specs = project.source_specs(text, "c")
        h = universal.check(text, "c", "h", specs["h"], max_paths=40)
        # the assertion is false when a <= 0: assuming it would "prove" a false contract
        self.assertNotEqual(h["status"], "paths_proved", h)
        ok = universal.check(text, "c", "ok", specs["ok"], max_paths=40)
        self.assertEqual(ok["status"], "paths_proved", ok)


class CBits(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_bitwise_operators_and_shifts(self):
        text = """
// ensures: result >= 0 && result <= 255
int low(int a) { return a & 255; }
// ensures: result == -a - 1
int inv(int a) { return ~a; }
// requires: n >= 0 && n < 31
// ensures: result >= 1
int pow2(int n) { return 1 << n; }
int shl(int a, int n) { return a << n; }
// requires: n >= 0 && n < 32 && a >= 0
int shl_big(int a, int n) { return a << n; }
// requires: n >= 0 && n < 32
int shr(int a, int n) { return a >> n; }
// ensures: result % 2 == 0
unsigned dbl(unsigned a) { return a << 1; }
// ensures: result != 43981
int mix(int a) { int h = (a ^ (a >> 3)) & 1048575; h ^= h >> 7; h &= 65535; return h; }
"""
        specs = project.source_specs(text, "c")
        got = {n: universal.check(text, "c", n, specs.get(n), max_paths=40)
               for n in ("low", "inv", "pow2", "shl", "shl_big", "shr", "dbl", "mix")}
        for name in ("low", "inv", "pow2", "shr", "dbl"):
            self.assertEqual(got[name]["status"], "paths_proved", "%s: %s" % (name, got[name]))
        for name in ("shl", "shl_big"):
            self.assertEqual(got[name]["status"], "counterexample_confirmed", "%s: %s" % (name, got[name]))
        self.assertIn("shift", got["shl"]["failures"][0]["outcome"])
        bad = got["shl_big"]["failures"][0]["inputs"]
        self.assertGreater(bad["a"] << bad["n"], 2**31 - 1)
        # hard for the solver: any answer but a proof is acceptable, and a failure must be real
        self.assertNotEqual(got["mix"]["status"], "paths_proved", got["mix"])
        if got["mix"]["status"] == "counterexample_confirmed":
            a = got["mix"]["failures"][0]["inputs"]["a"]
            h = (a ^ (a >> 3)) & 1048575
            self.assertEqual((h ^ (h >> 7)) & 65535, 43981)

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_no_bitwise_proof_is_contradicted_by_the_model(self):
        rng, tally = random.Random(91), {}
        values = [-2**31, -1000, -100, -5, -1, 0, 1, 2, 3, 4, 5, 7, 8, 31, 32, 33, 99, 255, 999, 4096, 2**30, 2**31 - 1]
        for _ in range(60):
            text, pre, post, model = c_bits_function(rng)
            got = universal.check(text, "c", "f", project.source_specs(text, "c")["f"], max_paths=30)
            self.assertNotEqual(got["status"], "unsupported", "%s\n%s" % (text, got))
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for a in values:
                    for b in values:
                        if eval(pre, {"a": a, "b": b}):
                            out = model(a, b)
                            self.assertIsNotNone(out, "%s\nundefined with a=%d b=%d" % (text, a, b))
                            self.assertTrue(eval(post, {"a": a, "b": b, "result": out[0]}),
                                            "%s\nwith a=%d b=%d returns %d" % (text, a, b, out[0]))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad)), "%s\n%s" % (text, bad))
                out = model(bad["a"], bad["b"])
                self.assertTrue(out is None or not eval(post, dict(bad, result=out[0])), "%s\n%s" % (text, bad))
        print("\nC bit operations: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 3)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 10)


class CArrays(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_pointer_parameters_are_arrays_with_a_length(self):
        text = """
int first(const int *xs, int n) { return xs[0]; }
// requires: len(xs) >= 1
// ensures: result == xs[0]
int first_ok(const int xs[], int n) { return xs[0]; }
// requires: n >= 0 && n <= len(xs)
int sum(const int *xs, int n) { int t = 0; for (int i = 0; i < n; i++) t += xs[i]; return t; }
// requires: n >= 0 && n <= len(xs)
// ensures: result >= 0 && result <= n
int count_pos(const int *xs, int n) {
    int c = 0;
    for (int i = 0; i < n; i++) {
        if (xs[i] > 0) c++;
    }
    return c;
}
// requires: n >= 0 && n <= len(xs)
// ensures: result >= 0 && result <= n
int count_off(const int *xs, int n) {
    int c = 0;
    for (int i = 0; i <= n; i++) {
        if (xs[i] > 0) c++;
    }
    return c;
}
// requires: len(xs) >= 2
void swap01(int *xs) { int t = xs[0]; xs[0] = xs[1]; xs[1] = t; }
// requires: i >= 0 && i < len(xs)
// ensures: result == xs[i] + 1
long plus1(const long *xs, int i) { return xs[i] + 1; }
// requires: n >= 0 && n <= len(xs)
void zero(int *xs, int n) { for (int i = 0; i < n; i++) xs[i] = 0; }
int walk(const int *xs) { return *(xs + 1); }
"""
        specs = project.source_specs(text, "c")
        names = ["first", "first_ok", "sum", "count_pos", "count_off", "swap01", "plus1", "zero", "walk"]
        got = {n: universal.check(text, "c", n, specs.get(n), max_paths=40) for n in names}
        want = {"first": "counterexample_confirmed", "first_ok": "paths_proved", "sum": "counterexample_confirmed",
                "count_pos": "paths_proved", "count_off": "counterexample_confirmed", "swap01": "paths_proved",
                "plus1": "counterexample_confirmed", "walk": "unsupported"}
        for name, status in want.items():
            self.assertEqual(got[name]["status"], status, "%s: %s" % (name, got[name]))
        self.assertEqual(got["first"]["failures"][0]["inputs"]["xs"], [])
        self.assertIn("overflow", got["sum"]["failures"][0]["outcome"])
        self.assertIn("out-of-bounds", got["count_off"]["failures"][0]["outcome"])
        # a loop that writes through the array is never cut: explored, not proved by invariant
        # a loop that writes the array is cut like any other since arrays may be written: with
        # the bounds found for i, no write is out of range
        self.assertEqual(got["zero"]["status"], "paths_proved", got["zero"])

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_no_c_array_proof_is_contradicted_by_the_model(self):
        rng, tally = random.Random(73), {}
        arrays = [[], [0], [5], [-3], [1, 2], [0, -1, 7], [3, 3, 3, 3], [2**31 - 1, 2**31 - 1], [-2**31, 9, 1, 0, 4]]
        probes = [(xs, n, a) for xs in arrays for n in range(-1, 7) for a in (-3, 0, 3, 7)]
        for _ in range(50):
            text, pre, post, model = c_array_function(rng)
            got = universal.check(text, "c", "f", project.source_specs(text, "c")["f"], max_paths=30)
            self.assertNotEqual(got["status"], "unsupported", "%s\n%s" % (text, got))
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for xs, n, a in probes:
                    if eval(pre, {"n": n, "a": a, "xs": xs, "len": len}):
                        out = model(xs, n, a)
                        self.assertIsNotNone(out, "%s\nundefined with xs=%s n=%d a=%d" % (text, xs, n, a))
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": out[0]}),
                                        "%s\nwith xs=%s n=%d a=%d returns %d" % (text, xs, n, a, out[0]))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad, len=len)), "%s\n%s" % (text, bad))
                if bad["n"] <= 100000:
                    out = model(bad["xs"], bad["n"], bad["a"])
                    self.assertTrue(out is None or not eval(post, {"n": bad["n"], "a": bad["a"], "result": out[0]}),
                                    "%s\n%s" % (text, bad))
        print("\nC arrays: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 3)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 10)


class RustLoops(unittest.TestCase):
    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust_loops_are_cut_at_their_heads(self):
        text = """
// requires: n <= 1000
// ensures: result == n * 2
pub fn twice(n: u32) -> u32 { let mut r = 0; for _ in 0..n { r += 2; } r }
// ensures: result == n * 2
pub fn twice_big(n: u32) -> u32 {
    let mut r = 0;
    for _i in 0..n {
        r += 2;
    }
    r
}
// requires: n >= 0 && n <= 1000
// ensures: result == n + 1
pub fn count_wrong(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        i += 1;
    }
    i
}
// requires: a >= 0 && a <= 100 && b >= 0 && b <= 100
// ensures: result == a * b
pub fn mul(a: i64, b: i64) -> i64 {
    let mut r = 0;
    for _k in 0..a {
        r += b;
    }
    r
}
"""
        specs = project.source_specs(text, "rust")
        got = {n: universal.check(text, "rust", n, specs[n], max_paths=40) for n in specs}
        self.assertEqual(got["twice"]["status"], "paths_proved", got["twice"])
        # The failing run takes about two thousand million iterations: on a loaded machine it can
        # exceed the time allowed for one run, and then the honest answer is "bounded". Never a proof.
        self.assertIn(got["twice_big"]["status"], ("counterexample_confirmed", "bounded_no_violation"), got["twice_big"])
        if got["twice_big"]["status"] == "counterexample_confirmed":
            self.assertGreater(got["twice_big"]["failures"][0]["inputs"]["n"], 2**31 - 1)
        self.assertEqual(got["count_wrong"]["status"], "counterexample_confirmed")
        self.assertEqual(got["mul"]["status"], "paths_proved", got["mul"])
        self.assertTrue(got["mul"].get("invariants_found"))

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_no_rust_loop_proof_is_contradicted_by_running_the_function(self):
        rng, tally = random.Random(67), {}
        probes = [(n, a) for n in range(0, 13) for a in (-50, -5, -1, 0, 1, 2, 9, 40, 1000)]
        probes += [(n, a) for n in (1, 2, 3, 40) for a in (2**31 - 1, 2**30, -2**31, 53687091)]
        for _ in range(40):
            text, pre, post, model = c_loop_function(rng)
            body = text[text.index("int r"):].split("\n")
            r0 = body[0].split("=")[1].strip(" ;")
            inner = text[text.index("{", text.index("k < n")) + 1:text.rindex("}", 0, text.index("return r"))]
            inner = inner.replace("k = k + 1;", "").strip()
            inner = re.sub(r"if \(([^)]*)\) ([^;]*;)", r"if \1 { \2 }", inner)
            rust = ("// requires: %s\n// ensures: %s\npub fn f(n: i32, a: i32) -> i32 {\n    let mut r = %s;\n"
                    "    for k in 0..n {\n        %s\n    }\n    r\n}\n"
                    % (pre.replace(" and ", " && "), post, r0, inner))
            got = universal.check(rust, "rust", "f", project.source_specs(rust, "rust")["f"], max_paths=30)
            self.assertNotEqual(got["status"], "unsupported", "%s\n%s" % (rust, got))
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for n, a in probes:
                    if eval(pre, {"n": n, "a": a}):
                        result = model(n, a)
                        self.assertIsNotNone(result, "%s\noverflows with n=%d a=%d" % (rust, n, a))
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": result}),
                                        "%s\nwith n=%d a=%d returns %d" % (rust, n, a, result))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad)), "%s\n%s" % (rust, bad))
                if bad["n"] <= 100000:
                    result = model(bad["n"], bad["a"])
                    self.assertTrue(result is None or not eval(post, dict(bad, result=result)), "%s\n%s" % (rust, bad))
        print("\nRust loops: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 4)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 4)


def rust_array_function(rng):
    """A Rust loop over a slice with random bounds, body, requires and ensures clauses. The model
    gives the result, or None where Rust panics (index out of bounds, overflow)."""
    lo = rng.choice(["0", "0", "1"])
    cmp_ = rng.choice(["<", "<", "<="])
    body = rng.choice(["if xs[i] > 0 { c += 1; }", "c += xs[i];", "if xs[i] > a { c += 1; }",
                       "if xs[i] == a { c = 1; }"])
    pre = rng.choice(["n <= len(xs)", "n <= len(xs)", "n >= 0", "n < len(xs)", "n >= 1 && n <= len(xs)"])
    post = rng.choice(["result >= 0", "result <= n", "result >= 0 && result <= n", "result == n", "result != 3",
                       "result <= 1"])
    text = ("// requires: %s\n// ensures: %s\nfn f(xs: &[i32], n: usize, a: i32) -> i32 {\n    let mut c = 0;\n"
            "    let mut i = %s;\n    while i %s n {\n        %s\n        i += 1;\n    }\n    c\n}\n"
            % (pre, post, lo, cmp_, body))

    def model(xs, n, a):
        c, i = 0, int(lo)
        while (i < n) if cmp_ == "<" else (i <= n):
            if not 0 <= i < len(xs):
                return None
            if body.startswith("if xs[i] > 0"):
                c += xs[i] > 0
            elif body.startswith("c += xs[i]"):
                c += xs[i]
            elif body.startswith("if xs[i] > a"):
                c += xs[i] > a
            else:
                c = 1 if xs[i] == a else c
            if not -2**31 <= c <= 2**31 - 1:
                return None
            i += 1
        return (c,)
    return text, pre.replace("&&", "and"), post.replace("&&", "and"), model


class RustArrays(unittest.TestCase):
    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_slices_and_vectors_are_arrays_with_a_length(self):
        text = """
fn first(xs: &[i32]) -> i32 { xs[0] }
// requires: len(xs) >= 1
// ensures: result == xs[0]
fn first_ok(xs: &[i32]) -> i32 { xs[0] }
fn sum(xs: &[i32]) -> i32 { let mut t = 0; for i in 0..xs.len() { t += xs[i]; } t }
// ensures: result >= 0 && result <= len(xs)
fn count_pos(xs: &Vec<i64>) -> usize {
    let mut c = 0;
    for i in 0..xs.len() {
        if xs[i] > 0 { c += 1; }
    }
    c
}
// requires: n <= len(xs)
// ensures: result <= n
fn count_off(xs: &[i32], n: usize) -> usize {
    let mut c = 0;
    let mut i = 0;
    while i <= n {
        if xs[i] > 0 { c += 1; }
        i += 1;
    }
    c
}
fn hand(xs: &[i32]) -> usize { let ys = xs; ys.len() }
fn write(xs: &mut [i32]) { xs[0] = 1; }
"""
        specs = project.source_specs(text, "rust")
        names = ["first", "first_ok", "sum", "count_pos", "count_off", "hand", "write"]
        got = {n: universal.check(text, "rust", n, specs.get(n), max_paths=40) for n in names}
        want = {"first": "counterexample_confirmed", "first_ok": "paths_proved", "sum": "counterexample_confirmed",
                "count_pos": "paths_proved", "count_off": "counterexample_confirmed", "hand": "unsupported",
                "write": "unsupported"}
        for name, status in want.items():
            self.assertEqual(got[name]["status"], status, "%s: %s" % (name, got[name]))
        self.assertEqual(got["first"]["failures"][0]["inputs"]["xs"], [])
        self.assertIn("overflow", got["sum"]["failures"][0]["outcome"])
        self.assertIn("out-of-bounds", got["count_off"]["failures"][0]["outcome"])

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_no_rust_array_proof_is_contradicted_by_the_model(self):
        rng, tally = random.Random(57), {}
        arrays = [[], [0], [5], [-3], [1, 2], [0, -1, 7], [3, 3, 3, 3], [2**31 - 1, 2**31 - 1], [-2**31, 9, 1, 0, 4]]
        probes = [(xs, n, a) for xs in arrays for n in range(0, 7) for a in (-3, 0, 3, 7)]
        for _ in range(30):
            text, pre, post, model = rust_array_function(rng)
            got = universal.check(text, "rust", "f", project.source_specs(text, "rust")["f"], max_paths=30)
            self.assertNotEqual(got["status"], "unsupported", "%s\n%s" % (text, got))
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for xs, n, a in probes:
                    if eval(pre, {"n": n, "a": a, "xs": xs, "len": len}):
                        out = model(xs, n, a)
                        self.assertIsNotNone(out, "%s\npanics with xs=%s n=%d a=%d" % (text, xs, n, a))
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": out[0]}),
                                        "%s\nwith xs=%s n=%d a=%d returns %d" % (text, xs, n, a, out[0]))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad, len=len)), "%s\n%s" % (text, bad))
                if bad["n"] <= 100000:
                    out = model(bad["xs"], bad["n"], bad["a"])
                    self.assertTrue(out is None or not eval(post, {"n": bad["n"], "a": bad["a"], "result": out[0]}),
                                    "%s\n%s" % (text, bad))
        print("\nRust arrays: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 1)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 8)


class JavaLoops(unittest.TestCase):
    @unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
    def test_java_loops_are_cut_at_their_heads(self):
        text = """public class L {
    // requires: n >= 0 && n <= 1000
    // ensures: result == n * 2
    static int twice(int n) {
        int r = 0;
        for (int i = 0; i < n; i++) {
            r += 2;
        }
        return r;
    }
    // requires: n >= 0 && n <= 1000
    // ensures: result == n + 1
    static int countWrong(int n) {
        int i = 0;
        while (i < n) {
            i = i + 1;
        }
        return i;
    }
    // requires: a >= 0 && a <= 100 && b >= 0 && b <= 100
    // ensures: result == a * b
    static long mul(long a, long b) {
        long r = 0;
        long k = 0;
        while (k < a) {
            r = r + b;
            k++;
        }
        return r;
    }
    // requires: n >= 0 && n <= 100
    // ensures: result == n
    static int flagged(int n) {
        boolean seen = false;
        int k = 0;
        while (k < n) {
            seen = true;
            k++;
        }
        return k;
    }
}
"""
        specs = project.source_specs(text, "java")
        got = {n: universal.check(text, "java", n, specs[n], max_paths=40) for n in specs}
        self.assertEqual(got["twice"]["status"], "paths_proved", got["twice"])
        self.assertTrue(got["twice"].get("invariants_found"))
        self.assertEqual(got["countWrong"]["status"], "counterexample_confirmed")
        self.assertEqual(got["mul"]["status"], "paths_proved", got["mul"])
        # a boolean the loop assigns is not traced, so that loop is never cut: no proof by invariant
        self.assertFalse(got["flagged"].get("invariants_found"), got["flagged"])
        self.assertNotEqual(got["flagged"]["status"], "counterexample_confirmed")

    @unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
    def test_no_java_loop_proof_is_contradicted_by_running_the_method(self):
        rng, tally = random.Random(71), {}
        probes = [(n, a) for n in range(0, 13) for a in (-50, -5, -1, 0, 1, 2, 9, 40, 1000)]
        probes += [(n, a) for n in (1, 2, 3, 40) for a in (2**31 - 1, 2**30, -2**31, 53687091)]
        for _ in range(40):
            text, pre, post, model = c_loop_function(rng)
            wrapped = java_loop_model(model.parts)
            java = "public class L {\n" + text.replace("int f(", "static int f(") + "}\n"
            got = universal.check(java, "java", "f", project.source_specs(java, "java")["f"], max_paths=30)
            self.assertNotEqual(got["status"], "unsupported", "%s\n%s" % (java, got))
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            if got["status"] == "paths_proved":
                for n, a in probes:
                    if eval(pre, {"n": n, "a": a}):
                        result = wrapped(n, a)
                        self.assertTrue(eval(post, {"n": n, "a": a, "result": result}),
                                        "%s\nwith n=%d a=%d returns %d\n%s" % (java, n, a, result, got.get("invariants_found")))
            elif got["status"] == "counterexample_confirmed":
                bad = got["failures"][0]["inputs"]
                self.assertTrue(eval(pre, dict(bad)), "%s\n%s" % (java, bad))
                if bad["n"] <= 100000:
                    self.assertFalse(eval(post, dict(bad, result=wrapped(bad["n"], bad["a"]))), "%s\n%s" % (java, bad))
        print("\nJava loops: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 4)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 4)


class Agreement(unittest.TestCase):
    """Two implementations of the language's meaning must not contradict each other."""

    def compare(self, lang, make, count, seed):
        rng, tally = random.Random(seed), {}
        for k in range(count):
            text = make(rng)
            specs = project.source_specs(text, lang)
            mine = universal.check(text, lang, "f", specs.get("f"), max_paths=60)["status"]
            theirs = api.verify_source(text, lang, specs)["functions"][0]["status"]
            tally[(mine, theirs)] = tally.get((mine, theirs), 0) + 1
            self.assertFalse(mine == "paths_proved" and theirs == "counterexample_confirmed", text)
            self.assertFalse(mine == "counterexample_confirmed" and theirs == "model_proved", text)
        print("\nuniversal vs engine (%s): %s" % (lang, sorted(tally.items(), key=lambda x: -x[1])))
        decided = sum(n for (m, _), n in tally.items() if m in ("paths_proved", "counterexample_confirmed"))
        self.assertGreater(decided, count // 2)

    def test_python_agrees_with_the_engine(self):
        self.compare("python", py_function, 80, 7)

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust_agrees_with_the_engine(self):
        self.compare("rust", rust_function, 40, 9)

    @unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
    def test_java_agrees_with_the_engine(self):
        self.compare("java", java_function, 40, 10)

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_agrees_with_the_engine(self):
        self.compare("c", c_function, 50, 8)


QUANT_OK = '# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: 0 <= result <= len(xs)\n# ensures: all(xs[i] < target for i in range(result))\n# ensures: all(xs[i] >= target for i in range(result, len(xs)))\ndef lower(xs: list[int], target: int) -> int:\n    lo: int = 0\n    hi: int = len(xs)\n    # invariant: 0 <= lo and lo <= hi and hi <= len(xs)\n    # invariant: all(xs[j] < target for j in range(lo))\n    # invariant: all(xs[j] >= target for j in range(hi, len(xs)))\n    while lo < hi:\n        mid: int = (lo + hi) // 2\n        if xs[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n\n\n# raises ValueError: any(xs[i] > xs[i + 1] for i in range(len(xs) - 1))\ndef validate(xs: list[int]) -> None:\n    i: int = 0\n    # invariant: 0 <= i\n    # invariant: all(xs[j] <= xs[j + 1] for j in range(i))\n    while i < len(xs) - 1:\n        if xs[i] > xs[i + 1]:\n            raise ValueError("list is not sorted")\n        i += 1\n'

QUANT_BAD = '# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: all(xs[i] <= target for i in range(result))\ndef wrong_claim(xs: list[int], target: int) -> int:\n    lo: int = 0\n    hi: int = len(xs)\n    # invariant: 0 <= lo and lo <= hi and hi <= len(xs)\n    # invariant: all(xs[j] <= target for j in range(lo))\n    while lo < hi:\n        mid: int = (lo + hi) // 2\n        if xs[mid] <= target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo + 1\n\n\n# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: 0 <= result <= len(xs)\n# ensures: all(xs[i] < target for i in range(result))\n# ensures: all(xs[i] >= target for i in range(result, len(xs)))\ndef wrong_code(xs: list[int], target: int) -> int:\n    lo: int = 0\n    hi: int = len(xs)\n    # invariant: 0 <= lo and lo <= hi and hi <= len(xs)\n    # invariant: all(xs[j] < target for j in range(lo))\n    # invariant: all(xs[j] >= target for j in range(hi, len(xs)))\n    while lo < hi:\n        mid: int = (lo + hi) // 2\n        if xs[mid] <= target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n\n\n# ensures: all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i + 1, len(xs)))\ndef unsorted_claim(xs: list[int]) -> int:\n    return 0\n\n\n# requires: all(xs[i] != xs[i + 1] for i in range(len(xs) - 1))\n# ensures: all(xs[i] != xs[j] for i in range(len(xs)) for j in range(i + 1, len(xs)))\ndef not_transitive(xs: list[int]) -> int:\n    return 0\n\n\n# requires: any(x < 0 for x in xs)\n# ensures: result == 1\ndef has_negative(xs: list[int]) -> int:\n    for x in xs:\n        if x < 0:\n            return 1\n    return 0\n\n\n# ensures: result == 0 or any(x < 0 for x in xs)\ndef wrong_any(xs: list[int]) -> int:\n    if len(xs) > 0:\n        return 1\n    return 0\n'


class Quantified(unittest.TestCase):
    """Contracts and invariants in the wording an agent uses: all(...) and any(...)."""

    def run_all(self, text):
        specs = project.source_specs(text, "python")
        return {n: universal.check(text, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}

    def test_search_over_a_sorted_list_is_proved_from_the_neighbour_form(self):
        got = self.run_all(QUANT_OK)
        self.assertEqual(got, {"lower": "paths_proved", "validate": "paths_proved"})

    def test_wrong_code_and_wrong_claims_are_never_proved(self):
        got = self.run_all(QUANT_BAD)
        for name, status in got.items():
            self.assertNotEqual(status, "paths_proved", name)
        for name in ("wrong_claim", "unsorted_claim", "wrong_any"):
            self.assertEqual(got[name], "counterexample_confirmed", name)

    def test_only_a_transitive_order_is_extended(self):
        self.assertEqual(universal.ordered_consequences("all(xs[i] != xs[i + 1] for i in range(len(xs) - 1))"), [])
        self.assertEqual(universal.ordered_consequences("all(xs[i] <= xs[i + 2] for i in range(len(xs) - 1))"), [])
        self.assertEqual(universal.ordered_consequences("all(xs[i] <= ys[i + 1] for i in range(len(xs) - 1))"), [])
        self.assertEqual(len(universal.ordered_consequences("all(a[k] < a[k + 1] for k in range(len(a) - 1))")), 1)


PARTIAL = '# requires: xs is a nice list\n# ensures: result >= 0\n# ensures: result is the number of positive elements\ndef f(xs: list[int], n: int) -> int:\n    if n > 0:\n        return n\n    return 0\n\n\n# ensures: result >= 1\n# ensures: result is big\ndef g(n: int) -> int:\n    return n\n\n\n# requires: n is small\n# ensures: result >= 1\ndef h(n: int) -> int:\n    return n\n'

SLOW = """
# ensures: result >= 0
def slow(xs: list[int]) -> int:
    n: int = 0
    for a in xs:
        for b in xs:
            for c in xs:
                if a < b and b < c:
                    n += 1
    return n
"""


class PartialContracts(unittest.TestCase):
    """A clause outside the clause language is set aside and named; the rest is checked."""

    def run_all(self, text):
        specs = project.source_specs(text, "python")
        return {n: universal.check(text, "python", n, specs.get(n), 60, 4000) for n in specs}

    def test_an_unread_guarantee_is_never_a_full_proof(self):
        got = self.run_all(PARTIAL)
        self.assertEqual(got["f"]["status"], "partly_proved")
        self.assertEqual(len(got["f"]["unchecked_clauses"]), 2)
        self.assertNotIn("cases", got["f"])
        self.assertIn("partly_proved", project.WORDS)
        self.assertNotIn("partly_proved", project.QUIET)
        self.assertNotIn("partly_proved", project.FINAL)

    def test_inputs_of_a_shape_that_chance_hardly_meets(self):
        from ap.engine import testing
        need = ['0 < x.find("/") < len(x) - 1', 'all(i == x.find("/") or "0" <= x[i] <= "9" for i in range(len(x)))',
                'x[0] != "0"', 'x[x.find("/") + 1] != "0"']
        spec = {"requires": need, "ensures": ["result * int(x.split('/')[1]) <= int(x.split('/')[0])"]}
        good = "def f(x: str) -> int:\n    a, b = x.split('/')\n    return int(a) // int(b)\n"
        got = testing.python(good, "f", spec)
        self.assertGreater(got["ran"], 50)
        self.assertIsNone(got["failure"])
        self.assertEqual([], got["unread"])
        self.assertIsNotNone(testing.python(good.replace("//", "// 1 + "), "f", spec)["failure"])
        got = testing.python(good, "f", {"requires": ["len(x) < 0"], "ensures": ["result == 5"]})
        self.assertEqual((0, None), (got["ran"], got["failure"]))       # nothing can meet it: nothing is claimed

    def test_what_may_be_run_but_not_traced(self):
        from ap.engine import testing
        def run(body, head=""):
            return testing.python(head + "def f(n: int) -> str:\n    " + body.replace("\n", "\n    ") + "\n", "f",
                                  {"requires": ["0 <= n <= 50"], "ensures": ["int(result, 2) == n"]})
        self.assertIsNone(run("return bin(n)")["failure"])
        self.assertGreater(run("return bin(n)")["ran"], 100)
        self.assertEqual("ensures", "ensures" if run("return bin(n + 1)")["failure"].get("clause") else "")
        self.assertIsNone(run("import math\nreturn bin(math.gcd(n, 0))")["failure"])
        self.assertGreater(run("x: List[int] = []\nreturn bin(n)")["ran"], 100)      # Python never works out this note
        got = run("return re.sub('b', 'b', bin(n))")            # the import was forgotten
        self.assertIn("NameError", got["failure"]["outcome"])
        for body, head in (("import os\nreturn os.getcwd()", ""), ("return open('x').read()", ""), ("return eval('n')", ""),
                           ("from os import path\nreturn path.sep", ""), ("return helper(n)", "from other import *\n"),
                           ("return helper(n)", "globals()['helper'] = bin\n"), ("return helper(n)", "try:\n    helper = bin\nfinally:\n    pass\n"),
                           ("import json\nreturn json.codecs.builtins.open('x').read()", "")):
            with self.subTest(body):
                self.assertIn("skipped", run(body, head))

    def test_a_text_constant_of_the_code_is_tried_as_input(self):
        from ap.engine import testing
        text = ('# ensures: result == x.lower()\ndef f(x: str) -> str:\n    """Lower case."""\n'
                '    if x == "QZ#7":\n        return x\n    return x.lower()\n')
        got = testing.python(text, "f", project.source_specs(text, "python")["f"])
        self.assertEqual({"x": "QZ#7"}, got["failure"]["inputs"])

    def test_a_clause_the_proof_cannot_read_is_tested(self):
        from ap.engine import testing
        text = ("# ensures: result == x.lower()\ndef wrong(x: str) -> str:\n    return x\n\n"
                "# ensures: result == x + x[:0].lower()\ndef right(x: str) -> str:\n    return x\n\n"
                "# ensures: result.no_such_method() == 3\ndef odd(x: str) -> str:\n    return x\n")
        specs, got = project.source_specs(text, "python"), self.run_all(text)
        self.assertEqual({"partly_proved"}, {r["status"] for r in got.values()})
        got = {n: testing.add(r, text, "python", n, specs[n]) for n, r in got.items()}
        self.assertEqual("counterexample_confirmed", got["wrong"]["status"])
        self.assertEqual("partly_proved", got["right"]["status"])       # a test adds no proof
        self.assertIn("which is no proof", got["right"]["reason"])
        self.assertEqual("partly_proved", got["odd"]["status"])
        self.assertIn("could not be tested either", got["odd"]["reason"])

    def test_a_failure_of_a_readable_clause_is_still_reported(self):
        got = self.run_all(PARTIAL)
        self.assertEqual(got["g"]["status"], "counterexample_confirmed")
        self.assertEqual(got["g"]["unchecked_clauses"], ["ensures: result is big"])

    def test_no_failure_is_reported_past_an_unread_precondition(self):
        got = self.run_all(PARTIAL)
        self.assertEqual(got["h"]["status"], "unsupported")

    def test_a_function_that_takes_too_long_is_not_decided(self):
        before = os.environ.get("ANYPROOF_FUNCTION_SECONDS")
        os.environ["ANYPROOF_FUNCTION_SECONDS"] = "3"
        try:
            got = universal.check(SLOW, "python", "slow", project.source_specs(SLOW, "python")["slow"], 100000, 4000)
        finally:
            os.environ["ANYPROOF_FUNCTION_SECONDS"] = before
        self.assertIn(got["status"], ("inconclusive", "bounded_no_violation", "paths_proved"))
        self.assertFalse(universal.BUDGET["active"])
        after = universal.check("def k(n: int) -> int:\n    return n\n", "python", "k", None, 60, 4000)
        self.assertEqual(after["status"], "paths_proved")


BUILDING = '# ensures: len(result) == len(xs)\n# ensures: all(result[i] == 2 * xs[i] for i in range(len(xs)))\ndef doubled(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    # invariant: all(out[j] == 2 * xs[j] for j in range(i))\n    while i < len(xs):\n        out.append(2 * xs[i])\n        i += 1\n    return out\n\n\n# ensures: all(result[i] >= 0 for i in range(len(result)))\n# ensures: len(result) <= len(xs)\ndef keep_nonneg(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    # invariant: all(out[j] >= 0 for j in range(len(out)))\n    # invariant: len(out) <= _ap_i20\n    for x in xs:\n        if x >= 0:\n            out.append(x)\n    return out\n\n\n# requires: k >= 1\n# ensures: len(result) == k\n# ensures: all(result[i] == i * i for i in range(k))\ndef squares(k: int) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= k and len(out) == i\n    # invariant: all(out[j] == j * j for j in range(i))\n    while i < k:\n        out.append(i * i)\n        i += 1\n    return out\n\n\n# ensures: len(result) == len(xs)\n# ensures: all(result[i] == 2 * xs[i] for i in range(len(xs)))\ndef doubled_wrong(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    # invariant: all(out[j] == 2 * xs[j] for j in range(i))\n    while i < len(xs):\n        if xs[i] == 7:\n            out.append(13)\n        else:\n            out.append(2 * xs[i])\n        i += 1\n    return out\n\n\n# ensures: len(result) == len(xs) + 1\ndef off_by_one(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    while i < len(xs):\n        out.append(xs[i])\n        i += 1\n    return out\n\n\n# ensures: all(result[i] > 0 for i in range(len(result)))\ndef weak_invariant(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs)\n    while i < len(xs):\n        if xs[i] > 0:\n            out.append(xs[i])\n        i += 1\n    return out\n\n\n# ensures: len(result) == len(xs)\ndef aliased(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    other = out\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    while i < len(xs):\n        other.append(xs[i])\n        i += 1\n    return out\n'

BUILDING_OTHERS = '# ensures: len(result) == len(xs)\n# ensures: all(result[i] == (xs[i] > 0) for i in range(len(xs)))\ndef flags(xs: list[int]) -> list[bool]:\n    out: list[bool] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    # invariant: all(out[j] == (xs[j] > 0) for j in range(i))\n    while i < len(xs):\n        out.append(xs[i] > 0)\n        i += 1\n    return out\n\n\n# requires: n >= 0\n# ensures: len(result) == n\n# ensures: all(result[i] == "ab" for i in range(n))\ndef copies(n: int) -> list[str]:\n    out: list[str] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= n and len(out) == i\n    # invariant: all(out[j] == "ab" for j in range(i))\n    while i < n:\n        out.append("a" + "b")\n        i += 1\n    return out\n\n\n# requires: n >= 0\n# ensures: all(len(result[i]) == 3 for i in range(n))\ndef copies_wrong(n: int) -> list[str]:\n    out: list[str] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= n and len(out) == i\n    # invariant: all(len(out[j]) == 3 for j in range(i))\n    while i < n:\n        out.append("ab")\n        i += 1\n    return out\n'


class ListBuilding(unittest.TestCase):
    """A loop with an invariant may carry a list of integers that the function is building."""

    def test_a_built_list_is_proved_or_refuted_like_any_local(self):
        specs = project.source_specs(BUILDING, "python")
        got = {n: universal.check(BUILDING, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        for name in ("doubled", "keep_nonneg", "squares"):
            self.assertEqual(got[name], "paths_proved", name)
        self.assertEqual(got["off_by_one"], "counterexample_confirmed")
        for name in ("doubled_wrong", "weak_invariant"):
            self.assertIn(got[name], ("inconclusive", "counterexample_confirmed", "bounded_no_violation"), name)
        self.assertEqual(got["aliased"], "unsupported")

    def test_lists_of_strings_and_booleans(self):
        specs = project.source_specs(BUILDING_OTHERS, "python")
        got = {n: universal.check(BUILDING_OTHERS, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got["flags"], "paths_proved")
        self.assertEqual(got["copies"], "paths_proved")
        self.assertNotEqual(got["copies_wrong"], "paths_proved")


CALLS_WITH_LISTS = '# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: 0 <= result and result <= len(xs)\n# ensures: all(xs[i] < target for i in range(result))\n# ensures: all(xs[i] >= target for i in range(result, len(xs)))\ndef lower(xs: list[int], target: int) -> int:\n    lo: int = 0\n    hi: int = len(xs)\n    # invariant: 0 <= lo and lo <= hi and hi <= len(xs)\n    # invariant: all(xs[j] < target for j in range(lo))\n    # invariant: all(xs[j] >= target for j in range(hi, len(xs)))\n    while lo < hi:\n        mid: int = (lo + hi) // 2\n        if xs[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n\n\n# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: result == (any(xs[i] == target for i in range(len(xs))))\ndef contains(xs: list[int], target: int) -> bool:\n    at: int = lower(xs, target)\n    return at < len(xs) and xs[at] == target\n\n\n# ensures: result >= 0\ndef unsorted_caller(xs: list[int], target: int) -> int:\n    return lower(xs, target)\n\n\n# requires: all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))\n# ensures: result == (any(xs[i] == target for i in range(len(xs))))\ndef contains_wrong(xs: list[int], target: int) -> bool:\n    at: int = lower(xs, target)\n    return at < len(xs) and xs[at] >= target\n'


class ListCalls(unittest.TestCase):
    """A call that passes a list of integers is taken by the callee's contract."""

    def test_a_caller_is_proved_from_the_contract_of_a_proved_search(self):
        specs = project.source_specs(CALLS_WITH_LISTS, "python")
        got = {n: universal.check(CALLS_WITH_LISTS, "python", n, specs.get(n), 60, 4000) for n in specs}
        self.assertEqual(got["lower"]["status"], "paths_proved")
        self.assertEqual(got["contains"]["status"], "paths_proved")
        self.assertIn("lower", got["contains"].get("relies_on_contracts", []))
        self.assertEqual(got["unsorted_caller"]["status"], "counterexample_confirmed")
        self.assertEqual(got["contains_wrong"]["status"], "counterexample_confirmed")

    def test_a_caller_is_not_proved_from_a_contract_that_is_not_proved(self):
        text = CALLS_WITH_LISTS.replace("if xs[mid] < target:", "if xs[mid] <= target:")
        specs = project.source_specs(text, "python")
        self.assertNotEqual(universal.check(text, "python", "lower", specs["lower"], 60, 4000)["status"], "paths_proved")
        self.assertNotEqual(universal.check(text, "python", "contains", specs["contains"], 60, 4000)["status"],
                            "paths_proved")


TWO_LOOPS = '# raises ValueError: any(xs[i] > xs[i + 1] for i in range(len(xs) - 1))\n# ensures: 0 <= result and result <= len(xs)\n# ensures: all(xs[i] < target for i in range(result))\ndef checked_lower(xs: list[int], target: int) -> int:\n    i: int = 0\n    # invariant: 0 <= i\n    # invariant: all(xs[j] <= xs[j + 1] for j in range(i))\n    while i < len(xs) - 1:\n        if xs[i] > xs[i + 1]:\n            raise ValueError("not sorted")\n        i += 1\n    lo: int = 0\n    hi: int = len(xs)\n    # invariant: all(xs[j] <= xs[j + 1] for j in range(len(xs) - 1))\n    # invariant: 0 <= lo and lo <= hi and hi <= len(xs)\n    # invariant: all(xs[j] < target for j in range(lo))\n    while lo < hi:\n        mid: int = (lo + hi) // 2\n        if xs[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n'


class TwoLoops(unittest.TestCase):
    def test_sortedness_established_by_one_loop_serves_the_next(self):
        spec = project.source_specs(TWO_LOOPS, "python")["checked_lower"]
        self.assertEqual(universal.check(TWO_LOOPS, "python", "checked_lower", spec, 60, 4000)["status"], "paths_proved")
        wrong = TWO_LOOPS.replace("    # invariant: all(xs[j] <= xs[j + 1] for j in range(len(xs) - 1))\n", "")
        self.assertNotEqual(universal.check(wrong, "python", "checked_lower", spec, 60, 4000)["status"], "paths_proved")


STRINGS = '# ensures: len(result) == len(a) + len(b) + 1\ndef dash(a: str, b: str) -> str:\n    return "-".join([a, b])\n\n\n# requires: len(ch) == 1 and "0" <= ch and ch <= "9"\n# ensures: 0 <= result and result <= 9\ndef digit(ch: str) -> int:\n    return ord(ch) - 48\n\n\n# ensures: 0 <= result and result <= 9\ndef digit_wrong(ch: str) -> int:\n    if len(ch) != 1:\n        return 0\n    return ord(ch) - 48\n\n\n# ensures: len(result) == len(a) + len(b)\ndef dash_wrong(a: str, b: str) -> str:\n    return "-".join([a, b])\n\n\n# requires: len(ch) == 1\n# ensures: result <= 200000\ndef high(ch: str) -> int:\n    return ord(ch)\n\n\n# requires: len(ch) == 1\n# ensures: 0 <= result and result <= 1114111\ndef any_code(ch: str) -> int:\n    return ord(ch)\n'


class Strings(unittest.TestCase):
    def run_all(self):
        specs = project.source_specs(STRINGS, "python")
        return {n: universal.check(STRINGS, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}

    def test_join_and_ord_are_traced(self):
        got = self.run_all()
        self.assertEqual(got["dash"], "paths_proved")
        self.assertEqual(got["digit"], "paths_proved")
        self.assertEqual(got["digit_wrong"], "counterexample_confirmed")
        self.assertEqual(got["dash_wrong"], "counterexample_confirmed")

    def test_ord_of_a_high_character_is_not_bounded(self):
        got = self.run_all()
        self.assertNotEqual(got["high"], "paths_proved")
        self.assertEqual(got["any_code"], "paths_proved")
        self.assertEqual(ord(chr(0x10FFFF)), 1114111)


FALSE_ABOUT_A_SLICE = 'ELLIPSIS = "..."\n\n# requires: max_len >= 3\n# ensures: implies(len(s) > max_len + 40, result[5] != "q")\ndef truncate(s: str, max_len: int) -> str:\n    if len(s) <= max_len:\n        return s\n    return s[: max_len - len(ELLIPSIS)] + ELLIPSIS\n'

SLICES = '# ensures: len(result) <= 3\n# ensures: implies(len(s) >= 3, len(result) == 3)\ndef head(s: str) -> str:\n    return s[:3]\n\n\n# ensures: len(result) == max(len(s) - 1, 0)\ndef tail(s: str) -> str:\n    return s[1:]\n\n\n# ensures: implies(len(s) >= 2, result == s[len(s) - 2] + s[len(s) - 1])\ndef last_two(s: str) -> str:\n    return s[-2:]\n\n\n# ensures: len(result) == b - a\ndef mid_wrong(s: str, a: int, b: int) -> str:\n    return s[a:b]\n\n\n# requires: 0 <= a and a <= b and b <= len(s)\n# ensures: len(result) == b - a\ndef mid(s: str, a: int, b: int) -> str:\n    return s[a:b]\n'


class AbandonedValues(unittest.TestCase):
    """A false proof found on 28 December 2026: a value the function used concretely (a sliced
    str) had other possible values; the runs asked for them did not reach them, the request was
    dropped after four tries, and the exploration was closed as a proof."""

    def spec(self):
        return project.source_specs(FALSE_ABOUT_A_SLICE, "python")["truncate"]

    def test_a_false_clause_about_a_sliced_string_is_not_proved(self):
        got = universal.check(FALSE_ABOUT_A_SLICE, "python", "truncate", self.spec(), 60, 4000)
        self.assertEqual(got["status"], "counterexample_confirmed", got)

    def test_slices_of_a_string_are_followed_exactly(self):
        specs = project.source_specs(SLICES, "python")
        got = {n: universal.check(SLICES, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"head": "paths_proved", "tail": "paths_proved", "last_two": "paths_proved",
                               "mid_wrong": "counterexample_confirmed", "mid": "paths_proved"})

    def test_giving_up_on_another_value_is_never_a_proof(self):
        tracer, real = universal.PythonTracer, universal.PythonTracer.run

        def run(self, vals, plain=False):       # runs that do not use the input the solver asked for
            return real(self, [("X" * 30 if isinstance(v, str) and len(v) > 3 else v) for v in vals], plain)

        tracer.run = run
        try:
            got = universal.check(FALSE_ABOUT_A_SLICE, "python", "truncate", self.spec(), 60, 4000)
        finally:
            tracer.run = real
        self.assertNotEqual(got["status"], "paths_proved", got)


LIST_RESULTS = '# ensures: len(result) == len(xs)\n# ensures: all(result[i] == xs[i] * 2 for i in range(len(xs)))\ndef doubled(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    i: int = 0\n    # invariant: 0 <= i and i <= len(xs) and len(out) == i\n    # invariant: all(out[j] == xs[j] * 2 for j in range(i))\n    while i < len(xs):\n        out.append(xs[i] * 2)\n        i += 1\n    return out\n\n\n# requires: len(xs) > 0\n# ensures: result == xs[0] * 2\ndef first_doubled(xs: list[int]) -> int:\n    ys = doubled(xs)\n    return ys[0]\n\n\n# requires: len(xs) > 0\n# ensures: result == xs[0] * 3\ndef first_wrong(xs: list[int]) -> int:\n    ys = doubled(xs)\n    return ys[0]\n\n\n# ensures: len(result) == len(xs)\n# ensures: all(result[i] == xs[i] * 4 for i in range(len(xs)))\ndef quadrupled(xs: list[int]) -> list[int]:\n    return doubled(doubled(xs))\n\n\n# ensures: len(result) == len(xs)\ndef same(xs: list[int]) -> list[int]:\n    return xs\n\n\n# requires: len(xs) > 0\n# ensures: xs[0] == old_first\ndef through_alias(xs: list[int], old_first: int) -> int:\n    ys = same(xs)\n    ys[0] = old_first + 1\n    return 0\n'


class ListResults(unittest.TestCase):
    def test_a_helper_that_returns_a_new_list_is_taken_by_its_contract(self):
        specs = project.source_specs(LIST_RESULTS, "python")
        got = {n: universal.check(LIST_RESULTS, "python", n, specs.get(n), 60, 4000) for n in specs}
        self.assertEqual(got["first_doubled"]["status"], "paths_proved")
        self.assertEqual(got["first_doubled"]["relies_on_contracts"], ["doubled"])
        self.assertEqual(got["quadrupled"]["status"], "paths_proved")
        self.assertEqual(got["first_wrong"]["status"], "counterexample_confirmed")
        self.assertNotEqual(got["through_alias"]["status"], "paths_proved")

    def test_only_a_list_made_inside_counts_as_new(self):
        import ast

        def new(body):
            tree = ast.parse("def f(xs: list[int], c: bool) -> list[int]:\n" + body)
            return universal.returns_new_list(tree, tree.body[0])

        self.assertTrue(new("    out: list[int] = []\n    out.append(1)\n    return out\n"))
        self.assertTrue(new("    return [x for x in xs]\n"))
        self.assertTrue(new("    return xs[:]\n"))
        self.assertFalse(new("    return xs\n"))
        self.assertFalse(new("    out = xs\n    return out\n"))
        self.assertFalse(new("    out = []\n    if c:\n        out = xs\n    return out\n"))
        self.assertFalse(new("    out = xs if c else []\n    return out\n"))
        self.assertFalse(new("    a = b = []\n    for out in [xs]:\n        pass\n    return out\n"))
        self.assertFalse(new("    return helper(xs)\n"))
        both = ast.parse("def ins(xs: list[int], v: int) -> list[int]:\n    return xs[:] + [v]\n"
                         "def same(xs: list[int]) -> list[int]:\n    return xs\n"
                         "def loop(xs: list[int]) -> list[int]:\n    return loop(xs)\n"
                         "def a(xs: list[int]) -> list[int]:\n    out = []\n    out = ins(out, 1)\n    return out\n"
                         "def b(xs: list[int]) -> list[int]:\n    out = same(xs)\n    return out\n"
                         "def c(xs: list[int], ins) -> list[int]:\n    return ins(xs, 1)\n")
        by = {n.name: n for n in both.body}
        self.assertTrue(universal.returns_new_list(both, by["a"]))
        self.assertFalse(universal.returns_new_list(both, by["b"]))
        self.assertFalse(universal.returns_new_list(both, by["c"]))
        self.assertFalse(universal.returns_new_list(both, by["loop"]))


RAISING_HELPERS = '# raises ValueError: k <= 0\n# ensures: result == n // k\ndef per(n: int, k: int) -> int:\n    if k <= 0:\n        raise ValueError("k")\n    return n // k\n\n\n# raises ValueError: k <= 0\n# ensures: result == n // k + 1\ndef guarded(n: int, k: int) -> int:\n    if k <= 0:\n        raise ValueError("k")\n    return per(n, k) + 1\n\n\n# raises ValueError: k <= 0\n# ensures: result == n // k + 1\ndef unguarded(n: int, k: int) -> int:\n    return per(n, k) + 1\n\n\n# ensures: result == n // k + 1\ndef forgets_the_raise(n: int, k: int) -> int:\n    return per(n, k) + 1\n\n\n# raises ValueError: k <= 0\n# ensures: result == n // k + 2\ndef wrong_result(n: int, k: int) -> int:\n    if k <= 0:\n        raise ValueError("k")\n    return per(n, k) + 1\n\n\n# raises ValueError: k < 0\n# ensures: result == n // k\ndef lying(n: int, k: int) -> int:\n    if k <= 0:\n        raise ValueError("k")\n    return n // k\n\n\n# requires: k >= 0\n# ensures: result >= 0 or result < 0\ndef trusts_the_liar(n: int, k: int) -> int:\n    return lying(n, k)\n\n\n# ensures: result == -1 or result == n // k\ndef catches(n: int, k: int) -> int:\n    try:\n        return per(n, k)\n    except ValueError:\n        return -1\n'


class RaisingHelpers(unittest.TestCase):
    """A helper with a raises clause is taken by its contract where the caller's path excludes
    the raise conditions, and followed where it does not."""

    def test_callers_of_a_helper_that_raises(self):
        specs = project.source_specs(RAISING_HELPERS, "python")
        got = {n: universal.check(RAISING_HELPERS, "python", n, specs.get(n), 60, 4000) for n in specs}
        status = {n: r["status"] for n, r in got.items()}
        self.assertEqual(status, {
            "per": "paths_proved", "guarded": "paths_proved", "unguarded": "paths_proved",
            "forgets_the_raise": "counterexample_confirmed", "wrong_result": "counterexample_confirmed",
            "lying": "counterexample_confirmed", "trusts_the_liar": "counterexample_confirmed",
            "catches": "paths_proved"})
        self.assertEqual(got["guarded"]["relies_on_contracts"], ["per"])


EVERY_CHARACTER = """
# requires: 0 <= d and d <= 9
# ensures: len(result) == 1 and "0" <= result and result <= "9"
def digit_char(d: int) -> str:
    return "0123456789"[d]


# requires: n >= 1
# ensures: all("0" <= result[k] and result[k] <= "9" for k in range(len(result)))
def decimal(n: int) -> str:
    out = digit_char(n % 10)
    n = n // 10
    # invariant: n >= 0 and len(out) >= 1
    # invariant: all("0" <= out[k] and out[k] <= "9" for k in range(len(out)))
    while n > 0:
        out = digit_char(n % 10) + out
        n = n // 10
    return out


# requires: n >= 1
# ensures: all("1" <= result[k] and result[k] <= "9" for k in range(len(result)))
def decimal_wrong(n: int) -> str:
    out = digit_char(n % 10)
    n = n // 10
    # invariant: n >= 0 and len(out) >= 1
    while n > 0:
        out = digit_char(n % 10) + out
        n = n // 10
    return out
"""


class EveryCharacter(unittest.TestCase):
    """'Every character of s is ...' has two equivalent encodings; the regular-language one is
    tried when the quantifier did not settle the function."""

    def test_the_two_encodings_agree_with_python(self):
        import z3
        s, n = z3.String("s"), z3.Int("n")
        clauses = ['all("0" <= s[k] and s[k] <= "9" for k in range(len(s)))',
                   'any(s[k] == "a" or s[k] > "y" for k in range(len(s)))',
                   'all(c != " " and not (c < "b") for c in s)', 'any(c == "x" or c == "z" for c in s)',
                   'all(("a" <= c and c <= "f") or c != "q" for c in s)', 'any("b" > c for c in s)',
                   'all("0" <= s[k] and s[k] <= "9" for k in range(n))', 'any(s[k] == "a" for k in range(n))']
        words = ["", "a", "0", "9", "z", " ", "b", "q", "x", "ab", "a0", "zz", "0 9", "bq", "f", "yz", "\x00",
                 "/", ":", "a/", chr(0x2FFFF), "0a9"]
        for on in (False, True):
            universal.CHAR_CLASSES["on"] = on
            try:
                for text in clauses:
                    term = universal.PyClause(text)({"s": s, "n": n})
                    self.assertEqual(on, "re." in term.sexpr() or "str.in_re" in term.sexpr(), text)
                    for w in words:
                        for k in (range(0, len(w) + 1) if "range(n)" in text else [0]):
                            solver = z3.Solver()
                            solver.add(s == universal.value(w), n == k, term)
                            self.assertEqual(solver.check() == z3.sat, eval(text, {"s": w, "n": k}), (on, text, w, k))
            finally:
                universal.CHAR_CLASSES["on"] = False

    def test_a_string_built_from_digits(self):
        specs = project.source_specs(EVERY_CHARACTER, "python")
        got = {n: universal.check(EVERY_CHARACTER, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got["decimal"], "paths_proved")
        self.assertNotEqual(got["decimal_wrong"], "paths_proved")


C_QUANTIFIED = '// requires: n > 0 && len(a) >= n\n// ensures: forall(k, 0, n, a[k] <= result)\nint max_of(const int *a, int n) {\n    int best = a[0];\n    int i = 1;\n    // invariant: 1 <= i && i <= n\n    // invariant: forall(k, 0, i, a[k] <= best)\n    while (i < n) {\n        if (a[i] > best) best = a[i];\n        i++;\n    }\n    return best;\n}\n\n\n// requires: n > 0 && len(a) >= n\n// ensures: forall(k, 0, n, a[k] <= result)\nint max_wrong(const int *a, int n) {\n    int best = a[0];\n    int i = 1;\n    // invariant: 1 <= i && i <= n\n    // invariant: forall(k, 0, i, a[k] <= best)\n    while (i < n) {\n        if (a[i] > best && i > 1) best = a[i];\n        i++;\n    }\n    return best;\n}\n\n'

RUST_QUANTIFIED = '// requires: n > 0 && a.len() >= n\n// ensures: forall(k, 0, n, a[k] <= result)\npub fn max_of(a: &[i32], n: usize) -> i32 {\n    let mut best = a[0];\n    let mut i = 1;\n    // invariant: 1 <= i && i <= n\n    // invariant: forall(k, 0, i, a[k] <= best)\n    while i < n {\n        if a[i] > best { best = a[i]; }\n        i += 1;\n    }\n    best\n}\n\n\n// requires: n > 0 && a.len() >= n\n// ensures: forall(k, 0, n, a[k] <= result)\npub fn max_wrong(a: &[i32], n: usize) -> i32 {\n    let mut best = a[0];\n    let mut i = 1;\n    // invariant: 1 <= i && i <= n\n    // invariant: forall(k, 0, i, a[k] <= best)\n    while i < n {\n        if a[i] > best && i > 1 { best = a[i]; }\n        i += 1;\n    }\n    best\n}\n\n'


class QuantifiedInvariantsElsewhere(unittest.TestCase):
    """forall(...) in an invariant comment is not a call of the program, and the length of a
    slice may be written as the language writes it."""

    def run_all(self, text, lang):
        specs = project.source_specs(text, lang)
        return {n: universal.check(text, lang, n, specs.get(n), 60, 4000)["status"] for n in specs}

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c(self):
        got = self.run_all(C_QUANTIFIED, "c")
        self.assertEqual(got["max_of"], "paths_proved", got)
        self.assertNotEqual(got["max_wrong"], "paths_proved", got)

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust(self):
        got = self.run_all(RUST_QUANTIFIED, "rust")
        self.assertEqual(got["max_of"], "paths_proved", got)
        self.assertNotEqual(got["max_wrong"], "paths_proved", got)

    def test_comments_are_not_code(self):
        src = '{ int a = f(1); // forall(k, 0, n, a[k])\n char *s = "// g("; /* h(2) */ return a; }'
        self.assertEqual(universal.without_comments(src), '{ int a = f(1); \n char *s = "// g(";   return a; }')
        self.assertEqual(universal.c_ops("a.len() >= n && b.length > 0 && c.length() == 1"),
                         "len(a) >= n  and  len(b) > 0  and  c.length() == 1")


JAVA_ARRAYS = 'class A {\n    // requires: n > 0 && a.length >= n\n    // ensures: forall(k, 0, n, a[k] <= result)\n    static int maxOf(int[] a, int n) {\n        int best = a[0];\n        int i = 1;\n        // invariant: 1 <= i && i <= n\n        // invariant: forall(k, 0, i, a[k] <= best)\n        while (i < n) {\n            if (a[i] > best) best = a[i];\n            i++;\n        }\n        return best;\n    }\n\n    // requires: lo <= hi\n    // ensures: result >= lo && result <= hi\n    static int clamp(int x, int lo, int hi) {\n        if (x < lo) return lo;\n        if (x > hi) return hi;\n        return x;\n    }\n}\n'

JAVA_ARRAYS_NEGATIVE = 'class B {\n    // requires: n > 0\n    // ensures: result >= a[0]\n    static int noLength(int[] a, int n) {\n        int best = a[0];\n        for (int i = 1; i < n; i++) { if (a[i] > best) best = a[i]; }\n        return best;\n    }\n\n    // requires: a.length >= 2\n    // ensures: result >= a[0] && result > a[1]\n    static int wrong(int[] a) {\n        return a[0] > a[1] ? a[0] : a[1];\n    }\n\n    // requires: a.length >= 2\n    // ensures: result >= a[0] && result >= a[1]\n    static long wide(long[] a) {\n        return a[0] > a[1] ? a[0] : a[1];\n    }\n\n    // requires: a.length >= 1\n    // ensures: result == 0\n    static int writes(int[] a) {\n        a[0] = 0;\n        return a[0];\n    }\n\n    // requires: a.length >= 1\n    // ensures: result == a[0] + 1\n    static int overflow(int[] a) {\n        return a[0] + 1;\n    }\n\n    // ensures: result == a.length\n    static int size(int[] a) {\n        return a.length;\n    }\n}\n'


@unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
class JavaArrays(unittest.TestCase):
    """int[] and long[] parameters, read only: length, indexing with a bounds check, elements
    within their type. The proof says that it assumes the array is not null."""

    def run_all(self, text):
        specs = project.source_specs(text, "java")
        return {n: universal.check(text, "java", n, specs.get(n), 60, 4000) for n in specs}

    def test_a_loop_over_an_array_with_a_quantified_invariant(self):
        got = self.run_all(JAVA_ARRAYS)
        self.assertEqual(got["maxOf"]["status"], "paths_proved", got["maxOf"])
        self.assertIn("provided no array argument is null", got["maxOf"]["reason"])
        self.assertNotIn("null", got["clamp"]["reason"])

    def test_what_is_wrong_is_found_and_what_is_outside_is_refused(self):
        got = self.run_all(JAVA_ARRAYS_NEGATIVE)
        status = {n: r["status"] for n, r in got.items()}
        self.assertEqual(status, {"noLength": "counterexample_confirmed", "wrong": "counterexample_confirmed",
                                  "wide": "paths_proved", "writes": "unsupported",
                                  "overflow": "counterexample_confirmed", "size": "paths_proved"})
        self.assertEqual(got["noLength"]["failures"][0]["inputs"], {"a": [], "n": 1})
        self.assertEqual(got["overflow"]["failures"][0]["inputs"], {"a": [2147483647]})


ORD_IN_CLAUSES = '# requires: 0 <= d and d <= 9\n# ensures: len(result) == 1\n# ensures: ord(result) == 48 + d\ndef digit_char(d: int) -> str:\n    return "0123456789"[d]\n\n\n# requires: len(c) == 1 and "0" <= c and c <= "9"\n# ensures: result == ord(c) - 48\ndef digit(c: str) -> int:\n    return ord(c) - ord("0")\n\n\n# requires: 0 <= v and v <= 99\n# ensures: len(result) == 2\n# ensures: (ord(result[0]) - 48) * 10 + ord(result[1]) - 48 == v\ndef two_chars(v: int) -> str:\n    return digit_char(v // 10) + digit_char(v % 10)\n\n\n# requires: len(s) == 2 and "0" <= s[0] and s[0] <= "9" and "0" <= s[1] and s[1] <= "9"\n# ensures: result == (ord(s[0]) - 48) * 10 + ord(s[1]) - 48\ndef two_digits(s: str) -> int:\n    return digit(s[0]) * 10 + digit(s[1])\n\n\n# requires: 0 <= v and v <= 99\n# ensures: result == v\ndef round_trip(v: int) -> int:\n    return two_digits(two_chars(v))\n\n\n# requires: 0 <= v and v <= 99\n# ensures: (ord(result[0]) - 48) * 10 + ord(result[1]) - 48 == v + 1\ndef two_chars_wrong(v: int) -> str:\n    return digit_char(v // 10) + digit_char(v % 10)\n\n\n# ensures: result == ord(c)\ndef needs_one(c: str) -> int:\n    return len(c)\n'


class OrdInClauses(unittest.TestCase):
    def test_digits_and_their_characters(self):
        specs = project.source_specs(ORD_IN_CLAUSES, "python")
        got = {n: universal.check(ORD_IN_CLAUSES, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        for name in ("digit_char", "digit", "two_chars", "two_digits"):
            self.assertEqual(got[name], "paths_proved", name)
        self.assertEqual(got["two_chars_wrong"], "counterexample_confirmed")
        self.assertNotEqual(got["needs_one"], "paths_proved")
        self.assertNotEqual(got["round_trip"], "counterexample_confirmed")


SUMS = '# ensures: result == sum(xs)\ndef total(xs: list[int]) -> int:\n    t = 0\n    i = 0\n    # invariant: 0 <= i and i <= len(xs)\n    # invariant: t == sum(xs[k] for k in range(i))\n    while i < len(xs):\n        t += xs[i]\n        i += 1\n    return t\n\n\n# ensures: result == sum(xs)\ndef total_wrong(xs: list[int]) -> int:\n    t = 0\n    i = 1\n    # invariant: 1 <= i\n    while i < len(xs):\n        t += xs[i]\n        i += 1\n    return t\n\n\n# requires: all(xs[i] >= 0 for i in range(len(xs)))\n# ensures: result >= 0\n# ensures: result == sum(xs)\ndef total_nonneg(xs: list[int]) -> int:\n    t = 0\n    i = 0\n    # invariant: 0 <= i and i <= len(xs) and t >= 0\n    # invariant: t == sum(xs[k] for k in range(i))\n    while i < len(xs):\n        t += xs[i]\n        i += 1\n    return t\n\n\n# requires: len(xs) == 3\n# ensures: result == sum(xs)\ndef three(xs: list[int]) -> int:\n    return xs[0] + xs[1] + xs[2]\n\n\n# ensures: result == sum(xs) + sum(ys)\ndef both(xs: list[int], ys: list[int]) -> int:\n    return total(xs) + total(ys)\n'


class SumInClauses(unittest.TestCase):
    def test_the_solver_definition_agrees_with_python(self):
        import z3
        xs, n = z3.Array("xs", z3.IntSort(), z3.IntSort()), z3.Int("n")
        for text in ("r == sum(xs)", "r == sum(xs[k] for k in range(n))"):
            for items in ([], [5], [1, -2, 3], [10 ** 20, -7, 0, 4]):
                for k in range(len(items) + 1):
                    arr = z3.K(z3.IntSort(), z3.IntVal(0))
                    for i, x in enumerate(items):
                        arr = z3.Store(arr, i, x)
                    env = {"xs": ("list", arr, z3.IntVal(len(items))), "n": z3.IntVal(k), "r": z3.Int("r")}
                    solver = z3.Solver()
                    solver.add(universal.PyClause(text)(env))
                    self.assertEqual(solver.check(), z3.sat, (text, items, k))
                    want = sum(items) if "range" not in text else sum(items[j] for j in range(k))
                    self.assertEqual(solver.model().eval(env["r"]).as_long(), want, (text, items, k))

    def test_totals(self):
        specs = project.source_specs(SUMS, "python")
        got = {n: universal.check(SUMS, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"total": "paths_proved", "total_wrong": "counterexample_confirmed",
                               "total_nonneg": "paths_proved", "three": "paths_proved", "both": "paths_proved"})


TWO_RAISES = """
# raises ValueError: a < 0
# raises ValueError: b < 0
# ensures: result == a + b
def add(a: int, b: int) -> int:
    if a < 0 or b < 0:
        raise ValueError("negative")
    return a + b


# raises ValueError: a < 0
# raises ValueError: b < 0
# ensures: result == a + b
def add_wrong(a: int, b: int) -> int:
    if a < 0 or b < 0 or a > 100:
        raise ValueError("negative")
    return a + b
"""


class SeveralRaisesLines(unittest.TestCase):
    def test_lines_for_one_exception_type_are_alternatives(self):
        specs = project.source_specs(TWO_RAISES, "python")
        self.assertEqual(specs["add"]["raises"], {"raise:ValueError": "(a < 0) or (b < 0)"})
        got = {n: universal.check(TWO_RAISES, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"add": "paths_proved", "add_wrong": "counterexample_confirmed"})


C_ARRAY_HELPERS = r"""// requires: n >= 1 && len(a) >= n
// ensures: result == a[0]
int first(const int *a, int n) { return a[0]; }

// requires: n >= 1 && len(a) >= n && a[0] < 1000
// ensures: result == a[0] + 1
int usefirst(const int *a, int n) { return first(a, n) + 1; }

// requires: n >= 1 && len(a) >= n && a[0] < 1000
// ensures: result == a[0] + 2
int usefirst_wrong(const int *a, int n) { return first(a, n) + 1; }

// requires: n >= 0 && len(a) >= n
// ensures: result == n
int usefirst_oob(const int *a, int n) { return n == 0 ? first(a, n) * 0 : n; }

// requires: n >= 1 && len(a) >= n
void set0(int *a, int n) { a[0] = 0; }

// requires: n >= 1 && len(a) >= n
// ensures: result == 0
int useset(int *a, int n) { set0(a, n); return a[0]; }
"""


@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class CArrayHelpers(unittest.TestCase):
    def test_a_function_may_hand_its_array_to_another_function_of_the_file(self):
        specs = project.source_specs(C_ARRAY_HELPERS, "c")
        got = {n: universal.check(C_ARRAY_HELPERS, "c", n, specs.get(n), 60, 4000)["status"]
               for n in ("usefirst", "usefirst_wrong", "usefirst_oob", "useset")}
        self.assertEqual(got, {"usefirst": "paths_proved", "usefirst_wrong": "counterexample_confirmed",
                               "usefirst_oob": "counterexample_confirmed", "useset": "paths_proved"})


C_DIVISION = r"""// ensures: result == rem(x, 7)
int r7(int x) { return x % 7; }

// ensures: result == x - 7 * (x // 7)
int r7_floor(int x) { return x % 7; }

// ensures: result == x % 7
int r7_own(int x) { return x % 7; }

// requires: x >= 0 && x < 10000
// ensures: result == rem(x, 10) + rem(tdiv(x, 10), 10)
int two(int x) { return x % 10 + (x / 10) % 10; }

// requires: y != 0 && x > -1000000
// ensures: result == tdiv(x, y)
int dv(int x, int y) { return x / y; }
"""

PY_TDIV = """
# requires: b != 0
# ensures: result == tdiv(a, b)
def toward_zero(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


# requires: b != 0
# ensures: result == tdiv(a, b)
def floor(a: int, b: int) -> int:
    return a // b
"""


class TruncatingDivisionInClauses(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_division_is_stated_with_tdiv_and_rem(self):
        specs = project.source_specs(C_DIVISION, "c")
        got = {n: universal.check(C_DIVISION, "c", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"r7": "paths_proved", "r7_floor": "counterexample_confirmed", "r7_own": "paths_proved",
                               "two": "paths_proved", "dv": "paths_proved"})

    def test_python(self):
        specs = project.source_specs(PY_TDIV, "python")
        got = {n: universal.check(PY_TDIV, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"toward_zero": "paths_proved", "floor": "counterexample_confirmed"})


C_CONSTANTS = r"""#define SP 32
#define NEG -1   /* not found */
#define CH 'a'

// requires: n >= 0 && len(a) >= n
// ensures: result == (n > 0 && a[0] == SP)
int starts_sp(const int *a, int n) { return n > 0 && a[0] == SP; }

// requires: n >= 0 && len(a) >= n
// ensures: result == NEG || (0 <= result && result < n && a[result] == CH)
// ensures: result == NEG ==> forall(k, 0, n, a[k] != CH)
int find_a(const int *a, int n) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, a[k] != CH)
    for (int i = 0; i < n; i++) {
        if (a[i] == CH) return i;
    }
    return 0-NEG-2;
}

// ensures: result == SP + 1
int wrong(void) { return SP; }
"""

FLAGS = """
# ensures: result == (n > 0)
def flag(n: int) -> int:
    return 1 if n > 0 else 0


# ensures: result == (n > 0)
def flag_wrong(n: int) -> int:
    return 1 if n >= 0 else 0
"""


class ConstantsAndFlags(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_constant_macros_in_code_clauses_and_invariants(self):
        specs = project.source_specs(C_CONSTANTS, "c")
        got = {n: universal.check(C_CONSTANTS, "c", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"starts_sp": "paths_proved", "find_a": "paths_proved",
                               "wrong": "counterexample_confirmed"})

    def test_other_macros_are_still_refused(self):
        text = "#define TWICE(x) ((x) + (x))\n// ensures: result == 4\nint f(void) { return TWICE(2); }\n"
        self.assertEqual(universal.check(text, "c", "f", {"ensures": ["result == 4"]}, 60, 4000)["status"],
                         "unsupported")

    def test_a_number_compared_with_a_condition(self):
        specs = project.source_specs(FLAGS, "python")
        got = {n: universal.check(FLAGS, "python", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"flag": "paths_proved", "flag_wrong": "counterexample_confirmed"})


C_WRITERS = r"""// requires: n >= 1 && len(a) >= n
// ensures: a[0] == v
// ensures: forall(k, 1, n, a[k] == old(a[k]))
void set0(int *a, int n, int v) { a[0] = v; }

// requires: n >= 1 && len(a) >= n
// ensures: a[0] == v + 1
void set0_wrong(int *a, int n, int v) { a[0] = v; }

// requires: n >= 2 && len(a) >= n
// ensures: forall(k, 0, n, a[k] == old(a[k]))
void keep_wrong(int *a, int n, int v) { a[1] = v; }

// requires: n >= 0 && len(a) >= n
// ensures: forall(k, 0, n, a[k] == v)
void fill(int *a, int n, int v) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, a[k] == v)
    for (int i = 0; i < n; i++) a[i] = v;
}

// requires: n >= 0 && len(a) >= n
// ensures: forall(k, 0, n, a[k] == v)
void fill_weak(int *a, int n, int v) {
    // invariant: 0 <= i && i <= n
    for (int i = 0; i < n; i++) a[i] = v;
}

// requires: n >= 0 && len(a) >= n
// ensures: forall(k, 0, n, a[k] == v)
void fill_short(int *a, int n, int v) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, a[k] == v)
    for (int i = 0; i + 1 < n; i++) a[i] = v;
}

// requires: n >= 0 && len(a) >= n && forall(k, 0, n, a[k] < 1000 && a[k] > -1000)
// ensures: forall(k, 0, n, a[k] == old(a[k]) + 1)
// ensures: result == n
int bump(int *a, int n) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, a[k] == old(a[k]) + 1) && forall(k, i, n, a[k] == old(a[k]))
    for (int i = 0; i < n; i++) a[i] += 1;
    return n;
}

// requires: n >= 0 && len(a) >= n
// ensures: result == 0
int stale(int *a, int n) {
    int before = n > 0 ? a[0] : 0;
    // invariant: 0 <= i && i <= n
    for (int i = 0; i < n; i++) a[i] = 7;
    return n > 0 ? a[0] - before : 0;
}
"""

C_TWO_ARRAYS = r"""// requires: n >= 0 && len(a) >= n && len(out) >= n
// requires: separate(a, out)
// ensures: forall(k, 0, n, out[k] == a[k])
// ensures: result == n
int copy(const int *a, int n, int *out) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, out[k] == a[k])
    for (int i = 0; i < n; i++) out[i] = a[i];
    return n;
}

// requires: n >= 0 && len(a) >= n && len(out) >= n
// ensures: forall(k, 0, n, out[k] == a[k])
int copy_may_overlap(const int *a, int n, int *out) {
    // invariant: 0 <= i && i <= n && forall(k, 0, i, out[k] == a[k])
    for (int i = 0; i < n; i++) out[i] = a[i];
    return n;
}

// requires: n >= 0 && len(a) >= n && len(out) >= n
// requires: separate(a, out)
// ensures: forall(k, 0, result, out[k] > 0)
// ensures: 0 <= result && result <= n
int positives(const int *a, int n, int *out) {
    int m = 0;
    // invariant: 0 <= i && i <= n && 0 <= m && m <= i && forall(k, 0, m, out[k] > 0)
    for (int i = 0; i < n; i++) {
        if (a[i] > 0) { out[m] = a[i]; m++; }
    }
    return m;
}

// requires: n >= 0 && len(a) >= n
// ensures: forall(k, 0, n, a[k] == old(a[n - 1 - k]))
void reverse(int *a, int n) {
    int i = 0;
    int j = n - 1;
    // invariant: 0 <= i && j == n - 1 - i && i <= j + 1
    // invariant: forall(k, 0, i, a[k] == old(a[n - 1 - k]))
    // invariant: forall(k, j + 1, n, a[k] == old(a[n - 1 - k]))
    // invariant: forall(k, i, j + 1, a[k] == old(a[k]))
    while (i < j) {
        int t = a[i];
        a[i] = a[j];
        a[j] = t;
        i++;
        j--;
    }
}

// requires: separate(a, n)
int bad_clause(int *a, int n) { return n; }
"""


@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class ChangedArrays(unittest.TestCase):
    """What a C function leaves in an array it writes: in ensures the array's name means its
    final contents and old(...) its contents on entry; at a loop head a written array is any
    array the invariant allows."""

    def run_all(self, text):
        specs = project.source_specs(text, "c")
        return {n: universal.check(text, "c", n, specs.get(n), 60, 4000)["status"] for n in specs}

    def test_final_contents(self):
        self.assertEqual(self.run_all(C_WRITERS), {
            "set0": "paths_proved", "set0_wrong": "counterexample_confirmed",
            "keep_wrong": "counterexample_confirmed",       # another element was changed
            "fill": "paths_proved",
            "fill_weak": "inconclusive",                    # the invariant says nothing of the array
            "fill_short": "counterexample_confirmed",       # the loop stops one early
            "bump": "paths_proved",
            "stale": "counterexample_confirmed"})           # a value read before the loop is not the one after

    def test_two_arrays(self):
        self.assertEqual(self.run_all(C_TWO_ARRAYS), {
            "copy": "paths_proved",
            "copy_may_overlap": "inconclusive",             # nothing says the arrays are different
            "positives": "paths_proved", "reverse": "paths_proved",
            "bad_clause": "invalid_specification"})


CPP_FILE = r"""
#include <vector>

// requires: lo <= hi
// ensures: result >= lo && result <= hi
int clamp(int x, int lo, int hi) { return x < lo ? lo : (x > hi ? hi : x); }

// requires: lo <= hi
// ensures: result > lo
int clamp_wrong(int x, int lo, int hi) { return x < lo ? lo : (x > hi ? hi : x); }

// ensures: result >= 0
int total(const std::vector<int> &xs) { int t = 0; for (int x : xs) if (x > 0 && t < 1000) t += x % 10; return t; }

// ensures: result >= 0
int uses_total(int x) { std::vector<int> v; v.push_back(x); return total(v); }
"""


@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class CppFiles(unittest.TestCase):
    def test_the_c_part_of_a_cpp_file_is_checked_and_the_rest_is_refused(self):
        specs = project.source_specs(CPP_FILE, "cpp")
        got = {n: universal.check(CPP_FILE, "cpp", n, specs.get(n), 60, 4000)["status"] for n in specs}
        self.assertEqual(got, {"clamp": "paths_proved", "clamp_wrong": "counterexample_confirmed",
                               "total": "unsupported", "uses_total": "unsupported"})


if __name__ == "__main__":
    unittest.main()
