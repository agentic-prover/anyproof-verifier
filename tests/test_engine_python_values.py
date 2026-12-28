"""Python strings, tuples and dictionaries.

Three independent checks. The reference semantics is compared with CPython on
random programs and inputs. The solver's encoding is compared with the
reference semantics: with the inputs pinned by a precondition, the true result
must never be refuted and a false one must never be proved. Named cases cover
the failures the model exists to find, and heap reads that must keep the value
they had when they were evaluated.
"""
import random
import shutil
import sys
import unittest
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import api, ir
from ap.engine.vc import decode, sval

PROVED = ("model_proved",)
STRS = ["s", "t", "u", "v", '"a"', '"ab"', '""', '"b\u00e9"']


def gen(rng, with_param_dict):
    S = lambda: rng.choice(STRS)
    I = lambda: rng.choice(["n", "k", "m", str(rng.randint(-3, 3)), "len(%s)" % S()])
    lines = []

    def one(pad):
        r = rng.randrange(30)
        if r == 0:
            return "%su = %s + %s" % (pad, S(), S())
        if r == 1:
            return "%su = %s[%s]" % (pad, S(), I())
        if r == 2:
            return "%sv = %s[%s:%s]" % (pad, S(), rng.choice(["", I()]), rng.choice(["", I()]))
        if r == 3:
            return "%sk = len(%s) + k" % (pad, S())
        if r == 4:
            return "%sb = %s %s %s" % (pad, S(), rng.choice(["in", "not in", "==", "!=", "<", "<=", ">", ">="]), S())
        if r == 5:
            return "%sb = %s.%s(%s)" % (pad, S(), rng.choice(["startswith", "endswith"]), S())
        if r == 6:
            return "%sm = %s.find(%s)" % (pad, S(), S())
        if r == 7:
            return "%sk = d[%s]" % (pad, S())
        if r == 8:
            return "%sd[%s] = %s" % (pad, S(), I())
        if r == 9:
            return "%sm = d.get(%s, %s)" % (pad, S(), I())
        if r == 10:
            return "%sb = %s %s d" % (pad, S(), rng.choice(["in", "not in"]))
        if r == 11:
            return "%sk = k + len(d)" % pad
        if r == 12:
            return "%sk = k + (1 if b else 0)" % pad
        if r == 13:
            return "%sif b:\n%s" % (pad, one(pad + "    "))
        if r == 14:
            return "%sfor ch in %s:\n%s    if ch in %s:\n%s        k = k + 1\n%s    else:\n%s        m = m + len(ch)" % (
                pad, S(), pad, S(), pad, pad, pad)
        if r == 15:
            return "%sb = %s in (%s, %s, 3)" % (pad, I(), I(), I())
        if r == 16:
            return "%sk, m = m, k + 1" % pad
        if r == 17:
            return "%sw = (%s, %s)\n%sk = k + w[1] + len(w[0]) + len(w)" % (pad, S(), I(), pad)
        if r == 18:
            return "%sb = %s in (%s, \"a\", %s)" % (pad, S(), S(), S())
        if r == 19:
            return "%sm = k // %s" % (pad, I())
        if r == 20:
            return "%sfor x in (%s, %s, k):\n%s    m = m + x\n%s    if x > 2:\n%s        %s" % (
                pad, I(), I(), pad, pad, pad, rng.choice(["break", "continue", "k = k - 1"]))
        if r == 21:
            return "%stry:\n%s\n%sexcept %s:\n%s    k = k - 5" % (
                pad, one(pad + "    "), pad, rng.choice(["KeyError", "IndexError", "(KeyError, IndexError)", "LookupError"]), pad)
        if r == 22:
            return "%sif %s:\n%s    k = k + 2" % (pad, rng.choice([S(), "d", "not " + S(), "(1, 2)", "()"]), pad)
        if r == 23:
            return "%sw2 = (%s, %s)\n%sm = w2[%s]" % (pad, I(), I(), pad, I())
        if r == 24:
            return "%sb = (%s, %s) == (%s, %s)" % (pad, S(), I(), S(), I())
        if r == 25:
            return "%su = %s[%s] + %s[-1]" % (pad, S(), I(), S())
        if r == 26:
            return "%sb = %s == %s" % (pad, rng.choice([S(), I(), "b"]), rng.choice([S(), I(), "b"]))
        if r == 27:
            return "%se = {\"a\": %s, %s: %s}\n%sk = k + len(e) + e[\"a\"]" % (pad, I(), S(), I(), pad)
        if r == 28:
            return "%sd[%s] = d.get(%s, 0) + 1" % (pad, S(), S())
        return "%sm = m + (%s) %% 7" % (pad, I())

    for _ in range(rng.randint(2, 7)):
        lines.append(one("    "))
    head = "def f(s: str, t: str, n: int, d: dict[str, int]) -> int:\n" if with_param_dict else (
        "def f(s: str, t: str, n: int) -> int:\n    d = {\"a\": n, \"ab\": 2}\n")
    return (head + "    u = s\n    v = t\n    k = 0\n    m = 1\n    b = False\n" + "\n".join(lines) +
            "\n    return k * 31 + m * 7 + len(u) * 3 + len(v) + (1 if b else 0) + len(d)\n")


def rand_str(rng):
    return "".join(rng.choice(["a", "b", "a", "b", "\u00e9", "\U00012345"]) for _ in range(rng.randint(0, 4)))


def cpython(text, args):
    env = {}
    exec(text, env)
    try:
        return ("ret", env["f"](*args))
    except Exception as e:
        return ("exc", type(e).__name__)


def model(module, args, dicts):
    heap = ir.new_heap()
    margs = []
    for a in args:
        if isinstance(a, dict):
            r = heap["next"]
            heap["next"] += 1
            heap["el"][r], heap["len"][r] = dict(a), len(a)
            dicts.append(heap["el"][r])
            margs.append(r)
        else:
            margs.append(a)
    try:
        return ("ret", ir.run(module, "f", margs, heap))
    except ir.Trap as t:
        return ("exc", t.kind.split(":", 1)[1])


class Differential(unittest.TestCase):
    def test_reference_semantics_matches_cpython(self):
        rng = random.Random(20261226)
        runs = raised = 0
        for _ in range(400):
            text = gen(rng, True)
            module, unsupported, _ = api.lower_module(text, "python")
            self.assertEqual(unsupported, {}, text)
            for _ in range(12):
                d = {rand_str(rng): rng.randint(-3, 3) for _ in range(rng.randint(0, 3))}
                args = [rand_str(rng), rand_str(rng), rng.randint(-4, 5)]
                real_d, dicts = dict(d), []
                real = cpython(text, args + [real_d])
                got = model(module, args + [dict(d)], dicts)
                self.assertEqual(got, real, "%s\nargs=%r d=%r" % (text, args, d))
                if real[0] == "ret":
                    self.assertEqual(dicts[0], real_d, text)
                else:
                    raised += 1
                runs += 1
        self.assertGreater(raised, runs // 20)
        self.assertGreater(runs - raised, runs // 5)


class SolverAgreement(unittest.TestCase):
    def test_true_results_are_not_refuted_and_false_ones_never_proved(self):
        rng = random.Random(77)
        proved = refuted = checked = 0
        for _ in range(70):
            text = gen(rng, False)
            args = [rng.choice(["", "a", "ab", "ba", "b\u00e9"]), rng.choice(["", "a", "b", "ab"]), rng.randint(-2, 3)]
            real = cpython(text, args)
            pin = "s == %r and t == %r and n == %d" % tuple(args)
            if real[0] == "exc":
                rep = api.verify_source(text, "python", {"f": {"requires": [pin]}}, timeout_ms=3000)
                status = rep["functions"][0]["status"]
                self.assertNotIn(status, PROVED + ("conditional",), "%s\n%r raises %s" % (text, args, real[1]))
                continue
            for claim, true in (("result == %d" % real[1], True), ("result == %d" % (real[1] + 1), False),
                                ("result != %d" % real[1], False)):
                rep = api.verify_source(text, "python", {"f": {"requires": [pin], "ensures": [claim]}}, timeout_ms=3000)
                fn = rep["functions"][0]
                ens = [p for p in fn["properties"] if p["kind"] == "ensures"][0]["status"]
                checked += 1
                if true:
                    self.assertNotIn(ens, ("counterexample_confirmed",), "%s\n%r -> %r" % (text, args, real))
                    proved += ens in PROVED
                else:
                    self.assertNotIn(ens, PROVED + ("conditional",), "%s\n%r -> %r but proved %s" % (text, args, real, claim))
                    refuted += ens == "counterexample_confirmed"
        self.assertGreater(proved, 15)
        self.assertGreater(refuted, 30)


CASES = '''
def first(s: str) -> str:
    return s[0]

# requires: len(s) > 0
# ensures: result == s[0]
def first_ok(s: str) -> str:
    return s[0]

# ensures: len(result) == len(name) + 7
def greet(name: str) -> str:
    return "hello, " + name

# ensures: result >= 0
def kind(op: str) -> int:
    if op in ("add", "sub"):
        return 1
    if op == "mul":
        return 2
    return 0

def lookup(d: dict[str, int], k: str) -> int:
    return d[k]

def lookup_ok(d: dict[str, int], k: str) -> int:
    if k in d:
        return d[k]
    return 0

# ensures: k in d
# ensures: d[k] >= 1
def count(d: dict[str, int], k: str) -> int:
    d[k] = d.get(k, 0) + 1
    return d[k]

# requires: k not in d
# ensures: d[k] == 1 and len(d) == old(len(d)) + 1
def count_new(d: dict[str, int], k: str) -> int:
    d[k] = d.get(k, 0) + 1
    return d[k]

def avg(d: dict[str, int], k: str) -> int:
    if k in d:
        return d[k] // len(d)
    return 0

# ensures: result == b - a
def swap(a: int, b: int) -> int:
    t = (a, b)
    x, y = t
    x, y = y, x
    return x - y

# ensures: result == a + b + c
def total(a: int, b: int, c: int) -> int:
    s = 0
    for v in (a, b, c):
        s += v
    return s

# ensures: len(result) <= len(s)
def tail(s: str) -> str:
    return s[1:]

# ensures: result ==> len(s) >= 2
def pre(s: str) -> bool:
    return s.startswith("ab")

# ensures: 0 <= result <= len(s)
def vowels(s: str) -> int:
    n = 0
    for ch in s:
        if ch in "aeiou":
            n += 1
    return n

def table(k: str) -> int:
    t = {"a": 1, "b": 2}
    return t[k]

def bad_add(n: int) -> str:
    return "n=" + n

def third(a: int, b: int) -> int:
    t = (a, b)
    return t[2]

def unpack3(a: int, b: int) -> int:
    x, y, z = (a, b)
    return x

# ensures: result == (x == 3 or x == 5)
def member(x: int) -> bool:
    return x in (3, 5)

# requires: len(xs) > 0
# ensures: result == (exists(i, 0, len(xs), xs[i] == x))
def has(xs: list[int], x: int) -> bool:
    return x in xs

# ensures: result >= 0
def evens(n: int) -> int:
    out = []
    for i in range(n):
        if i % 2 == 0:
            out.append(i)
    return len(out)

def first_even(n: int):
    out = []
    for i in range(n):
        if i % 2 == 0:
            out.append(i)
    return out[0]

def first_even_ok(n: int):
    out = []
    for i in range(n):
        if i % 2 == 0:
            out.append(i)
    if not out:
        return None
    return out[0]

def mean(n: int) -> int:
    xs = []
    for i in range(n):
        xs.append(i)
    return n // len(xs)

# ensures: len(result) > 0
def name_or(name: str) -> str:
    return name or "anonymous"

# ensures: result == (a if a != 0 else b)
def pick(a: int, b: int) -> int:
    return a or b

# ensures: result == (b if a != 0 else a)
def both(a: int, b: int) -> int:
    return a and b

def label(kind: str, ok: bool) -> str:
    d = {"kind": kind, "ok": ok}
    return f"{kind}:{ok}"

def counters(n: int) -> int:
    stats = {"seen": 0, "kept": 0}
    for i in range(n):
        stats["seen"] += 1
        print(i)
        if i > 3:
            stats["kept"] += 1
    return stats["kept"]

def leak_list(xs):
    out = []
    xs.append(out)
    helper(xs)
    return out[0]

def leak_dict(xs):
    d = {"a": 1}
    helper(d)
    return d["a"]

def alias_dict(n: int) -> int:
    d = {"a": 1}
    e = d
    e["b"] = n
    return d["b"]
'''
EXPECT = {"first": "counterexample_confirmed", "first_ok": "model_proved", "greet": "model_proved",
          "kind": "model_proved", "lookup": "counterexample_confirmed", "lookup_ok": "model_proved",
          "count": "counterexample_confirmed", "count_new": "model_proved", "avg": "model_proved",
          "swap": "model_proved", "total": "model_proved", "tail": "model_proved", "pre": "model_proved",
          "vowels": "model_proved", "table": "counterexample_confirmed", "bad_add": "counterexample_confirmed",
          "third": "counterexample_confirmed", "unpack3": "counterexample_confirmed", "member": "model_proved",
          "has": "model_proved", "evens": "model_proved", "first_even": "counterexample_confirmed",
          "first_even_ok": "model_proved", "mean": "counterexample_confirmed", "name_or": "model_proved",
          "pick": "model_proved", "both": "model_proved", "label": "model_proved", "counters": "conditional",
          "leak_list": "conditional", "leak_dict": "potential_counterexample", "alias_dict": "model_proved"}


class Cases(unittest.TestCase):
    def test_expected_verdicts(self):
        from ap.engine.project import source_specs
        rep = api.verify_source(CASES, "python", source_specs(CASES, "python"))
        got = {f["name"]: f["status"] for f in rep["functions"]}
        self.assertEqual(got, EXPECT)
        for f in rep["functions"]:
            if f["status"] == "counterexample_confirmed":
                items = [i for p in f["properties"] for i in [p] + p.get("failures", []) if "evidence" in i]
                self.assertTrue(items and all("CPython" in i["evidence"] for i in items), f["name"])

    def test_string_literals_are_exact(self):
        rng = random.Random(5)
        texts = ["a\\b", "\\u{41}", "\\\\u{41}", "{}%", "", "\x00\x7f"] + [
            "".join(chr(rng.choice([92, 117, 123, 125, 52, 49, 10, 0x2FFFF, 0xD800, 233, 34]))
                    for _ in range(rng.randint(0, 7))) for _ in range(200)]
        for text in texts:
            s, x = z3.Solver(), z3.String("x")
            s.add(x == sval(text), z3.Length(x) == len(text))
            self.assertEqual(s.check(), z3.sat, repr(text))
            self.assertEqual(decode(s.model()[x].as_string()), text)


STALE = {
    "python": ('''
# requires: len(xs) > 0
# ensures: result == 1
def side(xs: list[int]) -> int:
    xs[0] = 5
    return 1

# requires: len(xs) > 0
# ensures: result == xs[0] + 1
def stale(xs: list[int]) -> int:
    return xs[0] + side(xs)

# requires: len(xs) > 0
# ensures: result == old(xs[0]) + 1
def fresh(xs: list[int]) -> int:
    return xs[0] + side(xs)

# requires: len(xs) > 0
# ensures: result == 6
def arg(xs: list[int]) -> int:
    return add(xs[0], side(xs))

# ensures: result == a + b
def add(a: int, b: int) -> int:
    return a + b

# requires: len(xs) > 0
# ensures: result == (5 < 6)
def cmp(xs: list[int]) -> bool:
    return xs[0] < side(xs) + 5
''', {"stale": False, "fresh": True, "arg": False, "cmp": False}),
    "java": ('''
class T {
    // requires: nonnull(xs) and len(xs) > 0
    // ensures: result == 1
    static int side(int[] xs) { xs[0] = 5; return 1; }

    // requires: nonnull(xs) and len(xs) > 0 and xs[0] == 0
    // ensures: result == xs[0] + 1
    static int stale(int[] xs) { return xs[0] + side(xs); }

    // requires: nonnull(xs) and len(xs) > 0 and xs[0] == 0
    // ensures: result == old(xs[0]) + 1
    static int fresh(int[] xs) { return xs[0] + side(xs); }
}
''', {"stale": False, "fresh": True}),
    "rust": ('''
// requires: len(xs) > 0
// ensures: result == 1
fn side(xs: &mut [i32]) -> i32 { xs[0] = 5; 1 }

// requires: len(xs) > 0 and xs[0] == 0
// ensures: result == xs[0] + 1
fn stale(xs: &mut [i32]) -> i32 { let a = xs[0] + side(xs); a }

// requires: len(xs) > 0 and xs[0] == 0
// ensures: result == old(xs[0]) + 1
fn fresh(xs: &mut [i32]) -> i32 { let a = xs[0] + side(xs); a }
''', {"stale": False, "fresh": True}),
}


class EvaluationOrder(unittest.TestCase):
    """A heap read keeps the value it had when it was evaluated, even when a
    later operand of the same expression changes the object."""

    def test_reads_before_a_modifying_call(self):
        from ap.engine.project import source_specs
        for lang, (text, expect) in STALE.items():
            rep = api.verify_source(text, lang, source_specs(text, lang))
            got = {f["name"]: f for f in rep["functions"]}
            for name, holds in expect.items():
                f = got[name]
                ens = [p["status"] for p in f.get("properties", []) if p["kind"] == "ensures"]
                self.assertTrue(ens, "%s %s: %s" % (lang, name, f.get("reason")))
                if holds:
                    self.assertEqual(ens, ["model_proved"], (lang, name))
                else:
                    self.assertNotIn(ens[0], ("model_proved", "conditional"), (lang, name))


if __name__ == "__main__":
    unittest.main()
