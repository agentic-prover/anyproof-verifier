"""Python beyond typed integers: exception handling and unmodelled values.

Exception handling is checked against CPython on random programs. Unmodelled
operations are checked for the one property that matters: they never turn into
a proof, only into a stated assumption or a potential failure.
"""
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import api, ir
from ap.engine.lower import catches

EXC = ["ZeroDivisionError", "IndexError", "ValueError", "KeyError", "AssertionError"]
HANDLERS = EXC + ["ArithmeticError", "LookupError", "Exception", "(ValueError, IndexError)", "(KeyError, ArithmeticError)", ""]


def gen_block(rng, depth, ind, in_loop):
    pad = "    " * ind
    lines = []
    for _ in range(rng.randint(1, 3)):
        k = rng.random()
        v = rng.choice("abc")
        if k < 0.22:
            lines.append("%s%s = %s // %s" % (pad, v, rng.choice("abc"), rng.choice(["a", "b", "c", "2"])))
        elif k < 0.36:
            lines.append("%s%s = xs[%s]" % (pad, v, rng.choice(["a", "b", "c", "0", "-1"])))
        elif k < 0.46:
            lines.append("%sif %s > %d:\n%s    raise %s()" % (pad, v, rng.randint(-2, 3), pad, rng.choice(EXC[:4])))
        elif k < 0.52:
            lines.append("%sassert %s != %d" % (pad, v, rng.randint(-1, 2)))
        elif k < 0.60:
            lines.append("%s%s = %s + %d" % (pad, v, rng.choice("abc"), rng.randint(-3, 3)))
        elif k < 0.66:
            lines.append("%sreturn %s" % (pad, v))
        elif k < 0.72 and in_loop:
            lines.append("%sif %s < %d:\n%s    %s" % (pad, v, rng.randint(-2, 2), pad, rng.choice(["break", "continue"])))
        elif k < 0.80 and depth > 0 and not in_loop:
            lines.append("%sfor i in range(%d):\n%s" % (pad, rng.randint(0, 3), gen_block(rng, depth - 1, ind + 1, True)))
            lines.append("%s%s = %s + i if %s > -100 else 0" % (pad, v, v, v) if False else "%s%s = %s + 1" % (pad, v, v))
        elif depth > 0:
            parts = ["%stry:\n%s" % (pad, gen_block(rng, depth - 1, ind + 1, in_loop))]
            hs = rng.sample(HANDLERS, rng.randint(0, 2))
            if "" in hs:
                hs = [h for h in hs if h] + [""]
            final = rng.random() < 0.45 or not hs
            for h in hs:
                body = gen_block(rng, depth - 1, ind + 1, in_loop) if rng.random() < 0.7 else "%s    raise" % pad
                parts.append("%sexcept%s:\n%s" % (pad, " " + h if h else "", body))
            if hs and rng.random() < 0.25:
                parts.append("%selse:\n%s    %s = %s - 7" % (pad, pad, v, v))
            if final:
                parts.append("%sfinally:\n%s    c = c * 2 + 1\n%s    %s = %s - 1" % (pad, pad, pad, v, v))
            lines.append("\n".join(parts))
        else:
            lines.append("%s%s = %s - %s" % (pad, v, rng.choice("abc"), rng.choice("abc")))
    return "\n".join(lines)


class TryAgainstCPython(unittest.TestCase):
    def test_random_programs(self):
        rng = random.Random(2612)
        funcs = ["def f%d(xs: list[int], a: int, b: int, c: int) -> int:\n%s\n    return a * 100 + b * 10 + c\n"
                 % (k, gen_block(rng, 3, 1, False)) for k in range(160)]
        text = "\n".join(funcs)
        module, unsupported, _ = api.lower_module(text, "python")
        self.assertEqual(unsupported, {})
        ns = {}
        exec(text, ns)
        runs = caught = 0
        for k in range(160):
            name = "f%d" % k
            if any(s[0] == "havoc" for stmts, _ in module[name].blocks.values() for s in stmts):
                self.fail("%s needed an unmodelled operation" % name)
            for _ in range(40):
                xs = [rng.randint(-3, 3) for _ in range(rng.randint(0, 3))]
                args = [rng.randint(-3, 3) for _ in range(3)]
                try:
                    real = ("ok", ns[name](list(xs), *args))
                except Exception as e:
                    real = ("trap", "raise:" + type(e).__name__)
                heap = ir.new_heap()
                heap["len"][1], heap["el"][1], heap["next"] = len(xs), list(xs), 2
                try:
                    got = ("ok", ir.run(module, name, [1] + args, heap))
                except ir.Trap as t:
                    got = ("trap", t.kind)
                self.assertEqual(got, real, "%s xs=%s args=%s\n%s" % (name, xs, args, funcs[k]))
                runs += 1
                caught += "except" in funcs[k]
        print("\ntry/except differential: %d runs, %d through functions with handlers" % (runs, caught))

    def test_handler_matching(self):
        self.assertIs(catches(["ArithmeticError"], "ZeroDivisionError"), True)
        self.assertIs(catches(["LookupError"], "ZeroDivisionError"), False)
        self.assertIs(catches(None, "Anything"), True)
        self.assertIs(catches(["Exception"], "MyError"), None)      # MyError may derive from BaseException
        self.assertIs(catches(["MyError"], "MyError"), True)
        self.assertIs(catches(["ERRORS"], "ValueError"), None)      # a name bound to a tuple of classes
        self.assertIs(catches(["?json.JSONDecodeError"], "ValueError"), None)
        self.assertIs(catches(["Exception"], "KeyboardInterrupt"), False)
        self.assertIs(catches(["BaseException"], "KeyboardInterrupt"), True)


def verdicts(text, specs=None):
    r = api.verify_source(text, "python", specs or {}, None, 4000)
    return {f["name"]: f for f in r["functions"]}


class Unmodelled(unittest.TestCase):
    def test_an_assumption_never_yields_a_proof(self):
        text = '''
def a(items):
    return len(items)

def b(x: int, log) -> int:
    log.info("x")
    return x + 1

def c(cfg, key):
    return cfg[key]

def d(n: int, f) -> int:
    return f(n)

def e(obj):
    for item in obj:
        item.run()
    return 0

def g(text, sep):
    return text.split(sep)[0] + f"{sep}"

def h(n: int) -> int:
    return helper(n) + 1

def helper(n: int) -> int:
    return n
'''
        got = verdicts(text)
        for name in "abcdegh":
            self.assertEqual(got[name]["status"], "conditional", name)
            self.assertGreaterEqual(got[name]["assumed_count"], 1, name)
            for p in got[name]["properties"]:
                self.assertNotEqual(p["status"], "model_proved", (name, p["id"]))
        self.assertEqual(got["helper"]["status"], "model_proved")

    def test_definite_failures_survive_unknown_context(self):
        text = '''
def first(xs: list[int], log) -> int:
    return xs[0]

def after(xs: list[int], sink) -> int:
    if len(xs) == 0:
        return 0
    sink.write(xs)
    return xs[0]

def mean(items):
    total = 0
    for x in items:
        total += x
    return total / len(items)

def guarded(items):
    if len(items) == 0:
        return 0
    return 100 // len(items)

def half(n: int, cb):
    cb()
    return 10 // n
'''
        got = verdicts(text)
        self.assertEqual(got["first"]["status"], "counterexample_confirmed")
        # the unknown call may have emptied the list: a potential failure, never a confirmed one
        self.assertEqual(got["after"]["status"], "potential_counterexample")
        self.assertEqual(got["mean"]["status"], "potential_counterexample")
        self.assertEqual(got["guarded"]["status"], "conditional")
        self.assertEqual(got["half"]["status"], "potential_counterexample")

    def test_unknown_calls_forget_list_contents(self):
        text = '''
def keep(xs: list[int]) -> int:
    xs[0] = 5
    return xs[0]

def lose(xs: list[int], sink) -> int:
    xs[0] = 5
    sink.push(xs)
    return xs[0]

def pure(xs: list[int]) -> int:
    xs[0] = 5
    print(xs)
    return xs[0]
'''
        spec = {"requires": ["len(xs) > 0"], "ensures": ["result == 5"]}
        got = verdicts(text, {"keep": spec, "lose": spec, "pure": spec})
        self.assertEqual(got["keep"]["status"], "model_proved")
        self.assertNotIn(got["lose"]["status"], ("model_proved", "conditional"))
        self.assertEqual(got["pure"]["status"], "conditional")

    def test_explicit_raises_are_listed_not_failed(self):
        text = '''
def check(n: int) -> int:
    if n < 0:
        raise ValueError("negative")
    return n

def strict(n: int) -> int:
    if n < 0:
        raise ValueError("negative")
    return 10 // n
'''
        got = verdicts(text)
        self.assertEqual(got["check"]["status"], "model_proved")
        self.assertEqual(got["check"]["raises_explicitly"], ["ValueError"])
        self.assertIn("ValueError", got["check"]["properties"][0]["claim"])
        self.assertEqual(got["strict"]["status"], "counterexample_confirmed")
        declared = verdicts(text, {"check": {"raises": {"raise:ValueError": "n < 0"}}})
        self.assertEqual(declared["check"]["status"], "model_proved")
        wrong = verdicts(text, {"check": {"raises": {"raise:ValueError": "n < -5"}}})
        self.assertEqual(wrong["check"]["status"], "counterexample_confirmed")

    def test_mixed_type_locals_and_methods(self):
        text = '''
class Box:
    def size(self, xs: list[int]) -> int:
        return len(xs)

    def ratio(self, n: int) -> int:
        return 100 // n

def pick(flag: bool):
    x = 0
    if flag:
        x = "zero"
    return x
'''
        got = verdicts(text)
        self.assertEqual(got["Box.size"]["status"], "model_proved")
        self.assertEqual(got["Box.ratio"]["status"], "counterexample_confirmed")
        self.assertIn(got["pick"]["status"], ("model_proved", "conditional"))

    def test_still_refused(self):
        text = '''
def gen(n: int):
    yield n

def walrus(n: int) -> int:
    if (m := n + 1) > 0:
        return m
    return 0
'''
        got = verdicts(text)
        self.assertEqual(got["gen"]["status"], "unsupported")
        self.assertEqual(got["walrus"]["status"], "unsupported")


class TestedParameters(unittest.TestCase):
    SRC = open("/dev/null").read() + """
def flag(items, reverse=False):
    if reverse:
        backwards = prepare(items)
    work(items)
    if reverse:
        return backwards
    return 0

def passed_on(items, reverse):
    if reverse:
        backwards = prepare(items)
    work(reverse)
    if reverse:
        return backwards
    return 0

def rebound(items, reverse):
    if reverse:
        backwards = prepare(items)
    reverse = work(items)
    if reverse:
        return backwards
    return 0
"""

    def test_only_a_parameter_that_is_merely_tested_is_assumed_stable(self):
        from ap.engine.api import verify_source
        got = {f["name"]: f for f in verify_source(self.SRC, "python")["functions"]}
        self.assertEqual(got["flag"]["status"], "conditional")
        self.assertTrue(any("parameter reverse keeps its truth value" in str(a) for a in got["flag"]["assumed"]))
        # handed to other code, or rebound: nothing is assumed and the possible failure stays
        self.assertEqual(got["passed_on"]["status"], "potential_counterexample")
        self.assertEqual(got["rebound"]["status"], "potential_counterexample")
        for f in got.values():
            self.assertNotEqual(f["status"], "model_proved")


class Floats(unittest.TestCase):
    SRC = """
import math

def wilson(successes: float, total: float, z: float = 1.96):
    if total <= 0:
        return (0.0, 0.0)
    p = successes / total
    denom = 1 + z * z / total
    center = (p + z * z / (2 * total)) / denom
    return center

def mean(total: float, n: int):
    return total / n

def share(part, whole):
    return 100 * part // whole
"""

    def test_a_possible_float_is_never_assumed_to_be_an_int(self):
        from ap.engine.api import verify_source
        got = {f["name"]: f for f in verify_source(self.SRC, "python")["functions"]}
        self.assertEqual(got["wilson"]["status"], "conditional")      # 1 + z*z/total is not an arbitrary int
        self.assertFalse(any("is an int" in str(a) for a in got["wilson"]["assumed"]))
        self.assertEqual(got["mean"]["status"], "counterexample_confirmed")     # an int divisor of zero still fails
        self.assertEqual(got["share"]["status"], "potential_counterexample")


class Replay(unittest.TestCase):
    def test_source_with_percent_and_braces_is_replayed(self):
        from ap.engine.api import verify_source
        text = ('def note(n: int) -> int:\n    s = "%d items {x}" % n\n    return n\n\n'
                'def rem(a: int, b: int) -> int:\n    return a % b\n')
        got = {f["name"]: f["status"] for f in verify_source(text, "python")["functions"]}
        self.assertEqual(got["rem"], "counterexample_confirmed")



class EverydayForms(unittest.TestCase):
    """Names of types under any alias, records, and AttributeError handlers: run on generated inputs, never proved by this."""
    HEAD = ("import typing as t\nimport collections.abc as cabc\nfrom typing import NamedTuple, TypedDict\n\n"
            "class Box:\n    kind: t.ClassVar[str] = 'box'\n    def __init__(self, w: int, h: int) -> None:\n        self.w = w\n        self.h = h\n"
            "    def ratio(self) -> float:\n        return self.w / self.h\n\n"
            "class P(NamedTuple):\n    x: int\n    y: int = 0\n    def part(self) -> float:\n        return self.x / self.y\n\n"
            "class Row(TypedDict, total=False):\n    n: int\n\n"
            "class Bad(NamedTuple):\n    x: int = open('f')\n\n")

    def ask(self, name, body="", spec=None):
        from ap.engine import testing
        return testing.python(self.HEAD + body, name, spec)

    def test_a_failing_object_is_shown_by_its_state(self):
        self.assertRegex(self.ask("Box.ratio")["failure"]["inputs"]["self"], r"^<Box: w=-?\d+, h=0>$")
        self.assertRegex(self.ask("P.part")["failure"]["inputs"]["self"], r"^P\(x=-?\d+, y=0\)$")

    def test_records_and_aliases(self):
        self.assertIn("KeyError", self.ask("f", "def f(r: Row) -> int:\n    return r['n']\n")["failure"]["outcome"])
        self.assertIn("IndexError", self.ask("f", "def f(xs: t.Sequence[int]) -> int:\n    return xs[0]\n")["failure"]["outcome"])
        got = self.ask("f", "def f(xs: cabc.Iterable[int], p: t.Optional[P]) -> int:\n    try:\n        return p.x\n    except AttributeError:\n        return 7\n", {"ensures": ["p is None or result == p.x"]})
        self.assertEqual((got["ran"] >= 200, got["failure"]), (True, None), got)

    def test_a_record_that_does_more_is_not_run(self):
        self.assertIn("not run on generated inputs", self.ask("f", "def f(b: Bad) -> int:\n    return b.x\n").get("skipped") or "")
        self.assertTrue(self.ask("f", "import os\ndef f(n: int) -> int:\n    return os.getpid()\n").get("skipped"))


if __name__ == "__main__":
    unittest.main()
