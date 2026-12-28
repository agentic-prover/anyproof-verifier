"""Universal mode on Python floats, None and optional values.

A float is an IEEE double and a clause over floats is evaluated as Python
evaluates it, so every proof here can be attacked by running the real function
on the awkward doubles: NaN, the infinities, signed zeros, the extremes.
"""
import os
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project, universal, testing

CASES = '''
from typing import Optional, List, Dict

# ensures: result >= 0.0
def fabs(x: float) -> float:
    return x if x >= 0 else -x

# requires: x == x
# ensures: result >= 0.0
def fabs_ok(x: float) -> float:
    return x if x >= 0 else -x

def ratio(a: int, b: int) -> float:
    return a / b

# requires: 0.0 <= p and p <= 1.0
# ensures: 0.0 <= result and result <= 1.0
def complement(p: float) -> float:
    return 1.0 - p

# ensures: result >= 0
def size(x: Optional[str]) -> int:
    if x is None:
        return 0
    return len(x)

def size_bug(x: Optional[str]) -> int:
    return len(x)

# ensures: result >= 0
def find_bug(xs: List[int], v: int) -> Optional[int]:
    for i in range(len(xs)):
        if xs[i] == v:
            return i
    return None

# ensures: result is None or result >= 0
def half(n: Optional[int]) -> Optional[int]:
    if n is None or n < 0:
        return None
    return n // 2

# ensures: result >= 0.0
def price(table: Dict[str, float], name: str) -> float:
    if name in table:
        p = table[name]
        return p if p > 0 else 0.0
    return 0.0

def cents(x: float) -> int:
    return round(x * 100)

# requires: x == x and -1000.0 <= x and x <= 1000.0
# ensures: -100000 <= result and result <= 100000
def cents_ok(x: float) -> int:
    return round(x * 100)

def pair(a: int, b: int) -> tuple:
    return (a + b, a - b)

# requires: 0 <= a and a <= 1000 and 1 <= b and b <= 1000
# ensures: result >= 0.0
def share(a: int, b: int) -> float:
    return a / b

def same(a: int, b: int) -> bool:
    return a is b
'''
WANT = {"fabs": "counterexample_confirmed", "fabs_ok": "paths_proved", "ratio": "counterexample_confirmed",
        "complement": "paths_proved", "size": "paths_proved", "size_bug": "counterexample_confirmed",
        "find_bug": "counterexample_confirmed", "half": "paths_proved", "price": "paths_proved",
        "cents": "counterexample_confirmed", "cents_ok": "paths_proved", "pair": "paths_proved",
        "same": "unsupported"}

OBJECTS = '''
from dataclasses import dataclass
from typing import Optional, List


@dataclass
class Account:
    balance: int
    limit: int
    owner: str = ""

    # requires: self.balance >= 0 and amount >= 0
    # ensures: result >= 0
    def after_deposit(self, amount: int) -> int:
        return self.balance + amount

    # ensures: result >= 0
    def after_withdraw(self, amount: int) -> int:
        return self.balance - amount

    def can_pay(self, amount: int) -> bool:
        return self.available() >= amount

    def available(self) -> int:
        return self.balance + self.limit

    def per_owner_char(self) -> int:
        return self.balance // len(self.owner)

    def withdraw(self, amount: int) -> None:
        if amount > self.balance:
            raise ValueError("insufficient")
        self.balance -= amount


@dataclass
class Order:
    account: Account
    qty: int
    price: float

    # requires: 0 <= self.qty and self.qty <= 1000000 and 0.0 <= self.price and self.price <= 1000000.0
    # ensures: result >= 0.0
    def total(self) -> float:
        return self.qty * self.price

    # requires: self.price >= 0.0
    # ensures: result >= 0.0
    def unit(self) -> float:
        return self.price if self.qty > 0 else 0.0


class Clock:
    def __init__(self, budget: int):
        self.budget = budget
        self.used = 0

    def remaining(self) -> int:
        return self.budget - self.used

    def expired(self) -> bool:
        return self.remaining() <= 0

    def share(self) -> int:
        return self.used // self.budget


# requires: a.balance >= 0
# ensures: result >= 0
def richer(a: Account, b: Account) -> int:
    return a.balance if a.balance >= b.balance else b.balance


@dataclass
class Bag:
    items: List[int]
    cap: int

    # requires: self.cap >= 0
    # ensures: result <= self.cap
    def room(self) -> int:
        n = len(self.items)
        return self.cap - n if n <= self.cap else 0

    def add(self, x: int) -> int:
        self.items.append(x)
        return len(self.items)


def merge(a: Bag, b: Bag) -> int:
    a.items.append(1)
    return len(b.items)


class Outside:
    def __init__(self, path: str):
        self.handle = open(path)

    def size(self) -> int:
        return 0


@dataclass
class Strict:
    n: int

    def __post_init__(self):
        if self.n < 0:
            raise ValueError("negative")

    def root_ok(self) -> int:
        return 10 // (self.n + 1)
'''
OBJECTS_WANT = {
    "Account.after_deposit": "paths_proved", "Account.after_withdraw": "counterexample_confirmed",
    "Account.can_pay": "paths_proved", "Account.available": "paths_proved",
    "Account.per_owner_char": "counterexample_confirmed",
    "Order.unit": "paths_proved",
    # A hand-written constructor: only the states it produces were considered, so never a proof.
    "Clock.remaining": "inconclusive", "Clock.share": "counterexample_confirmed", "richer": "paths_proved",
    "Bag.room": "paths_proved", "Bag.add": "paths_proved",
    # Two mutable arguments and a write: the call merge(x, x) was not explored.
    "merge": "inconclusive",
    "Outside.size": "unsupported",
    # The constructor rejects n < 0, so no failure exists; but it is hand-checked state: not a proof.
    "Strict.root_ok": "inconclusive",
}

COMPOSITE = '''
from dataclasses import dataclass
from datetime import date, timedelta
from pathlib import Path
from typing import List, Tuple, Set, Dict


@dataclass
class Item:
    name: str
    price: int


# ensures: result >= 0
def span(pair: Tuple[int, int]) -> int:
    lo, hi = pair
    return hi - lo if hi >= lo else lo - hi

def cheapest(items: List[Item]) -> int:
    best = items[0].price
    for it in items:
        if it.price < best:
            best = it.price
    return best

# requires: len(items) > 0
def cheapest_ok(items: List[Item]) -> int:
    best = items[0].price
    for it in items:
        if it.price < best:
            best = it.price
    return best

def has_tag(tags: Set[str], t: str) -> bool:
    return t in tags

def first_byte(data: bytes) -> int:
    return data[0]

def days_between(a: date, b: date) -> int:
    return (b - a).days

def weeks(a: date, b: date) -> int:
    return 7 // (b - a).days

def ext(p: Path) -> str:
    return p.suffix

def size(p: Path) -> int:
    return p.stat().st_size

def widths(rows: List[List[int]]) -> int:
    return len(rows[0])

def names(rows: List[Tuple[str, int]]) -> str:
    out = ""
    for n, k in rows:
        out = out + n
    return out


import datetime as dt

def later(d: dt.date) -> int:
    return d.year
'''
COMPOSITE_WANT = {
    "span": "paths_proved", "cheapest": "counterexample_confirmed", "first_byte": "counterexample_confirmed",
    "widths": "counterexample_confirmed",
    # Sequences of composite values are tried up to a fixed length, and dates, sets and paths are
    # computed on concrete values: failures are real, but there is never a proof.
    "cheapest_ok": "bounded_no_violation", "has_tag": "bounded_no_violation", "names": "bounded_no_violation",
    "days_between": "bounded_no_violation", "ext": "bounded_no_violation",
    "size": "unsupported",          # would touch the file system
    "later": "unsupported",         # the date type is reached through a module name the tracer does not supply
}

RAISES = '''
def withdraw(balance: int, amount: int) -> int:
    if amount > balance:
        raise ValueError("insufficient")
    return balance - amount

# raises ValueError: amount > balance
# ensures: result >= 0
def withdraw_declared(balance: int, amount: int) -> int:
    if amount > balance:
        raise ValueError("insufficient")
    return balance - amount

# raises ValueError: amount > balance
def withdraw_too_eager(balance: int, amount: int) -> int:
    if amount >= balance:
        raise ValueError("insufficient")
    return balance - amount

# raises ValueError: n < 0
def ratio(n: int, d: int) -> int:
    if n < 0:
        raise ValueError("negative")
    return n // d

# raises ZeroDivisionError: d == 0
def div(n: int, d: int) -> int:
    return n // d

def hidden(xs: list[int]) -> int:
    if len(xs) > 3:
        raise ValueError("too long")
    return xs[0]
'''
RAISES_WANT = {
    "withdraw": "paths_proved",                 # the raise is the function's stated behaviour
    "withdraw_declared": "paths_proved",
    "withdraw_too_eager": "counterexample_confirmed",   # raises when amount == balance
    "ratio": "counterexample_confirmed",        # ZeroDivisionError is not declared
    "div": "paths_proved",
    "hidden": "counterexample_confirmed",       # the IndexError is not raised on purpose
}

FLOATS = [float("nan"), float("inf"), float("-inf"), 0.0, -0.0, 1.0, -1.0, 0.5, 0.1, 0.3, 3.3, -2.5, 1e16, -1e16,
          1.7976931348623157e308, -1.7976931348623157e308, 5e-324, 2.0 ** 53, 0.9999999999999999, 1e-9]
PRE = ["", "a == a and b == b", "0.0 <= a and a <= 1.0 and 0.0 <= b and b <= 1.0", "a == a and b == b and b > 0.5"]
POST = ["result == result", "result >= a", "result >= 0.0", "result <= 2.0", "result != b"]


def float_function(rng):
    def term(d):
        if d == 0 or rng.random() < 0.3:
            return rng.choice(["a", "b", "1.0", "0.5", "2.0", "a", "b"])
        return "(%s %s %s)" % (term(d - 1), rng.choice(["+", "-", "*", "/", "+", "-"]), term(d - 1))
    body = "    r = %s\n" % term(2)
    for _ in range(rng.randint(0, 2)):
        body += "    if %s %s %s:\n        r = %s\n" % (term(1), rng.choice(["<", "<=", ">", "==", "!="]), term(1), term(1))
    if rng.random() < 0.5:
        body += "    if n is None:\n        return %s\n    if n > 2:\n        r = r + n\n" % term(0)
    pre, post = rng.choice(PRE), rng.choice(POST)
    head = ("# requires: %s\n" % pre if pre else "") + "# ensures: %s\n" % post
    return "from typing import Optional\n%sdef f(a: float, b: float, n: Optional[int]) -> float:\n%s    return r\n" % (
        head, body), pre, post


def real(v):
    return float(v) if isinstance(v, str) else v


class Values(unittest.TestCase):
    def test_named_cases(self):
        specs = project.source_specs(CASES, "python")
        for name, want in WANT.items():
            got = universal.check(CASES, "python", name, specs.get(name), max_paths=40)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        # Division of converted integers is hard for the solver: undecided is acceptable, a wrong answer is not.
        got = universal.check(CASES, "python", "share", specs["share"], max_paths=40)
        self.assertIn(got["status"], ("paths_proved", "inconclusive"), got)

    def test_objects_and_methods(self):
        specs = project.source_specs(OBJECTS, "python")
        for name, want in OBJECTS_WANT.items():
            got = universal.check(OBJECTS, "python", name, specs.get(name), max_paths=40)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        # A product of floats is beyond the solver in the time allowed: undecided, never wrongly proved.
        total = universal.check(OBJECTS, "python", "Order.total", specs["Order.total"], max_paths=40)
        self.assertIn(total["status"], ("paths_proved", "inconclusive"), total)
        bad = universal.check(OBJECTS, "python", "Account.after_withdraw", specs["Account.after_withdraw"])
        self.assertIn("balance", bad["failures"][0]["inputs"]["self"])      # shown as the object, not as flat inputs

    def test_tuples_sequences_dates_and_paths(self):
        specs = project.source_specs(COMPOSITE, "python")
        for name, want in COMPOSITE_WANT.items():
            got = universal.check(COMPOSITE, "python", name, specs.get(name), max_paths=30)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        # A name the tracer supplies must be imported as that name: here Path is something else.
        other = "from mylib import Path\ndef f(p: Path) -> int:\n    return 1\n"
        self.assertEqual(universal.check(other, "python", "f")["status"], "unsupported")

    def test_raises_clauses_and_deliberate_raises(self):
        specs = project.source_specs(RAISES, "python")
        for name, want in RAISES_WANT.items():
            got = universal.check(RAISES, "python", name, specs.get(name), max_paths=30)
            self.assertEqual(got["status"], want, "%s: %s" % (name, got))
        self.assertEqual(universal.check(RAISES, "python", "withdraw")["raises_explicitly"], ["ValueError"])
        eager = universal.check(RAISES, "python", "withdraw_too_eager", specs["withdraw_too_eager"])
        bad = eager["failures"][0]["inputs"]
        self.assertEqual(bad["amount"], bad["balance"])

    def test_a_type_taken_from_a_default_is_said(self):
        text = ("def scale(x: int, factor=2):\n    return x * factor\n\n"
                "def cut(x: int, by=0):\n    return x // by\n\n"
                "def other(x: int, opts=None):\n    return x\n")
        got = universal.check(text, "python", "scale")
        self.assertEqual(got["status"], "paths_proved")
        self.assertEqual(got["assumed_types"], [["factor", "int"]])
        self.assertIn("taken from defaults", got["reason"])
        self.assertEqual(universal.check(text, "python", "cut")["status"], "counterexample_confirmed")
        self.assertEqual(universal.check(text, "python", "other")["status"], "unsupported")

    def test_calls_into_pure_standard_modules_run_for_real_and_never_prove(self):
        import os
        with open(os.path.join(os.path.dirname(__file__), "data_library_calls.py")) as fh:
            text = fh.read()
        specs = project.source_specs(text, "python")
        want = {"hyp": "bounded_no_violation", "root": "counterexample_confirmed", "root_ok": "bounded_no_violation",
                "is_id": "bounded_no_violation", "first_digit": "counterexample_confirmed",
                "load_count": "counterexample_confirmed", "cents": "bounded_no_violation",
                "most": "counterexample_confirmed", "area": "bounded_no_violation",
                "cwd": "unsupported"}          # os is not a module that only computes
        for name, status in want.items():
            got = universal.check(text, "python", name, specs.get(name), max_paths=25)
            self.assertEqual(got["status"], status, "%s: %s" % (name, got))
        # A wrong postcondition over a library result is refuted by a real run, not accepted.
        wrong = "import math\n# ensures: result >= 1.0\ndef f(x: int) -> float:\n    return math.sqrt(x * x)\n"
        # Only x = 0 breaks it, and no branch leads there: the path search may miss it, the tests that follow do not.
        got = universal.check(wrong, "python", "f", project.source_specs(wrong, "python")["f"], max_paths=2)
        self.assertIn(got["status"], ("counterexample_confirmed", "bounded_no_violation"))
        got = testing.add(got, wrong, "python", "f", project.source_specs(wrong, "python")["f"])
        self.assertEqual(got["status"], "counterexample_confirmed")
        # A module of the same name defined by the project is not the standard one.
        mixed = "import math, os\ndef f(x: int) -> float:\n    return math.sqrt(x)\n"
        self.assertEqual(universal.check(mixed, "python", "f")["status"], "unsupported")

    def test_module_state_is_never_proved_over(self):
        """A function that reads or changes a module-level value the file changes gives results that
        depend on earlier calls. Found on 27 December 2026: such a function used to be proved."""
        import os
        here = os.path.dirname(__file__)
        with open(os.path.join(here, "data_module_state.py")) as fh:
            text = fh.read()
        for name in ("remember", "cached", "sneaky"):      # sneaky changes the list through another name
            got = universal.check(text, "python", name, max_paths=20)
            self.assertEqual(got["status"], "unsupported", "%s: %s" % (name, got))
        self.assertIn("earlier calls", universal.check(text, "python", "sneaky")["reason"])
        lying = ("SEEN = []\n# ensures: result == 1\ndef f(x: int) -> int:\n    SEEN.append(x)\n"
                 "    return len(SEEN)\n")
        got = universal.check(lying, "python", "f", project.source_specs(lying, "python")["f"])
        self.assertNotEqual(got["status"], "paths_proved")      # the second call returns 2
        with open(os.path.join(here, "data_module_values.py")) as fh:
            text = fh.read()
        specs = project.source_specs(text, "python")
        want = {"cap": "paths_proved", "is_id": "bounded_no_violation", "hits": "counterexample_confirmed",
                "keep": "bounded_no_violation", "turn": "bounded_no_violation",
                "bump": "unsupported"}          # assigned twice: not a constant
        for name, status in want.items():
            got = universal.check(text, "python", name, specs.get(name), max_paths=20)
            self.assertEqual(got["status"], status, "%s: %s" % (name, got))

    def test_contracts_about_a_returned_tuple_or_list(self):
        def run(text, name="f"):
            return universal.check(text, "python", name, project.source_specs(text, "python")[name], max_paths=40)
        pair = ("# requires: lo <= hi\n# ensures: result[0] <= result[1]\n# ensures: len(result) == 2\n"
                "def f(lo: int, hi: int, x: int) -> tuple[int, int]:\n"
                "    if x < lo:\n        return (lo, lo)\n    if x > hi:\n        return (hi, hi)\n"
                "    return (lo, x)\n")
        self.assertEqual(run(pair)["status"], "paths_proved")
        wrong = run(pair.replace("return (lo, x)", "return (x, lo)"))
        self.assertEqual(wrong["status"], "counterexample_confirmed", wrong)
        bad = wrong["failures"][0]["inputs"]
        self.assertTrue(bad["lo"] <= bad["x"] <= bad["hi"] and bad["x"] > bad["lo"], bad)
        # an index outside the result is a broken contract, never a proof
        outside = run(pair.replace("result[0] <= result[1]", "result[2] >= lo"))
        self.assertNotEqual(outside["status"], "paths_proved", outside)
        guarded = run(pair.replace("result[0] <= result[1]", "implies(len(result) > 2, result[2] >= lo)"))
        self.assertEqual(guarded["status"], "paths_proved", guarded)
        mixed = ("# ensures: result[1] == len(result[0])\ndef f(s: str) -> tuple[str, int]:\n"
                 "    return (s, len(s))\n")
        self.assertEqual(run(mixed)["status"], "paths_proved")
        lst = ("# ensures: len(result) == 2\n# ensures: forall(i, 0, len(result), result[i] >= a)\n"
               "def f(a: int, b: int) -> list[int]:\n    return [a, a + abs(b)]\n")
        self.assertEqual(run(lst)["status"], "paths_proved")
        self.assertEqual(run(lst.replace("a + abs(b)", "a + b"))["status"], "counterexample_confirmed")

    def test_values_of_undeclared_type_are_tried_and_never_proved(self):
        import os
        with open(os.path.join(os.path.dirname(__file__), "data_any_values.py")) as fh:
            text = fh.read()
        want = {"title": "counterexample_confirmed", "title_ok": "bounded_no_violation",
                "count": "bounded_no_violation", "size": "counterexample_confirmed",
                "describe": "bounded_no_violation", "total": "counterexample_confirmed",
                "first": "bounded_no_violation"}
        got = {n: universal.check(text, "python", n, max_paths=25) for n in want}
        for name, status in want.items():
            self.assertEqual(got[name]["status"], status, "%s: %s" % (name, got[name]))
        self.assertEqual(got["title"]["failures"][0]["inputs"], {"rec": {}})       # readable, and a real run
        self.assertEqual(got["size"]["failures"][0]["inputs"], {"x": None})
        # Even with every path explored there is no proof over a value of undeclared type.
        const = "from typing import Any\ndef one(x: Any) -> int:\n    return 1\n"
        self.assertEqual(universal.check(const, "python", "one")["status"], "bounded_no_violation")

    def test_a_float_proof_survives_the_awkward_doubles(self):
        # two minutes a function: what is not decided by then stays undecided, which this test allows
        before = os.environ.get("ANYPROOF_FUNCTION_SECONDS")
        os.environ["ANYPROOF_FUNCTION_SECONDS"] = "120"
        self.addCleanup(lambda: os.environ.update(ANYPROOF_FUNCTION_SECONDS=before) if before is not None
                        else os.environ.pop("ANYPROOF_FUNCTION_SECONDS", None))
        rng, tally = random.Random(31), {}
        for _ in range(60):
            text, pre, post = float_function(rng)
            got = universal.check(text, "python", "f", project.source_specs(text, "python")["f"], max_paths=30,
                                  timeout_ms=2000)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            space = {}
            exec(text, space)
            if got["status"] == "counterexample_confirmed":
                bad = {k: real(v) for k, v in got["failures"][0]["inputs"].items()}
                try:
                    self.assertFalse(eval(post, dict(bad, result=space["f"](**bad))), "%s\n%s" % (text, bad))
                except ZeroDivisionError:
                    pass
            if got["status"] != "paths_proved":
                continue
            for a in FLOATS:
                for b in FLOATS:
                    for n in (None, 0, 3, -2):
                        if pre and not eval(pre, {"a": a, "b": b, "n": n}):
                            continue
                        result = space["f"](a, b, n)       # a proof also means: no exception
                        self.assertTrue(eval(post, {"a": a, "b": b, "n": n, "result": result}),
                                        "%s\nwith a=%r b=%r n=%r returns %r" % (text, a, b, n, result))
        print("\nfloat functions: %s" % sorted(tally.items()))
        self.assertGreater(tally.get("paths_proved", 0), 3)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 10)


if __name__ == "__main__":
    unittest.main()
