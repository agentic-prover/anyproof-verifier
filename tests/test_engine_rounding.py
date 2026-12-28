"""Floats seen as real numbers with a rounding error (ap/engine/rounding.py).

The weaker view may only ever say that something is impossible. So: a formula that is true of some floats must stay
satisfiable; contracts that fail only through rounding must never be proved; and what is proved is run on many inputs."""
import math
import random
import unittest

import z3

from ap.engine import rounding, universal

F = z3.Float64()
O = universal.OPS if hasattr(universal, "OPS") else next(
    v for v in vars(universal).values() if isinstance(v, dict) and "f2i_rtz" in v)
SPECIAL = [0.0, -0.0, 1.0, -1.0, 0.1, 0.3, 3.3, 1e16, 5e-324, -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308,
           -1.7976931348623157e308, 1e200, 1e-200, math.inf, -math.inf, math.nan, 2.0 ** 53, 0.5, 1.5, 2.5]
WHOLE = [0, 1, -1, 2, 3, 768, 2 ** 53, 2 ** 53 + 1, 2 ** 53 + 3, 2 ** 62, 2 ** 63 - 1, -2 ** 63]

RESIZE = '''from typing import Final

SHORT: Final = 768
LONG: Final = 2000


# requires: 1 <= width <= 100000 and 1 <= height <= 100000
# ensures: result[0] <= width and result[1] <= height
def resize(width: int, height: int) -> tuple[int, int]:
    longer_side: Final = max(width, height)
    shorter_side: Final = min(width, height)
    if %s:
        return width, height
    aspect_ratio: Final = longer_side / shorter_side
    if width <= height:
        resized_width = SHORT
        resized_height = int(resized_width * aspect_ratio)
        if resized_height > LONG:
            resized_height = LONG
            resized_width = int(resized_height / aspect_ratio)
    else:
        resized_height = SHORT
        resized_width = int(resized_height * aspect_ratio)
        if resized_width > LONG:
            resized_width = LONG
            resized_height = int(resized_width / aspect_ratio)
    return resized_width, resized_height
'''

# (parameters, requires, ensures, result): each looks right and is false, for some input that brute force finds
FALSE = [
    ("n: int", "0 <= n <= 1000", "result == 29 * n", "int(n * 0.29 * 100)"),
    ("n: int", "0 <= n <= 1000", "result * 100 == n * 110", "int(n * 1.1)"),
    ("a: int, b: int", "1 <= a <= 200 and 1 <= b <= 200", "result == a", "int(a / b * b)"),
    ("a: int, b: int", "1 <= a <= 300 and 1 <= b <= 300", "result == a // b", "int(a * (1 / b))"),
    ("n: int", "1 <= n <= 500", "result == n", "int(100 * (n / 100))"),
    ("a: int, b: int", "1 <= a <= 100 and 1 <= b <= 100", "result == 1.0", "a / b * (b / a)"),
    ("n: int", "1 <= n <= 1000", "result < n", "int(n * 0.9999999999999999999)"),
    ("a: int, b: int", "0 <= a <= 100 and 1 <= b <= 100", "result == 0.0", "a / b - a * (1 / b)"),
    ("n: int", "0 <= n <= 2000", "result * 2 == n", "round(n / 2)"),
    ("a: int, b: int", "2 ** 52 <= a <= 2 ** 53 and 1 <= b <= 3", "result == a", "int(a / b * b)"),
]
TRUE = [
    ("n: int, p: int", "0 <= n <= 1000000 and 0 <= p <= 100", "0 <= result and result <= n", "int(n * (p / 100))"),
    ("a: int, b: int", "0 <= a <= b and 1 <= b <= 100000", "0 <= result and result <= 1", "a / b"),
    ("a: int, b: int", "1 <= a <= 100000 and 1 <= b <= 100000", "abs(result - a) <= 1", "int(a / b * b)"),
]


def source(params, requires, ensures, result):
    kind = "float" if ensures in ("result == 1.0", "result == 0.0", "0 <= result and result <= 1") else "int"
    return "# requires: %s\n# ensures: %s\ndef f(%s) -> %s:\n    return %s\n" % (requires, ensures, params, kind, result)


def check(text, name="f"):
    lines = [x[2:].split(": ", 1) for x in text.splitlines() if x.startswith("# ")]
    spec = {k: [v for w, v in lines if w == k] for k in ("requires", "ensures")}
    return universal.check(text, "python", name, spec, 200, 2000)["status"]


class Formulas(unittest.TestCase):
    """Random formulas that are true of the floats they were made from, as Python computes them."""

    def setUp(self):
        self.rng = random.Random(20261228)

    def number(self):
        r = self.rng
        return r.choice(SPECIAL) if r.random() < .5 else r.uniform(-1e4, 1e4) if r.random() < .7 else r.random() * 10.0 ** r.randint(-300, 300)

    def term(self, depth, xs, ns):
        r = self.rng
        pick = r.random()
        if depth == 0 or pick < .15:
            if r.random() < .5:
                return r.choice(xs)
            if r.random() < .4:
                v = self.number()
                return z3.FPVal(v, F), v
            n, v = r.choice(ns)
            return O["i2f"](n), float(v)
        a, v = self.term(depth - 1, xs, ns)
        if pick < .25:
            return O["f_neg"](a), -v
        if pick < .35:
            return O["f_abs"](a), abs(v)
        if pick < .5 and v == v and abs(v) < 2.0 ** 62:
            how = r.choice(["rtz", "rne"])
            return O["i2f"](O["f2i_" + how](a)), float((int if how == "rtz" else round)(v))
        b, w = self.term(depth - 1, xs, ns)
        what = r.choice(["add", "sub", "mul", "div"])
        if what == "div":
            got = (v / w if w else math.nan if v == 0 or v != v else math.copysign(math.inf, v) * math.copysign(1, w))
        else:
            got = v + w if what == "add" else v - w if what == "sub" else v * w
        return O["f_" + what](a, b), got

    def test_what_is_true_of_some_floats_is_never_called_impossible(self):
        r, asked = self.rng, 0
        for _ in range(400):
            xs = [(z3.FP("x%d" % i, F), self.number()) for i in range(2)]
            ns = [(z3.Int("n%d" % i), r.choice(WHOLE) if r.random() < .5 else r.randint(-10 ** 5, 10 ** 5)) for i in range(2)]
            (a, v), (b, w) = self.term(3, xs, ns), self.term(2, xs, ns)
            facts = {"f_eq": v == w, "f_lt": v < w, "f_le": v <= w, "f_gt": v > w, "f_ge": v >= w}
            formulas = [O[k](a, b) if truth else z3.Not(O[k](a, b)) for k, truth in facts.items()]
            formulas += [O["f_nan"](a) == (v != v), O["f_inf"](a) == math.isinf(v)]
            formulas += [n == x for n, x in ns] + [x == z3.FPVal(y, F) for x, y in xs]
            weak = rounding.weaker(formulas)
            s = z3.Solver()
            s.set("timeout", 1000)
            s.add(*weak[0])
            answer = s.check()
            asked += answer == z3.sat
            self.assertNotEqual(answer, z3.unsat, (formulas, xs, ns))
        self.assertGreater(asked, 350)

    def test_nothing_is_assumed_of_a_float_under_a_quantifier(self):
        i = z3.Int("i")
        table = z3.Array("t", z3.IntSort(), F)
        every = z3.ForAll([i], z3.fpGEQ(z3.Select(table, i), z3.FPVal(0.0, F)))
        s = z3.Solver()
        s.add(*rounding.weaker([every, z3.fpLT(z3.Select(table, z3.IntVal(3)), z3.FPVal(0.0, F))])[0])
        self.assertEqual(s.check(), z3.sat)

    def test_a_formula_without_floats_is_left_alone(self):
        self.assertIsNone(rounding.weaker([z3.Int("a") > 0]))


class Contracts(unittest.TestCase):
    def test_contracts_that_fail_only_through_rounding_are_not_proved(self):
        for case in FALSE:
            with self.subTest(case[3]):
                self.assertNotEqual(check(source(*case)), "paths_proved")

    def test_percentages_and_ratios_are_proved(self):
        for case in TRUE:
            with self.subTest(case[3]):
                self.assertEqual(check(source(*case)), "paths_proved")

    def test_an_image_is_never_enlarged(self):
        """LiteLLM pull request 59724: the size of an image for the count of its tokens."""
        old = RESIZE % "width <= SHORT and height <= SHORT"
        new = RESIZE % "longer_side <= SHORT or (shorter_side <= SHORT and longer_side <= LONG)"
        self.assertEqual(check(old, "resize"), "counterexample_confirmed")
        self.assertEqual(check(new, "resize"), "paths_proved")
        space = {}
        exec(new, space)
        r = random.Random(1)
        for _ in range(100000):
            top = r.choice([900, 2100, 100000])
            w, h = r.randint(1, top), r.randint(1, top)
            a, b = space["resize"](w, h)
            self.assertTrue(a <= w and b <= h, (w, h))
        tight = new.replace("result[0] <= width and", "result[0] * 2 <= width * 2 - 1 and")
        self.assertNotEqual(check(tight, "resize"), "paths_proved")


if __name__ == "__main__":
    unittest.main()
