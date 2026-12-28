"""Atheris as an AnyProof method: Python functions fuzzed against their written contract."""
import os
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import atheris

SOURCE = '''from typing import Optional


# ensures: result != 7
def magic(a: int, b: int) -> int:
    if a == 123456789:
        if b == a * 2 + 1:
            return 7
    return 0


# ensures: result == False
def word(s: str) -> bool:
    if len(s) > 2 and s[0] == "f":
        if s[1] == "u":
            return s[2] == "z"
    return False


# ensures: result == x
def rounded(x: int) -> int:
    return int(float(x))


# ensures: all(result[i] <= result[i + 1] for i in range(len(result) - 1))
def one_pass(xs: list[int]) -> list[int]:
    ys = list(xs)
    for i in range(len(ys) - 1):
        if ys[i] > ys[i + 1]:
            ys[i], ys[i + 1] = ys[i + 1], ys[i]
    return ys


# raises ValueError: x < 0
# ensures: result == x
def declared(x: int) -> int:
    if x < 0:
        raise ValueError("negative")
    return x


# raises ValueError: x < 0
def too_eager(x: int) -> int:
    if x < 10:
        raise ValueError("small")
    return x


# ensures: result >= 0
def size(d: dict[str, int], t: tuple[int, bool], o: Optional[int]) -> int:
    return len(d) + len(t) + (0 if o is None else 1)


# requires: n >= 0
# ensures: result == n * (n - 1) // 2
def triangle(n: int) -> int:
    s = 0
    for i in range(n):
        s += i
    return s


# ensures: result == 1 // x
def without_value(x: int) -> int:
    return 0 if x == 0 else 1 // x


# requires: x > 5 and x < 5
# ensures: result == x
def never(x: int) -> int:
    return x


# ensures: result == x
def odd_type(x: complex) -> complex:
    return x


# ensures: result == cube(x)
def unknown(x: int) -> int:
    return x ** 3


# ensures: result == x
def outside(x: int) -> int:
    open("x", "w").write("y")
    return x
'''

RETYPED = '''int = float


# ensures: result == x
def f(x: int) -> int:
    return x
'''


def direct(name, text=SOURCE, options=None):
    return atheris.BACKEND.check(text, "python", name, project.source_specs(text, "python")[name], options or {"seconds": 5})


@unittest.skipUnless(atheris.BACKEND.detect(), "Atheris is not installed")
class AtherisTest(unittest.TestCase):
    def failing(self, name):
        got = direct(name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        return got["failures"][0]["inputs"]

    def test_comparisons_guide_it_to_rare_inputs(self):
        self.assertEqual(self.failing("magic"), {"a": 123456789, "b": 246913579})
        self.assertTrue(self.failing("word")["s"].startswith("fuz"))

    def test_large_integers_and_lists(self):
        x = self.failing("rounded")["x"]
        self.assertNotEqual(int(float(x)), x)
        xs = self.failing("one_pass")["xs"]
        once = list(xs)
        for i in range(len(once) - 1):
            if once[i] > once[i + 1]:
                once[i], once[i + 1] = once[i + 1], once[i]
        self.assertNotEqual(once, sorted(xs))

    def test_exceptions_are_judged_by_the_raises_clauses(self):
        self.assertEqual(direct("declared")["status"], "tested_no_violation")
        self.assertIn(self.failing("too_eager")["x"], range(0, 10))

    def test_a_pass_is_a_test(self):
        for name in ("size", "triangle"):
            got = direct(name)
            self.assertEqual(got["status"], "tested_no_violation", got)
            self.assertIn("Not a proof", got["reason"])
            self.assertGreater(got["examples"], 5)

    def test_what_cannot_be_stated_or_judged_is_not_a_pass(self):
        for name in ("odd_type", "unknown", "outside"):
            self.assertIsNone(direct(name), name)
        for name in ("without_value", "never"):
            self.assertEqual(direct(name, options={"seconds": 2})["status"], "inconclusive", name)
        self.assertIsNone(direct("f", RETYPED))

    def test_through_the_project(self):
        text = SOURCE[SOURCE.index("# ensures: result == False"):SOURCE.index("# ensures: result == x\ndef rounded")]
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.py"), "w", encoding="utf-8") as fh:
                fh.write("# ensures: result == s + s\ndef twice(s: str) -> str:\n    return ''.join([s, s])\n\n\n" + text)
            got = {f["name"]: f for f in project.check_file(d, "unit.py", fresh=True, backend="atheris")["functions"]}
        self.assertEqual(got["word"]["status"], "counterexample_confirmed", got["word"])
        f = got["twice"]
        if f.get("backend"):            # the tracer may decide it first
            self.assertEqual((f["backend"]["tool"], f["status"]), ("atheris", "tested_no_violation"), f)


if __name__ == "__main__":
    unittest.main()
