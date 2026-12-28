"""hypothesis-crosshair as an AnyProof method: a source of inputs for Python functions, tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import project, testing
from ap.engine.toolplugins import hypothesis_crosshair as plug

SOURCE = '''
# ensures: result == n
def magic(n: int) -> int:
    if n * 3 == 3703703703:
        return 0
    return n

# ensures: result == s
def word(s: str) -> str:
    if len(s) == 4 and s[0] == "q" and s[1:3] == "Z7":
        return ""
    return s

# requires: len(xs) > 0
# ensures: all(x <= result for x in xs)
def biggest(xs: list[int]) -> int:
    m = 0
    for x in xs:
        if x > m:
            m = x
    return m

# requires: lo <= hi
# ensures: lo <= result and result <= hi
def clamp(x: int, lo: int, hi: int) -> int:
    return max(lo, min(x, hi))

# ensures: result == x
def half(x: float) -> float:
    return x / 2 * 2

# ensures: result == len(d)
def size(d: dict[str, int]) -> int:
    n = 0
    for k in d:
        n += 1
    return n

# requires: n > 5 and n < 5
# ensures: result == n
def nobody(n: int) -> int:
    return n

# ensures: result >= 0
def first(xs: list[int]) -> int:
    return xs[0] * xs[0]

# ensures: result == len(s)
def tags(s: set[int]) -> int:
    return len(s)

# requires: n >= 0
# ensures: result == n
def spin(n: int) -> int:
    k = 0
    while k < n:
        k += 1
    return k

# ensures: result == cube(n)
def unknown(n: int) -> int:
    return n

# ensures: result >= 0
def outside(path: str) -> int:
    with open(path) as fh:
        return len(fh.read())
'''
SPECS = project.source_specs(SOURCE, "python")


def ask(name, **options):
    return plug.BACKEND.check(SOURCE, "python", name, SPECS[name], options)


@unittest.skipUnless(plug.BACKEND.detect(), "hypothesis-crosshair is not installed")
class HypothesisCrosshairTest(unittest.TestCase):
    def failing(self, name):
        """The input the tool gives, confirmed on the real function by AnyProof's own replay."""
        got = ask(name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertIsNotNone(testing.confirm(SOURCE, "python", name, SPECS[name], inputs), got)
        return inputs

    def test_through_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.py"), "w", encoding="utf-8") as fh:
                fh.write(SOURCE)
            got = {f["name"]: f for f in project.check_file(d, "unit.py", fresh=True, backend="hypothesis-crosshair")["functions"]}
        f = got["size"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual((f["backend"]["tool"], f["backend"]["method"]), ("hypothesis-crosshair", "testing"))
        self.assertIn("not a proof", f["reason"].lower())
        self.assertEqual(got["half"]["status"], "counterexample_confirmed", got["half"])

    def test_what_says_nothing_is_not_a_pass(self):
        self.assertEqual(ask("nobody")["status"], "inconclusive")
        for name in ("unknown", "outside"):
            self.assertIsNone(ask(name))
        self.assertIsNone(plug.BACKEND.check(SOURCE, "python", "size", {"ensures": ["result >= 0"], "raises": {"ValueError": "len(d) > 3"}}, {}))

    def test_long_calls_are_abandoned_and_not_counted(self):
        got = ask("spin", seconds=6)
        self.assertIn(got["status"], ("tested_no_violation", "inconclusive"), got)

    def test_a_program_that_breaks_is_not_a_pass(self):
        old = plug.BACKEND.explore
        try:
            for change in (("note, ", "import os; os._exit(0); note, "), ("finish({\"inputs\": inputs", "finish({\"inputs\": [], \"x\": inputs"), ("inputs = []", "does not parse")):
                changed = old.replace(*change) if change[0] in old else "import os; os._exit(0)\n" + old
                self.assertNotEqual(old, changed)
                plug.BACKEND.explore = changed
                self.assertEqual(ask("size")["status"], "inconclusive", change)
        finally:
            del plug.BACKEND.explore

    def test_the_solver_reaches_what_random_inputs_do_not(self):
        self.assertEqual(self.failing("magic"), {"n": 1234567901})
        self.assertEqual(self.failing("word")["s"][:3], "qZ7")
        self.assertEqual(self.failing("first"), {"xs": []})

    def test_the_verdict_is_that_of_the_plain_run(self):
        """What CrossHair's process says about the clauses is not used: with that part removed the answer is the same."""
        old = plug.BACKEND.explore
        try:
            plug.BACKEND.explore = old.replace("            for c in ensures:\n", "            for c in []:\n")
            self.assertNotEqual(old, plug.BACKEND.explore)
            self.assertEqual(self.failing("magic"), {"n": 1234567901})
        finally:
            del plug.BACKEND.explore


if __name__ == "__main__":
    unittest.main()
