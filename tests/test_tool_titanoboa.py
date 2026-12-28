"""Hypothesis with titanoboa's strategies on Vyper functions."""
import tempfile
import unittest
from pathlib import Path

from ap.engine import project
from ap.engine.toolplugins import titanoboa as tool

HAVE = tool.BACKEND.detect()
SOURCE = '''# pragma version ^0.4.0
MOST: constant(uint256) = 8
total: uint256

# requires: a <= 1000000 && b <= 1000000
# ensures: result == a + b
@external
@pure
def add(a: uint256, b: uint256) -> uint256:
    return a + b

# ensures: result == a + b
@external
@pure
def add_open(a: uint256, b: uint256) -> uint256:
    return a + b

# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
@external
@pure
def biggest_wrong(xs: DynArray[int128, MOST]) -> int128:
    m: int128 = 0
    for x: int128 in xs:
        if x > m:
            m = x
    return m

# ensures: result == a
@external
@pure
def rare(a: uint256) -> uint256:
    if a == 987654321987:
        return 0
    return a

# ensures: result == a
@internal
@pure
def _edge(a: int128) -> int128:
    if a == min_value(int128):
        return 0
    return a

# ensures: result > 200
@external
@pure
def picky(a: uint8) -> uint8:
    assert a > 200
    return a

# ensures: result >= a
@external
@view
def stateful(a: uint256) -> uint256:
    return a + self.total

# requires: a > 5 && a < 3
# ensures: result == a
@external
@pure
def never(a: uint8) -> uint8:
    return a
'''


@unittest.skipUnless(HAVE, "vyper with titanoboa is not installed")
class Boa(unittest.TestCase):
    def ask(self, name, requires, ensures, **more):
        return tool.BACKEND.check(SOURCE, "vyper", name, dict({"requires": requires, "ensures": ensures}, **more), {})

    def failing(self, *case):
        r = self.ask(*case)
        self.assertEqual(r["status"], "potential_counterexample", r)
        return r["failures"][0]["inputs"], r["failures"][0]["outcome"]

    def test_through_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "unit.vy").write_text(SOURCE)
            report = project.check_file(Path(d), "unit.vy", fresh=True, backend="titanoboa")
        got = {f["name"]: f for f in report["functions"]}
        f = got["add"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "titanoboa"), f)
        self.assertIn("%d distinct generated inputs" % tool.EXAMPLES, f["reason"])
        self.assertIn("Not a proof", f["reason"])
        for name in ("add_open", "biggest_wrong", "_edge"):
            self.assertEqual(got[name]["status"], "counterexample_confirmed", got[name])
        for name in ("stateful", "never"):
            self.assertNotIn(got[name]["status"], ("tested_no_violation", "counterexample_confirmed"), got[name])

    def test_failures_are_shrunk_and_real(self):
        i, _ = self.failing("biggest_wrong", ["len(xs) > 0"], ["exists(k, 0, len(xs), xs[k] == result)"])
        self.assertEqual(i, {"xs": [-1]})
        self.assertEqual(self.failing("rare", [], ["result == a"])[0], {"a": 987654321987})
        self.assertEqual(self.failing("_edge", [], ["result == a"])[0], {"a": -2 ** 127})
        i, outcome = self.failing("add_open", [], ["result == a + b"])
        self.assertGreaterEqual(i["a"] + i["b"], 2 ** 256)
        self.assertIn("safeadd", outcome)

    def test_a_declined_input_is_not_counted(self):
        r = self.ask("picky", [], ["result > 200"])
        self.assertEqual(r["status"], "tested_no_violation", r)
        self.assertLessEqual(r["examples"], 55)                     # 201 to 255
        self.assertGreater(r["declined"], 0)

    def test_what_is_not_a_pass(self):
        self.assertIn("contract storage", self.ask("stateful", [], ["result >= a"])["reason"])
        self.assertEqual(self.ask("never", ["a > 5 && a < 3"], ["result == a"])["status"], "inconclusive")
        self.assertIsNone(self.ask("add", [], ["frob(a) == result"]))
        self.assertIsNone(self.ask("add", [], ["result >= a"], raises={"x": "a < 0"}))


if __name__ == "__main__":
    unittest.main()
