"""Nagini as an AnyProof method: Python functions proved against their written contract.

Every run starts a JVM and takes about 13 seconds, so what can be decided from the printed program alone is tested
without one."""
import os
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import nagini

PROVED = '''# ensures: len(xs) == old(len(xs))
# ensures: forall(k, 0, len(xs), xs[k] == 0)
def clear(xs: list[int]) -> None:
    i = 0
    # invariant: 0 <= i and i <= len(xs)
    # invariant: forall(k, 0, i, xs[k] == 0)
    while i < len(xs):
        xs[i] = 0
        i += 1
'''

# Nagini's own division is Viper's: it proves 7 // -2 == -3, which is false in Python
DIVISION = '''# requires: b != 0
# ensures: implies(b < 0, b < result and result <= 0)
# ensures: implies(b > 0, 0 <= result and result < b)
def remainder(a: int, b: int) -> int:
    return a % b


# ensures: result == -3
def wrong_quotient(a: int) -> int:
    return 7 // -2


# requires: b < 0
# ensures: result >= 0
def wrong_remainder(a: int, b: int) -> int:
    return a % b
'''

WRONG = '''# ensures: result == 1 and result == 2
def endless(n: int) -> int:
    return endless(n)


# ensures: result == 100 // 7
def by_helper(x: int) -> int:
    return part(x)


# requires: y != 0
def part(y: int) -> int:
    return 100 // y
'''

HEAD = "from typing import List\n\n\n"
# each of these must make the tool not apply: a body, a type or a clause with no exact counterpart
REFUSED = {
    "a float": "# ensures: result >= x\ndef f(x: float) -> float:\n    return x\n",
    "true division": "# ensures: result == x\ndef f(x: int) -> int:\n    return x / 1\n",
    "bool arithmetic": "# ensures: result >= 0\ndef f(x: bool) -> int:\n    return x + 1\n",
    "a power": "# ensures: result >= 0\ndef f(x: int) -> int:\n    return x ** 2\n",
    "a string": "# ensures: len(result) == len(s)\ndef f(s: str) -> str:\n    return s\n",
    "truth of an int": "# ensures: result == 1\ndef f(x: int) -> int:\n    if x:\n        return 1\n    return 1\n",
    "two lists, one changed": "# ensures: len(xs) == old(len(xs))\ndef f(xs: List[int], ys: List[int]) -> None:\n    if len(xs) > 0:\n        xs[0] = 1\n",
    "a second name for a list": "# ensures: result == 1\ndef f(xs: List[int]) -> int:\n    ys = xs\n    ys.append(1)\n    return 1\n",
    "lists compared": "# ensures: result == True\ndef f(xs: List[int]) -> bool:\n    return xs == xs\n",
    "a name that may be unset": "# ensures: result == 1\ndef f(x: int) -> int:\n    if x > 0:\n        y = 1\n    return y\n",
    "a loop variable after the loop": "# ensures: result >= 0\ndef f(n: int) -> int:\n    for i in range(n):\n        pass\n    return i\n",
    "no return": "# ensures: result == 1\ndef f(x: int) -> int:\n    if x > 0:\n        return 1\n",
    "a default": "# ensures: result == x\ndef f(x: int = 1) -> int:\n    return x\n",
    "a decorator": "def d(g):\n    return lambda x: 5\n\n\n# ensures: result == x\n@d\ndef f(x: int) -> int:\n    return x\n",
    "a recursive helper": "def g(x: int) -> int:\n    return g(x)\n\n\n# ensures: result == 1\ndef f(x: int) -> int:\n    return g(x)\n",
    "a raises clause": "# raises ValueError: x < 0\n# ensures: result == x\ndef f(x: int) -> int:\n    return x\n",
    "a raise": "# ensures: result == x\ndef f(x: int) -> int:\n    if x < 0:\n        raise ValueError()\n    return x\n",
    "an unknown function": "# ensures: result == g(x)\ndef f(x: int) -> int:\n    return x\n",
    "a slice in a clause": "# ensures: xs[:1] == xs[:1]\ndef f(xs: List[int]) -> int:\n    return 1\n",
    "old in requires": "# requires: old(x) > 0\n# ensures: result == x\ndef f(x: int) -> int:\n    return x\n",
    "a search in requires": "# requires: exists(k, 0, 5, xs[k] == 1)\n# ensures: result == 1\ndef f(xs: List[int]) -> int:\n    return 1\n",
    # names with another meaning
    "int is float": "int = float\n\n\n# ensures: result == x\ndef f(x: int) -> int:\n    return x\n",
    "len is redefined": "def len(x):\n    return 5\n\n\n# ensures: result == 5\ndef f(xs: List[int]) -> int:\n    return len(xs)\n",
    "abs is redefined": "abs = max\n\n\n# ensures: result >= 0\ndef f(x: int) -> int:\n    return abs(x)\n",
    "a helper named abs": "def abs(x: int) -> int:\n    return x\n\n\n# ensures: result >= 0\ndef f(x: int) -> int:\n    return abs(x)\n",
    "a helper named max": "def max(x: int, y: int) -> int:\n    return x\n\n\n# ensures: result >= y\ndef f(x: int, y: int) -> int:\n    return max(x, y)\n",
    "a constant named len": "len = 5\n\n\n# ensures: result == 5\ndef f(x: int) -> int:\n    return len\n",
    "star import": "from shapes import *\n\n\n# ensures: result == x\ndef f(x: int) -> int:\n    return x\n",
    "List is something else": "List = dict\n\n\n# ensures: result == 1\ndef f(xs: List[int]) -> int:\n    return 1\n",
    "a second definition": "# ensures: result == x\ndef f(x: int) -> int:\n    return x\n\n\ndef f(x: int) -> int:\n    return 5\n",
    "a helper bound again": "def g(x: int) -> int:\n    return x\n\n\n# ensures: result == x\ndef f(x: int) -> int:\n    return g(x)\n\n\ng = abs\n",
    "a constant that changes": "LIMIT = 3\n\n\ndef bump():\n    global LIMIT\n    LIMIT = 9\n\n\n# ensures: result <= 3\ndef f(x: int) -> int:\n    return min(x, LIMIT)\n",
    "a namespace changed": "globals()['abs'] = max\n\n\n# ensures: result >= 0\ndef f(x: int) -> int:\n    return abs(x)\n",
    "Nagini's own words": "from nagini_contracts.contracts import Assume\n\n\n# ensures: result == 1\ndef f(x: int) -> int:\n    Assume(False)\n    return x\n",
    "ContractOnly": "from nagini_contracts.contracts import ContractOnly\n\n\n# ensures: result == 1\n@ContractOnly\ndef f(x: int) -> int:\n    return x\n",
}


def unit(text, name="f"):
    return nagini.Unit(text, name, project.source_specs(text, "python")[name])


class NaginiProgramTest(unittest.TestCase):
    """What is printed, or refused; no tool is run."""

    def test_what_has_no_exact_counterpart_is_refused(self):
        for what, text in REFUSED.items():
            spec = project.source_specs(HEAD + text, "python").get("f")
            with self.subTest(what):
                with self.assertRaises(nagini.Refused):
                    nagini.Unit(HEAD + text, "f", spec)

    def test_nothing_is_assumed(self):
        for text, name in ((PROVED, "clear"), (DIVISION, "remainder"), (WRONG, "by_helper")):
            source = unit(text, name).source
            for word in ("Assume", "ContractOnly", "Predicate", "Unfold", "Decreases"):
                self.assertNotIn(word, source)

    def test_a_list_that_is_only_read_may_be_passed_twice(self):
        source = unit("# ensures: result >= 0\ndef f(xs: list[int], ys: list[int]) -> int:\n    return len(xs) + len(ys)\n").source
        self.assertIn("Requires(Acc(list_pred(v_xs), 1/100))", source)
        self.assertNotIn("Requires(Acc(list_pred(v_xs)))", source)

    def test_an_index_in_a_clause_is_guarded(self):
        self.assertTrue(unit("# ensures: xs[-1] == xs[-1]\ndef f(xs: list[int]) -> int:\n    return 1\n").ensures[0].startswith(
            "((0 <= (-1) and (-1) < len(v_xs)))"))

    def test_only_an_exact_run_counts(self):
        read = nagini.BACKEND.errors
        good = "Verification failed\nErrors:\nAssert might fail. (unit.py@3.4--3.9)\nVerification took 3.01 seconds.\n"
        self.assertEqual(read(good), [(3, "Assert might fail.")])
        for bad in ("Verification successful\nVerification took 3.0 seconds.\n", good.replace("(unit.py@3.4--3.9)", ""),
                    "Translation failed\n" + good, good + "Traceback\n", ""):
            self.assertIsNone(read(bad))


@unittest.skipUnless(nagini.BACKEND.detect(), "Nagini is not installed")
class NaginiTest(unittest.TestCase):
    def direct(self, text, name):
        return nagini.BACKEND.check(text, "python", name, project.source_specs(text, "python")[name], {})

    def test_a_function_that_changes_a_list_is_proved(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.py"), "w", encoding="utf-8") as fh:
                fh.write(PROVED)
            f, = project.check_file(d, "unit.py", fresh=True, backend="nagini")["functions"]
        self.assertEqual((f["status"], (f.get("backend") or {}).get("tool")), ("tool_proved", "nagini"), f)
        self.assertNotIn("terminates", f["backend"])
        self.assertIn("Termination is not claimed", f["reason"])

    def test_division_is_pythons(self):
        got = self.direct(DIVISION, "remainder")
        self.assertEqual((got["status"], got.get("terminates")), ("tool_proved", True), got)
        for name in ("wrong_quotient", "wrong_remainder"):
            got = self.direct(DIVISION, name)
            self.assertEqual(got["status"], "inconclusive", got)

    def test_wrong_functions_are_not_proved(self):
        for name, said in (("endless", "promises False"), ("by_helper", "precondition")):
            got = self.direct(WRONG, name)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(said, got["reason"])


if __name__ == "__main__":
    unittest.main()
