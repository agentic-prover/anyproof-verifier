"""One generated input that takes very long must not cost the results of the others, and must never count as a pass."""
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

from ap.engine import testing

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

LOOP = """def power(n: int, p: int) -> int:
    r = 1
    for i in range(n):
        r = 2 * r % p
    return r
"""
SPEC = {"requires": ["n >= 0 and p >= 2"], "ensures": ["0 <= result < p"]}


class SlowInputs(unittest.TestCase):
    def test_the_other_inputs_count(self):
        t = time.time()
        got = testing.python(LOOP, "power", SPEC)
        self.assertLess(time.time() - t, 15)
        self.assertGreater(got["ran"], 5)
        self.assertGreater(got["slow"], 0)
        self.assertIsNone(got["failure"])
        said = testing.add({"status": "inconclusive", "reason": "not decided"}, LOOP, "python", "power", SPEC)
        self.assertEqual(said["status"], "tested_no_violation")
        self.assertIn("took too long", said["reason"])

    def test_a_failure_is_still_found(self):
        got = testing.python(LOOP, "power", dict(SPEC, requires=["n >= 0 and p >= 1"]))
        self.assertEqual(got["failure"]["inputs"], {"n": 0, "p": 1})

    def test_nothing_finished_is_no_pass(self):
        text = "def f(n: int) -> int:\n    while True:\n        n += 1\n    return n\n"
        got = testing.python(text, "f", {"ensures": ["result > 0"]})
        self.assertEqual((got["ran"], got["failure"]), (0, None))
        said = testing.add({"status": "inconclusive", "reason": "not decided"}, text, "python", "f", {"ensures": ["result > 0"]})
        self.assertEqual(said["status"], "inconclusive")
        self.assertIn("no generated input finished", said["reason"])

    def test_code_that_takes_the_interruption_is_not_judged(self):
        text = ("def f(n: int) -> int:\n    try:\n        while n != 0:\n            pass\n    except:\n        return -1\n"
                "    return 1\n")
        got = testing.python(text, "f", {"ensures": ["result == 1"]})
        self.assertIsNone(got["failure"])
        self.assertGreater(got["slow"], 0)

    def test_what_cannot_be_interrupted(self):
        """A single operation on huge numbers ends only with the process; what was finished before is kept."""
        text = "def f(n: int) -> int:\n    print('{}')\n    if n < 100:\n        return 1\n    return 1 + 0 * len(str(3 ** (3 * 10 ** 7)))\n"
        got = testing.python(text, "f", {"ensures": ["result == 1"]}, seconds=3.0)
        self.assertIsNone(got.get("failure"))
        self.assertTrue(got.get("ran") or got.get("skipped"), got)


HARD = """def modp(n: int, p: int) -> int:
    res, x = 1, 2
    while n != 0:
        if n % 2 == 1:
            res = res * x % p
        x = x * x % p
        n //= 2
    return res % p
"""


class SlowSolver(unittest.TestCase):
    def test_the_time_for_a_function_is_kept(self):
        """One step of Z3 5 on powers did not look at its time limit: this check ran for minutes instead of its 25 seconds
        and the few that testing takes. In a process of its own, because a solver like that can only be ended with it."""
        contract = ("# requires: n >= 0\n# requires: p >= 1\n# ensures: 0 <= result < p\n# ensures: result == 2 ** n % p\n")
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.py"), "w") as fh:
                fh.write(contract + HARD)
            r = subprocess.run([sys.executable, os.path.join(ROOT, "anyproof.py"), "check", "a.py", "--json", "--jobs", "1", "--backend", "traced"],
                               cwd=d, capture_output=True, text=True, timeout=70, env=dict(os.environ, ANYPROOF_FUNCTION_SECONDS="25"))
        got = json.loads(r.stdout)["files"][0]["functions"][0]
        self.assertIn(got["status"], ("partly_proved", "tested_no_violation", "inconclusive"), got)


if __name__ == "__main__":
    unittest.main()
