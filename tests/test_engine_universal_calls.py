"""Calls cut by the callee's contract: the caller is checked against the contract, the callee is
proved against it separately, and nothing is proved through a contract that does not hold."""
import os
import random
import time
import unittest

from ap.engine import project, universal

HERE = os.path.dirname(__file__)


def pair(rng):
    """A helper and a caller. Contracts and bodies are drawn independently, so many are wrong."""
    body = rng.choice(["return x if x >= 0 else -x", "return x + 1", "return x * 2",
                       "if x > 10:\n        return 10\n    return x", "return x - 3"])
    g_post = rng.choice(["result >= 0", "result >= x", "result <= 10", "result == x + 1", "result != x",
                         "result >= x and result <= x * 2 + 20"])
    g_pre = rng.choice([None, "x >= 0", "x <= 50"])
    use = rng.choice(["g(a)", "g(a + 1)", "g(a) + g(b)", "g(a - b)", "g(g(a))"])
    f_post = rng.choice(["result >= 0", "result >= a", "result <= 20", "result != 7", "result >= a + b"])
    f_pre = rng.choice([None, "a >= 0 and b >= 0", "a >= 0 and a <= 40 and b >= 0 and b <= 40"])
    text = ("%s# ensures: %s\ndef g(x: int) -> int:\n    %s\n\n%s# ensures: %s\n"
            "def f(a: int, b: int) -> int:\n    return %s\n"
            % ("# requires: %s\n" % g_pre if g_pre else "", g_post, body,
               "# requires: %s\n" % f_pre if f_pre else "", f_post, use))
    return text, g_pre, f_pre, f_post


class Calls(unittest.TestCase):
    def test_named_cases(self):
        with open(os.path.join(HERE, "data_modular_calls.py")) as fh:
            text = fh.read()
        specs = project.source_specs(text, "python")
        want = {"clamp": "paths_proved", "percent": "paths_proved", "both": "paths_proved",
                "weak_clamp": "paths_proved",
                "bad_caller": "counterexample_confirmed",       # calls clamp with lo > hi
                "too_much": "counterexample_confirmed",         # found by following the call
                "lying": "counterexample_confirmed",
                "trusts_liar": "counterexample_confirmed",      # the liar's contract is never relied on
                "needs_more": "paths_proved"}                   # the weak contract is not enough; the call is followed
        got = {n: universal.check(text, "python", n, specs.get(n), max_paths=40) for n in want}
        for name, status in want.items():
            self.assertEqual(got[name]["status"], status, "%s: %s" % (name, got[name]))
        self.assertEqual(got["percent"]["relies_on_contracts"], ["clamp"])
        self.assertIn("outside its requires", got["bad_caller"]["failures"][0]["outcome"])
        self.assertNotIn("relies_on_contracts", got["needs_more"])

    def test_no_proof_through_a_false_contract(self):
        rng, tally, relied = random.Random(61), {}, 0
        for _ in range(120):
            text, g_pre, f_pre, f_post = pair(rng)
            specs = project.source_specs(text, "python")
            got = universal.check(text, "python", "f", specs["f"], max_paths=30)
            tally[got["status"]] = tally.get(got["status"], 0) + 1
            relied += bool(got.get("relies_on_contracts"))
            space = {}
            exec(text, space)
            for a in range(-12, 60, 3):
                for b in (-7, -1, 0, 1, 5, 33, 41):
                    if f_pre and not eval(f_pre, {"a": a, "b": b}):
                        continue
                    result = space["f"](a, b)
                    if got["status"] == "paths_proved":
                        self.assertTrue(eval(f_post, {"a": a, "b": b, "result": result}),
                                        "%s\nwith a=%d b=%d returns %d\n%s" % (text, a, b, result, got))
            if got["status"] == "counterexample_confirmed" and "clause" in got["failures"][0]:
                bad = got["failures"][0]["inputs"]
                self.assertFalse(eval(f_post, dict(bad, result=space["f"](bad["a"], bad["b"]))), text)
        print("\ncallers of a helper with a contract: %s, %d proofs through a contract" % (sorted(tally.items()), relied))
        self.assertGreater(tally.get("paths_proved", 0), 8)
        self.assertGreater(tally.get("counterexample_confirmed", 0), 20)
        self.assertGreater(relied, 3)

    def test_a_call_chain_costs_the_same_per_function(self):
        """Eight functions, each with three branches, each calling the next. Followed call by call
        the last caller has 3^8 paths; with contracts each has a handful."""
        parts = ["# ensures: 0 <= result and result <= 9\ndef f0(x: int) -> int:\n    if x < 0:\n        return 0\n"
                 "    if x > 9:\n        return 9\n    return x\n"]
        for k in range(1, 8):
            parts.append("# ensures: 0 <= result and result <= 9\ndef f%d(x: int) -> int:\n    if x < %d:\n"
                         "        return f%d(x + 1)\n    if x > %d:\n        return f%d(x - 1)\n    return f%d(x)\n"
                         % (k, -k, k - 1, k + 20, k - 1, k - 1))
        text = "\n".join(parts)
        specs = project.source_specs(text, "python")
        started = time.time()
        got = universal.check(text, "python", "f7", specs["f7"], max_paths=40)
        self.assertEqual(got["status"], "paths_proved", got)
        self.assertLessEqual(got["paths"], 6)
        self.assertEqual(got["relies_on_contracts"], ["f6"])
        self.assertLess(time.time() - started, 120)


if __name__ == "__main__":
    unittest.main()
