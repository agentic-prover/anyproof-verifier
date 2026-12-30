"""The Hypothesis adapter (ap/engine/toolplugins/hypothesis.py), through project.check_file.

Hypothesis is a test tool: its passing run must read as a test of N inputs, its failing input
must be a real violation of the written contract, and a contract it cannot state must get no
positive result from it.
"""
import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from ap.engine import backends, project, testing  # noqa: E402
from ap.engine.toolplugins import hypothesis as plug  # noqa: E402

SOURCE = '''
# ensures: result == sum(d[k] for k in d)
def total(d: dict[str, int]) -> int:
    t = 0
    for k in d:
        t += d[k]
    return t


# requires: len(d) >= 5
# ensures: result == sum(d[k] for k in d)
def total_of_many(d: dict[str, int]) -> int:
    t = 0
    for k in d:
        t += d[k]
    return t


# requires: n >= 0
# ensures: result * result <= n
# ensures: n < (result + 1) * (result + 1)
def root(n: int) -> int:
    r = int(float(n) ** 0.5)
    return r


# ensures: all(ord(c) < 128 for c in result)
def plain_keys(d: dict[str, int]) -> str:
    out = ""
    for k in d:
        if k.isalpha():
            out += k
    return out


# ensures: result == len(d) + missing(d)
def keys_total(d: dict[str, int]) -> int:
    n = 0
    for k in d:
        n += 1
    return n


# ensures: result >= 0
def first_size(path: str) -> int:
    with open(path) as fh:
        return len(fh.readline())


# ensures: result >= 0
def untyped(d) -> int:
    n = 0
    for k in d:
        n += 1
    return n
'''

POSITIVE = ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved", "paths_proved", "model_proved")


def root(n):
    return int(float(n) ** 0.5)


def plain_keys(d):
    return "".join(k for k in d if k.isalpha())


@unittest.skipUnless(plug.BACKEND.detect(), "the hypothesis library is not installed")
class HypothesisTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        with open(os.path.join(cls.dir.name, "unit.py"), "w", encoding="utf-8") as fh:
            fh.write(SOURCE)
        report = project.check_file(cls.dir.name, "unit.py", fresh=True, backend="hypothesis")
        cls.report = report
        cls.f = {f["name"]: f for f in report["functions"]}
        cls.specs = project.source_specs(SOURCE, "python")

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def test_registered_as_a_test_tool_that_runs_code(self):
        b = next(b for b in backends.REGISTRY if b.name == "hypothesis")
        self.assertIs(b, plug.BACKEND)
        self.assertEqual((b.method, b.executes_code, b.adapter, b.langs), (backends.TESTING, True, True, ("python",)))
        # the plug-in's file name does not hide the library from the interpreter that runs the tests
        self.assertTrue(b.detect().startswith("hypothesis "))
        self.assertNotIn("error", self.report)
        self.assertEqual(self.report.get("chosen_method"), "hypothesis")
        # it runs only what AnyProof's own method would run too, so it is asked by default
        self.assertIn("hypothesis", [x.name for x, _ in backends.active("python", "auto")])

    def test_correct_function_is_tested_not_proved(self):
        both = self.f["total_of_many"]
        self.assertEqual(both["status"], "tested_no_violation", both)
        self.assertIn("Also tested by hypothesis", both["reason"])
        # the same where AnyProof's own tester has nothing to say
        # (one function in the file: it is then checked in this process, where the switch works)
        with tempfile.TemporaryDirectory() as d, mock.patch.dict(testing.RUNNERS, python=lambda *a, **k: {"skipped": "switched off for this test"}):
            with open(os.path.join(d, "unit.py"), "w", encoding="utf-8") as fh:
                fh.write(SOURCE[SOURCE.index("# requires: len(d) >= 5"):SOURCE.index("# requires: n >= 0")])
            f = project.check_file(d, "unit.py", fresh=True, backend="hypothesis")["functions"][0]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual(f["backend"]["tool"], "hypothesis")
        self.assertEqual(f["backend"]["method"], "testing")
        n = f["backend"]["examples"]
        self.assertGreater(n, 0)
        self.assertIn("%d distinct generated inputs" % n, f["reason"])
        self.assertIn("[hypothesis]", f["reason"])
        self.assertIn("not a proof", f["reason"].lower())

    def test_correct_function_already_tested_by_anyproof(self):
        f = self.f["total"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual(f["backend"]["tool"], "hypothesis")
        self.assertEqual(f["backend"]["status"], "tested_no_violation")
        self.assertEqual(f["backend"]["examples"], 200)

    def test_wrong_function_is_reproduced(self):
        f = self.f["root"]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f.get("found_by"), "hypothesis")
        item = f["backend"]["failures"][0]
        self.assertEqual(item["replay"], "reproduced")
        n = item["inputs"]["n"]
        r = root(n)
        self.assertGreaterEqual(n, 0)                               # meets the requires clause
        self.assertFalse(r * r <= n < (r + 1) * (r + 1), (n, r))    # and breaks an ensures clause
        shown = f["universal"]["failures"][0]["inputs"]
        self.assertEqual(shown["n"], n)

    def test_wrong_function_with_a_dict_input_is_run_again_and_confirmed(self):
        f = self.f["plain_keys"]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["found_by"], "hypothesis")
        self.assertEqual(f["backend"]["tool"], "hypothesis")
        item = f["backend"]["failures"][0]
        self.assertEqual(item["clause"], "all(ord(c) < 128 for c in result)")
        d = item["inputs"]["d"]
        self.assertIsInstance(d, dict)
        self.assertTrue(any(ord(c) >= 128 for c in plain_keys(d)), d)
        self.assertEqual(len(d), 1, "Hypothesis shrinks to one key")
        self.assertEqual(len(next(iter(d))), 1, "of one character")

    def test_contract_it_cannot_state_gets_nothing_from_it(self):
        for name in ("keys_total", "first_size", "untyped"):
            f = self.f[name]
            self.assertNotIn(f["status"], POSITIVE, f)
            self.assertIsNone(f.get("backend"), f)
            self.assertIsNone(plug.BACKEND.check(SOURCE, "python", name, self.specs.get(name), {}))

    def test_no_contract_or_other_language_does_not_apply(self):
        self.assertIsNone(plug.BACKEND.check(SOURCE, "python", "total", None, {}))
        self.assertIsNone(plug.BACKEND.check(SOURCE, "python", "total", {"requires": [], "ensures": []}, {}))
        self.assertIsNone(plug.BACKEND.check(SOURCE, "c", "total", {"ensures": ["result >= 0"]}, {}))

    def test_same_result_every_run(self):
        spec = {"requires": ["n >= 0"], "ensures": ["result * result <= n", "n < (result + 1) * (result + 1)"]}
        a = plug.BACKEND.check(SOURCE, "python", "root", spec, {})
        b = plug.BACKEND.check(SOURCE, "python", "root", spec, {})
        self.assertEqual(a["status"], "potential_counterexample")
        self.assertEqual(a["failures"][0]["inputs"], b["failures"][0]["inputs"])

    def test_requires_nothing_satisfies_is_not_a_pass(self):
        res = plug.BACKEND.check(SOURCE, "python", "total", {"requires": ["len(d) > 50"],
                                                             "ensures": ["result == 0"]}, {})
        self.assertEqual(res["status"], "inconclusive", res)
        self.assertIn("none satisfied the requires clauses", res["reason"])

    def test_slow_inputs_are_abandoned_not_passed(self):
        src = ("def spin(n: int) -> int:\n    k = 0\n    while k < n:\n        k += 1\n    return k\n")
        res = plug.BACKEND.check(src, "python", "spin", {"requires": ["n >= 0"], "ensures": ["result == n"]},
                                 {"seconds": 6})
        self.assertEqual(res["status"], "tested_no_violation", res)
        self.assertGreater(res["abandoned_slow"], 0)
        self.assertIn("abandoned without a verdict", res["reason"])

    def test_declared_and_undeclared_exceptions(self):
        src = ("def inv(x: float) -> float:\n    return 1.0 / x\n")
        res = plug.BACKEND.check(src, "python", "inv", {"ensures": ["result != 0.0"]}, {})
        self.assertEqual(res["status"], "potential_counterexample", res)
        self.assertEqual(res["failures"][0]["inputs"], {"x": 0.0})
        self.assertIn("ZeroDivisionError", res["failures"][0]["what"])
        self.assertEqual(res["failures"][0]["line"], 2)
        # with the requires clause the contract holds: 1.0 / x is not 0.0 for any finite x
        ok = plug.BACKEND.check(src, "python", "inv", {"requires": ["x != 0.0"], "ensures": ["result != 0.0"]}, {})
        self.assertEqual(ok["status"], "tested_no_violation", ok)
        # raised under its stated condition is the declared behaviour; outside it, a failure
        ok = plug.BACKEND.check(src, "python", "inv", {"ensures": ["result != 0.0"],
                                                       "raises": {"raise:ZeroDivisionError": "x == 0.0"}}, {})
        self.assertEqual(ok["status"], "tested_no_violation", ok)
        bad = plug.BACKEND.check(src, "python", "inv", {"ensures": ["result != 0.0"],
                                                        "raises": {"raise:ZeroDivisionError": "x > 1.0"}}, {})
        self.assertEqual(bad["status"], "potential_counterexample", bad)
        self.assertEqual(bad["failures"][0]["inputs"], {"x": 0.0})
        self.assertIn("raised outside its stated condition", bad["failures"][0]["what"])

    def test_the_library_is_not_shadowed_by_the_plug_in(self):
        import subprocess
        r = subprocess.run([sys.executable, "-c", "import ap.engine.toolplugins.hypothesis as p, hypothesis as h; "
                            "print(p.__file__ != h.__file__ and hasattr(h, 'given'))"],
                           capture_output=True, text=True, cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        self.assertEqual(r.stdout.strip(), "True", r.stderr[-300:])


@unittest.skipUnless(plug.BACKEND.detect(), "Hypothesis is not installed")
class TypingNames(unittest.TestCase):
    def test_names_of_typing_are_there(self):
        """The gate takes `from typing import List` out of the file, so the driver has to supply the name."""
        text = "from typing import List\n\n\ndef g(xs: List[int]) -> int:\n    return len(xs)\n"
        for clause, status in (("result >= 0", "tested_no_violation"), ("result < 10", "potential_counterexample")):
            got = plug.BACKEND.check(text, "python", "g", {"ensures": [clause]}, {})
            self.assertEqual(got["status"], status, got)


if __name__ == "__main__":
    unittest.main()


class GivenInputs(unittest.TestCase):
    """A tool's counterexample with inputs other than integers is run on the real function."""

    TEXT = ("def bad_total(d: dict[str, int]) -> int:\n    s = 0\n    for k in d:\n"
            "        if len(k) == 2 and d[k] < 0:\n            s += d[k]\n    return s\n")
    SPEC = {"requires": ["len(d) >= 1"], "ensures": ["result >= 0"]}

    def test_a_failing_input_is_confirmed_and_a_passing_one_is_not(self):
        from ap.engine import testing
        got = testing.confirm(self.TEXT, "python", "bad_total", self.SPEC, {"d": {"ab": -1}})
        self.assertEqual(got["inputs"], {"d": {"ab": -1}})
        self.assertIsNone(testing.confirm(self.TEXT, "python", "bad_total", self.SPEC, {"d": {"abc": -1}}))

    def test_an_input_that_json_cannot_carry_as_the_declared_type_confirms_nothing(self):
        from ap.engine import testing
        self.assertIsNone(testing.confirm(self.TEXT, "python", "bad_total", self.SPEC, {"d": [1]}))
