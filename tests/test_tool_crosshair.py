"""CrossHair as a method for Python: what it may say, and what it must not."""
import ast
import os
import tempfile
import unittest
from unittest import mock
from pathlib import Path

from ap.engine.toolplugins import crosshair as plug

FOUND = plug.BACKEND.detect()

# Traced execution leaves each of these open: it does not model the methods of a dict parameter, and
# its 60 paths end before the 90th turn of the loop in `count` and before 707 in `mirror`.
SOURCE = '''from typing import Dict, List


# ensures: result >= 0
def total(d: Dict[str, int]) -> int:
    return sum(abs(v) for v in d.values())


# requires: 0 <= n <= 300
# ensures: result == n
def count(n: int) -> int:
    i = 0
    while i < n:
        i += 1
        if i == 90:
            i += 1
    return i


# requires: 0 <= n < 1000
# ensures: result != "707"
def mirror(n: int) -> str:
    return str(n)[::-1]


# ensures: result >= 0
def bad_total(d: Dict[str, int]) -> int:
    return sum(v for v in d.values())


# ensures: result >= 0.5
def half(d: Dict[str, int]) -> float:
    return len(d.values()) / 2


# ensures: result >= 0
# raises ValueError: len(d) == 0
def checked(d: Dict[str, int]) -> int:
    if not d:
        raise ValueError("empty")
    return sum(abs(v) for v in d.values())


# ensures: result >= 0
def reads(d: Dict[str, int]) -> int:
    with open("/etc/hosts") as fh:
        return len(fh.read()) + len(d.values())
'''

DIRECT = '''from typing import Dict, List


# ensures: len(xs) == old(len(xs)) + 1
# ensures: forall(k, 0, old(len(xs)), xs[k] == old(xs[k]))
# ensures: len(xs) > 0 ==> xs[len(xs) - 1] == v
def push(xs: List[int], v: int) -> int:
    xs.append(v)
    return len(xs)


# requires: len(xs) > 0
# ensures: xs[0] == old(xs[0])
def stamp(xs: List[int], v: int) -> int:
    xs[0] = v
    return v


# ensures: result >= xs[0]
def first_or_zero(xs: List[int]) -> int:
    return xs[0] if xs else 0


# requires: xs[0] > 0
# ensures: result > 0
def head(xs: List[int]) -> int:
    return xs[0]


# requires: len(xs) > 2 and len(xs) < 2
# ensures: result == 0
def never(xs: List[int]) -> int:
    return 0


# requires: n >= 0
# ensures: result >= 0
def third(xs: List[int], n: int) -> int:
    if n > 40:
        raise ValueError("too far")
    return abs(xs[n])
'''


def tool_result(name):
    """What the adapter itself answers for a function of SOURCE."""
    from ap.engine import project
    return plug.BACKEND.check(SOURCE, "python", name, project.source_specs(SOURCE, "python")[name], {})


@unittest.skipUnless(FOUND, "CrossHair is not installed")
class ThroughAnyProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from ap.engine import project, testing
        cls.was = os.environ.get("ANYPROOF_CROSSHAIR_SECONDS")
        os.environ["ANYPROOF_CROSSHAIR_SECONDS"] = "4"
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "unit.py").write_text(SOURCE)
            # AnyProof's own generated inputs would find some of these failures before CrossHair is asked
            with mock.patch.dict(os.environ, {"ANYPROOF_FUNCTION_JOBS": "1"}), mock.patch.object(testing, "add", lambda res, *a: res):
                report = project.check_file(d, "unit.py", fresh=True, backend="crosshair")
        cls.report = report
        cls.f = {f["name"]: f for f in report["functions"]}

    @classmethod
    def tearDownClass(cls):
        if cls.was is None:
            os.environ.pop("ANYPROOF_CROSSHAIR_SECONDS", None)
        else:
            os.environ["ANYPROOF_CROSSHAIR_SECONDS"] = cls.was

    def test_no_violation_is_bounded_and_names_the_tool(self):
        f = self.f["total"]
        self.assertEqual(f["status"], "bounded_no_violation", f)
        self.assertEqual((f["backend"]["tool"], f["backend"]["method"]), ("crosshair", "bounded"))
        self.assertIn("4 CPU seconds", f["reason"])
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["backend"]["bound"], 4)

    def test_counterexample_is_rerun_on_the_real_function(self):
        scope = {}
        exec(SOURCE, scope)
        for name, expected in (("count", lambda n, got: 0 <= n <= 300 and got != n),
                               ("mirror", lambda n, got: 0 <= n < 1000 and got == "707")):
            f = self.f[name]
            self.assertEqual(f["status"], "counterexample_confirmed", f)
            self.assertEqual(f["found_by"], "crosshair")
            item = f["backend"]["failures"][0]
            self.assertEqual(item["replay"], "reproduced")
            for n in (item["inputs"]["n"], f["universal"]["failures"][0]["inputs"]["n"]):
                # the reported input meets the requires clause and the real function breaks the ensures clause on it
                self.assertTrue(expected(n, scope[name](n)), (name, n))

    def test_counterexample_that_cannot_be_rerun_stays_a_possible_failure(self):
        f = self.f["bad_total"]
        r = tool_result("bad_total")
        self.assertEqual(r["status"], "potential_counterexample", r)
        self.assertEqual(f["status"], "counterexample_confirmed", f)            # AnyProof's own testing finds it, too
        d = r["failures"][0]["inputs"]["d"]
        self.assertTrue(isinstance(d, dict) and all(type(k) is str and type(v) is int for k, v in d.items()), d)
        scope = {}
        exec(SOURCE, scope)
        self.assertLess(scope["bad_total"](dict(d)), 0)       # the reported input does break `result >= 0`

    def test_the_order_of_a_set_is_not_judged(self):
        # CrossHair runs in one process, which shows one order of the set
        text = "# ensures: result == 1\ndef f(n: int) -> int:\n    return len(list({'a', 'bb'})[0])\n"
        for v in (1, 2):
            self.assertIsNone(plug.BACKEND.check(text, "python", "f", {"ensures": ["result == %d" % v]}, {}))

    def test_contract_that_cannot_be_stated_is_not_checked(self):
        for name in ("half", "checked", "reads"):
            f = self.f[name]
            self.assertNotIn(f["status"], ("bounded_proof", "bounded_no_violation", "tool_proved", "potential_counterexample"), f)
            self.assertIsNone(tool_result(name))
            self.assertNotEqual((f.get("backend") or {}).get("tool"), "crosshair", f)


@unittest.skipUnless(FOUND, "CrossHair is not installed")
class Direct(unittest.TestCase):
    def ask(self, name, seconds=3):
        from ap.engine import project
        spec = project.source_specs(DIRECT, "python")[name]
        return plug.BACKEND.check(DIRECT, "python", name, spec, {"timeout": seconds})

    def test_old_forall_and_arrow_are_stated(self):
        got = self.ask("push")
        self.assertEqual(got["status"], "bounded_no_violation", got)
        self.assertIn("not a proof", got["reason"])

    def test_old_value_of_a_changed_list(self):
        got = self.ask("stamp")
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(len(inputs["xs"]) > 0 and inputs["xs"][0] != inputs["v"], inputs)
        self.assertIn("xs[0] == old(xs[0])", got["failures"][0]["what"])

    def test_clause_python_cannot_evaluate_is_not_a_pass(self):
        got = self.ask("first_or_zero")
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("cannot be evaluated", got["reason"])

    def test_requires_python_cannot_evaluate_is_not_a_pass(self):
        got = self.ask("head")
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("requires clause 'xs[0] > 0' cannot be evaluated", got["reason"])

    def test_requires_nothing_satisfies_is_not_a_pass(self):
        got = self.ask("never")
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("no input that meets the requires clauses", got["reason"])

    def test_unexpected_exception_is_reported_and_a_raise_on_purpose_is_not(self):
        got = self.ask("third")
        self.assertEqual(got["status"], "potential_counterexample", got)
        item = got["failures"][0]
        self.assertEqual(item["what"], "raises IndexError")
        xs, n = item["inputs"]["xs"], item["inputs"]["n"]
        self.assertTrue(0 <= n <= 40 and n >= len(xs), item)


class Statement(unittest.TestCase):
    """The wrapper is built without running the tool."""
    HEAD = "from typing import List\n\n\n"

    def build(self, clauses, body="    return 0\n", sig="xs: List[int], n: int", ret="int"):
        from ap.engine import project
        text = self.HEAD + "".join("# %s\n" % c for c in clauses) + "def f(%s) -> %s:\n" % (sig, ret) + body
        return plug.build(text, "f", project.source_specs(text, "python")["f"])

    def test_clause_forms(self):
        module = self.build(["requires: 0 <= n < len(xs)",
                             "ensures: forall(k, 0, n, xs[k] > 0 ==> result >= old(xs[k]))",
                             "ensures: exists(k, 0, len(xs), xs[k] == result) or result == 0"])[0]
        ast.parse(module)
        self.assertIn("_ap_b.all((_ap_implies(_ap_at(xs, k) > 0, result >= _ap_at(_ap_old_xs, k)) "
                      "for k in _ap_span(0, n)))", module)
        self.assertIn("_ap_b.any((_ap_at(xs, k) == result for k in _ap_span(0, _ap_b.len(xs))))", module)
        self.assertIn("_ap_old_xs = _ap_copy.deepcopy(xs)", module)
        self.assertIn("def _ap_check(xs: list[int], n: int) -> None:", module)

    def test_what_is_not_stated(self):
        for clauses, kw in (
                (["ensures: result >= helper(n)"], {}),                       # a name from outside the clause language
                (["requires: separate(xs, xs)", "ensures: result == 0"], {}),
                (["ensures: result == (lambda: 0)()"], {}),
                (["ensures: result >= 0.5"], {}),                             # floating point
                (["ensures: result >= 0"], {"sig": "x: float"}),
                (["ensures: result >= 0"], {"sig": "x"}),                     # no declared type
                (["ensures: result >= 0"], {"sig": "xs: list"}),              # element type unknown
                (["ensures: result >= 0"], {"body": "    import os\n    return len(os.listdir('.'))\n"}),
                (["ensures: result >= 0"], {"body": "    import random\n    return random.randint(0, n)\n"}),
                (["ensures: result >= 0"], {"body": "    return int(open('x').read())\n"}),
                (["ensures: result >= 0", "raises ValueError: n < 0"], {}),
                (["requires: result > 0", "ensures: result >= 0"], {}),
        ):
            with self.assertRaises(plug.Unstatable, msg=str(clauses)):
                self.build(clauses, **kw)

    def test_reported_call_is_read_back(self):
        row = "_ApFail: anyproof ensures 0 when calling _ap_check([0, -1], n = 3)"
        self.assertEqual(plug.call_inputs(row, "_ap_check", ["xs", "n"]), {"xs": [0, -1], "n": 3})
        self.assertIsNone(plug.call_inputs("x when calling _ap_check(float('nan'), 1)", "_ap_check", ["xs", "n"]))
        self.assertIsNone(plug.call_inputs("x when calling _ap_check([1])", "_ap_check", ["xs", "n"]))


if __name__ == "__main__":
    unittest.main()
