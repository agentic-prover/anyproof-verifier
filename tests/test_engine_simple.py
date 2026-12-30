"""A contract that names a simple version of the function: `# ensures: result == simple(xs)`."""
import importlib.util
import json
import os
import tempfile
import unittest
from unittest import mock

from ap.engine import agent, backends, project, record, simple, testing, universal

GAP = "def gap(a: int, b: int) -> int:\n    if a >= b:\n        return a - b\n    return b - a\n\n\n"
STRICT = "def strict(a: int) -> int:\n    if a < 0:\n        raise ValueError('no')\n    return a\n\n\n"
GOOD = ("paths_proved", "tool_proved", "partly_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")
PROVED = ("paths_proved", "tool_proved", "bounded_proof")


def check(text, backend="traced", **more):
    with tempfile.TemporaryDirectory() as d:
        for name, body in dict(more, a=text).items():
            with open(os.path.join(d, name + ".py"), "w") as fh:
                fh.write(body)
        r = project.check_file(d, "a.py", fresh=True, backend=backend)
        return {f["name"]: f for f in r["functions"]}, r


class Compared(unittest.TestCase):
    def test_equal_and_different(self):
        got, r = check(GAP + "# ensures: result == gap(a, b)\ndef f(a: int, b: int) -> int:\n    return abs(a - b)\n\n\n"
                       "# ensures: result == gap(a, b)\ndef g(a: int, b: int) -> int:\n    return abs(a - b) if a != 77 else 0\n")
        self.assertEqual(got["f"]["status"], "paths_proved")
        self.assertIn("result == gap(a, b)", got["f"]["reason"])
        self.assertEqual(got["g"]["status"], "counterexample_confirmed")
        item = got["g"]["universal"]["failures"][0]
        self.assertIn("returns 0; gap returns ", item["outcome"])
        self.assertEqual(item["clause"], "result == gap(a, b)")
        self.assertEqual(set(got), {"gap", "f", "g"})
        self.assertNotIn("__compared", json.dumps(r))
        self.assertEqual([got[n]["line"] for n in ("gap", "f", "g")], [1, 8, 13])

    def test_the_rest_of_the_contract_counts(self):
        text = GAP + "# requires: a > b\n# ensures: result == gap(a, b)\n# ensures: result >= %d\ndef f(a: int, b: int) -> int:\n    return a - b\n"
        self.assertEqual(check(text % 1)[0]["f"]["status"], "paths_proved")
        bad = check(text % 2)[0]["f"]
        self.assertEqual((bad["status"], bad["universal"]["failures"][0]["clause"]), ("counterexample_confirmed", "result >= 2"))

    def test_an_error_in_the_simple_version_is_a_difference(self):
        text = STRICT + "%s# ensures: result == strict(a)\ndef f(a: int) -> int:\n    return a\n"
        bad = check(text % "")[0]["f"]
        self.assertEqual(bad["status"], "counterexample_confirmed")
        self.assertIn("strict fails with ValueError", bad["universal"]["failures"][0]["outcome"])
        self.assertEqual(check(text % "# raises ValueError: a < 0\n")[0]["f"]["status"], "counterexample_confirmed")
        self.assertEqual(check(text % "# requires: a >= 0\n")[0]["f"]["status"], "paths_proved")

    def test_neither_can_touch_the_other(self):
        drain = "def drain(xs: list[int]) -> int:\n    n = 0\n    while xs:\n        xs.pop()\n        n += 1\n    return n\n\n\n"
        got = check(drain + "# ensures: result == drain(xs)\n# ensures: len(xs) == result\ndef f(xs: list[int]) -> int:\n    return len(xs)\n")[0]["f"]
        self.assertIn(got["status"], GOOD)
        size = "def size(xs: list[int]) -> int:\n    return len(xs)\n\n\n"
        text = size + "# ensures: result == size(%s)\ndef f(xs: list[int]) -> int:\n    n = len(xs)\n    xs.append(1)\n    return n\n"
        self.assertIn(check(text % "old(xs)")[0]["f"]["status"], GOOD)
        self.assertEqual(check(text % "xs")[0]["f"]["status"], "counterexample_confirmed")      # as in every clause: after the call

    def test_what_is_refused(self):
        for text, why in (
                ("# ensures: result == f(a)\ndef f(a: int) -> int:\n    return a\n", "compares f with itself"),
                ("def g(a: int) -> int:\n    return f(a)\n\n\n# ensures: result == g(a)\ndef f(a: int) -> int:\n    return a\n", "g itself uses f"),
                (GAP + "# ensures: result == gap(a, 1)\ndef f(a) -> int:\n    return 0\n", "no declared type"),
                (GAP + "# ensures: result == gap(a, 0)\n# raises AssertionError: a < 0\ndef f(a: int) -> int:\n    return a + 1\n", "AssertionError"),
                (GAP + "# ensures: result == gap(a, 0)\ndef f(a: int) -> int:\n    if a < 0:\n        raise AssertionError()\n    return a\n", "on purpose"),
                (GAP + "# ensures: result == gap(a, 0)\ndef f(a: int, *b: int) -> int:\n    return a\n", "fixed list"),
                (GAP + "import b\n\n\n# ensures: result == gap(a, 0)\ndef f(a: int) -> int:\n    return a\n", "other files")):
            f = check(text, b="x = 1\n")[0]["f"]
            self.assertIn(why, f["reason"])
            self.assertNotIn(f["status"], PROVED, text)

    def test_what_says_little(self):
        got = check("def g(a: int) -> int:\n    return a + 1\n\n\n# ensures: result == g(a)\ndef f(a: int) -> int:\n    return a + 1\n\n\n"
                    "# ensures: result == g(a)\ndef h(a: int) -> int:\n    return g(a)\n")[0]
        self.assertIn("same code", got["f"]["contract_note"])
        self.assertIn("h calls g itself", got["h"]["contract_note"])

    def test_a_caller_does_not_lean_on_it(self):
        text = simple.plan(GAP + '# requires: a > 0 # ensures: result == gap(a, 0)\ndef f(a: int) -> int:\n    """A.\n\n    ensures: result == gap(a, 0)\n    """\n    return a\n',
                           {"f": {"requires": ["a > 0"], "ensures": ["result == gap(a, 0)"]}}, None).text
        again = project.source_specs(text, "python")
        self.assertEqual(again["f"], {"requires": ["a > 0"]})

    def test_the_lock_holds_the_simple_version(self):
        one = GAP + "# ensures: result == gap(a, b)\ndef f(a: int, b: int) -> int:\n    return abs(a - b)\n"
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.py")
            with open(path, "w") as fh:
                fh.write(one)
            record.lock(d, [project.check_file(d, "a.py", fresh=True, backend="traced")])
            now = {f["name"]: f["status"] for f in project.check_file(d, "a.py", fresh=True, backend="traced")["functions"]}
            self.assertEqual(now["f"], "paths_proved")
            with open(path, "w") as fh:
                fh.write(one.replace("        return a - b\n    return b - a", "        return 0\n    return 0").replace("return abs(a - b)", "return 0"))
            now = {f["name"]: f["status"] for f in project.check_file(d, "a.py", fresh=True, backend="traced")["functions"]}
            self.assertEqual(now["f"], "contract_weakened")
        prints = [agent.fingerprints(t, "python")["f"] for t in (one, one.replace("return b - a", "return 0"))]
        self.assertNotEqual(*prints)

    def test_a_difference_on_tuples_is_shown(self):
        text = ("def area(xs: list[tuple[int, int]]) -> int:\n    t = 0\n    for a, b in xs:\n        t += a * b\n    return t\n\n\n"
                "# ensures: result == area(xs)\ndef f(xs: list[tuple[int, int]]) -> int:\n    return sum(a + b for a, b in xs)\n")
        f = check(text)[0]["f"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        self.assertRegex(f["universal"]["failures"][0]["outcome"], "^returns .*; area returns ")

    def test_arrows(self):
        self.assertEqual(simple.called("a > 0 ==> result == gap(a, 0)", {"gap": None}), ["gap"])
        got = check(GAP + "# ensures: a > 0 ==> result == gap(a, 0)\ndef f(a: int) -> int:\n    return a if a >= 0 else 7\n")[0]["f"]
        self.assertEqual(got["status"], "paths_proved")


    def test_a_shared_helper_is_named(self):
        text = ("def h(x: int) -> int:\n    return x + 1\n\n\ndef g(x: int) -> int:\n    return h(x) * 2\n\n\n# ensures: result == g(x)\ndef f(x: int) -> int:\n    return h(x) + %s\n")
        f = check(text % "h(x)")[0]["f"]
        self.assertIn(f["status"], GOOD)
        self.assertIn("both versions use h", f["contract_note"])
        self.assertNotIn("both versions use", check((text % "h(x)").replace("return h(x) * 2", "return 2 * x + 2"))[0]["f"].get("contract_note") or "")

    def test_not_a_number_agrees_with_itself(self):
        text = "def g(x: float) -> float:\n    return x * 1.0\n\n\n# ensures: result == g(x)\ndef f(x: float) -> float:\n    return 1.0 * x%s\n"
        good = check(text % "")[0]["f"]
        self.assertIn(good["status"], GOOD)
        self.assertIn("not-a-number", good["reason"])
        self.assertEqual(check(text % " if x == x else 0.0")[0]["f"]["status"], "counterexample_confirmed")

    def test_a_tolerance(self):
        text = ("def g(xs: list[float]) -> float:\n    t = 0.0\n    for x in xs:\n        t = t + x\n    return t\n\n\n# requires: all(abs(x) <= 100.0 for x in xs)\n"
                "# ensures: abs(result - g(xs)) <= %s\ndef f(xs: list[float]) -> float:\n    return sum(xs) + 0.01\n")
        self.assertIn(check(text % "0.1")[0]["f"]["status"], GOOD)
        self.assertEqual(check(text % "0.001")[0]["f"]["status"], "counterexample_confirmed")


class SecondRound(unittest.TestCase):
    """Inputs that the function accepts are changed a little: random texts are nearly always refused."""

    DURATION = """def seconds(text: str) -> int:
    %s
    total, digits = 0, ""
    for c in text:
        if c.isdigit():
            digits += c
        elif c in "hm" and digits:
            total += int(digits) * (3600 if c == "h" else 60)
            digits = ""
        else:
            raise ValueError("bad")
    if digits or not text:
        raise ValueError("bad")
    return %s
"""

    def ask(self, doc, back, ensures):
        return testing.python(self.DURATION % (doc, back), "seconds", {"ensures": [ensures], "raises": {"raise:ValueError": "1 == 1"}})

    def test_a_fault_behind_a_format(self):
        got = self.ask('"""As in\n\n    >>> seconds("1h30m")\n    5400\n    """', "total if total <= 3600 else 0", "result > 0 or '1' not in text")
        self.assertIsNotNone(got["failure"])
        self.assertEqual(got["failure"]["outcome"], "returns 0")

    def test_no_failure_stays_none(self):
        got = self.ask('"""None."""', "total", "result >= 0")
        self.assertIsNone(got["failure"])
        self.assertGreater(got["ran"], 200)

    def test_an_import_inside_the_function(self):
        text = "def f(s: str) -> int:\n    import re\n    return len(re.findall('[0-9]', s))\n"
        got = testing.python(text, "f", {"ensures": ["result == 0"]})
        self.assertEqual(got["failure"]["clause"], "result == 0")
        self.assertIsNone(testing.python(text, "f", {"ensures": ["result >= 0"]})["failure"])
        for same in ("def f(s: str) -> int:\n    x = re.I\n    import re\n    return x\n", text + "\nre = 3\n", text + "\nimport os as re\n"):
            self.assertEqual(testing.imports_outside(same), same)
        self.assertIn("os", testing.python(text.replace("re", "os", 1).replace("re.findall('[0-9]', s)", "os.listdir(s)"), "f", {"ensures": ["result == 0"]})["skipped"])

    def test_too_large_an_input_is_no_failure(self):
        text = "def f(n: int) -> int:\n    return len('*' * n) if n > 0 else 0\n"
        self.assertIsNone(testing.confirm(text, "python", "f", {"ensures": ["result >= 0"]}, {"n": 2 ** 62}))

    def test_a_tool_that_names_too_large_an_input(self):
        """By both ways in which such an input is run: by the tracer, and by the tester where the tracer cannot read the function."""
        one = "# requires: n >= 0\n# ensures: result == n\ndef f(n: int) -> int:\n    s = [0] * n\n    return len(s)\n"
        for text in (one, one.replace("[0] * n", "list(bytes(n))")):
            def assist(text_, lang, report, chosen, *more):
                for e in report["functions"]:
                    e["status"] = "potential_counterexample"
                    e["backend"] = {"tool": "hypothesis", "method": backends.TESTING, "status": "potential_counterexample", "failures": [{"inputs": {"n": 2 ** 50}, "reason": "fails"}]}
            report = {"functions": [{"name": "f", "status": "tested_no_violation", "reason": "before"}]}
            with mock.patch.object(backends, "assist", assist):
                f = project.hybrid(text, "python", report, "unit.py", {"f": {"requires": ["n >= 0"], "ensures": ["result == n"]}})["functions"][0]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertIn("more memory than there is; that is not counted", f["reason"])
            self.assertNotIn("Also tested by", f["reason"])

    def test_what_a_docstring_gives(self):
        spec = importlib.util.spec_from_file_location("py_test_alone", os.path.join(os.path.dirname(universal.__file__), "sym", "py_test.py"))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        self.assertEqual(m.told_in(">>> f([(1, 2)], k=3)\n>>> print(f([], 1))\n>>> f(x)\nlike \"a b\" or 'c'", "f", {"xs": list[tuple[int, int]], "k": int}, ["xs", "k"]),
                         ([[[(1, 2)], 3], [[], 1]], ["a b", "c"]))


class NamedTop(unittest.TestCase):
    def test_a_function_named_top(self):
        self.assertEqual(check("# ensures: result == a + 1\ndef top(a: int) -> int:\n    b = a + 1\n    return b\n")[0]["top"]["status"], "paths_proved")
        import ast
        for text, want in (("def top(a):\n    global n\n    n = a\n    return n\n", {"n"}), ("def top(a):\n    b = a\n    return b + c\n", {"c"})):
            self.assertEqual(universal.outside_names(ast.parse(text).body[0]) - {"top"}, want)


if __name__ == "__main__":
    unittest.main()
