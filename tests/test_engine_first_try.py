"""What somebody sees who tries AnyProof on ordinary code: types that are not written down, short answers, what to install next."""
import io
import os
import unittest
from unittest import mock

from ap.engine import guess, methods, project

SHOP = '''def average(prices):
    return sum(prices) / len(prices)


def clamp(x, low=0, high=100):
    return max(low, min(x, high))


def total(items):
    t = 0
    for it in items:
        t += it["price"] * it["qty"]
    return t
'''


def types(code, name="f"):
    return guess.python(code, name)[1]


class Guesses(unittest.TestCase):
    def test_from_the_uses(self):
        self.assertEqual(types("def f(a): return a.lower()"), {"a": "str"})
        self.assertEqual(types("def f(a, n=2): return sum(a) + n"), {"a": "list[int]", "n": "int"})
        self.assertEqual(types("def f(a):\n    for w in a:\n        if w.isdigit(): return w\n    a.append('')"), {"a": "list[str]"})
        self.assertEqual(types("def f(a, r=0.5): return a * r"), {"a": "int", "r": "float"})
        self.assertEqual(types("def f(d):\n    return [k for k in d.keys()]"), {"d": "dict[str, int]"})

    def test_no_guess_where_the_uses_leave_it_open(self):
        for code in ("def f(a): return a", "def f(a): return len(a)", "def f(a): return a['x']", "def f(a): return g(a)",
                     "def f(a): return a.size", "def f(a): return a.lower() + str(a - 1)", "def f(*a): return a",
                     "def f(a): return isinstance(a, str)", "def f(a, b): return a[0] == b[0]"):
            with self.assertRaises(guess.NoGuess, msg=code):
                types(code)

    def test_the_lines_stay_where_they_are(self):
        code = "def f(é, b: int,\n      c=1):\n    return é - b - c\n"
        typed, _ = guess.python(code, "f")
        self.assertEqual(typed, "def f(é: int, b: int,\n      c: int=1):\n    return é - b - c\n")


class Results(unittest.TestCase):
    def of(self, code):
        got = project.traced_report(code, "python", {}, 2000)["functions"]
        return {f["name"]: f for f in got}

    def test_a_guess_is_never_a_proof_and_always_named(self):
        got = self.of(SHOP)
        self.assertEqual(got["average"]["status"], "guessed_failure")
        self.assertIn("ZeroDivisionError", got["average"]["universal"]["failures"][0]["outcome"])
        self.assertEqual(got["clamp"]["status"], "tested_no_violation")
        for name in ("average", "clamp"):
            self.assertIn("guessed", got[name]["reason"])
        self.assertEqual(got["total"]["status"], "unsupported")
        self.assertIn("add type hints", got["total"]["reason"])

    def test_a_wrong_guess_is_no_failure(self):
        """Values of the wrong type raise TypeError or AttributeError: that says something about the guess, not the function."""
        got = self.of("def f(a):\n    b = a\n    return b.year + (a - 1 > 0)\n")["f"]
        self.assertEqual(got["status"], "unsupported", got)

    def test_exit_code(self):
        report = {"path": "a.py", "functions": [{"name": "f", "status": "guessed_failure"}]}
        self.assertEqual(project.exit_code([report]), 0)
        self.assertEqual(project.exit_code([report], strict=True), 2)

    def test_the_agent_is_told(self):
        from ap.engine import agent
        report = dict(project.traced_report(SHOP, "python", {}, 2000), path="shop.py")
        self.assertIn("guessed prices: list[int]", "\n".join(agent.brief(report)))


class Words(unittest.TestCase):
    def shown(self, functions, verbose=False):
        out = io.StringIO()
        project.render({"path": "a.c", "functions": functions}, verbose, out)
        return out.getvalue()

    def test_a_proof_for_calls_that_return_says_so(self):
        said = self.shown([{"name": "f", "status": "tool_proved", "backend": {"tool": "key"}},
                           {"name": "g", "status": "tool_proved", "backend": {"tool": "key", "terminates": True}}])
        self.assertIn("if it returns: f [key]", said)
        self.assertIn("proved by an installed verifier: g [key]", said)

    def test_short_and_long(self):
        f = {"name": "f", "line": 1, "status": "tested_no_violation", "reason": "It ran 1.5 s. This is a test."}
        self.assertNotIn("This is a test", self.shown([f]))
        self.assertIn("It ran 1.5 s", self.shown([f]))
        self.assertIn("This is a test", self.shown([f], True))

    def test_plain_words(self):
        f = {"name": "f", "line": 1, "status": "counterexample_confirmed", "universal": {"status": "counterexample_confirmed", "failures": [
            {"inputs": {"a": [], "n": 0}, "outcome": "ub:out-of-bounds", "evidence": "run"}]}}
        self.assertIn("with a=[], n=0: reads or writes outside the array", self.shown([f]))


class WhatToInstall(unittest.TestCase):
    def test_only_what_is_missing(self):
        with mock.patch("ap.engine.backends.find_tool", return_value=None):
            self.assertIn("cbmc", methods.suggest("c"))
            self.assertIsNone(methods.suggest("python"))
        with mock.patch("ap.engine.backends.find_tool", return_value="/bin/x"):
            self.assertIsNone(methods.suggest("c"))

    def test_only_tools_that_are_used(self):
        """What is recommended for a language has to be a tool AnyProof runs for it, or what its own tester needs."""
        from ap.engine import backends, langtest
        backends._plugins()
        names = {"cargo-kani": "kani"}
        for langs, program, *_ in methods.FIRST:
            for lang in langs:
                self.assertTrue(any(b.name == names.get(program, program) and b.adapter and lang in b.langs for b in backends.REGISTRY)
                                or program in langtest.LANGUAGES[lang].needs, (lang, program))

    def test_the_readme_names_the_own_tester_only_where_it_runs(self):
        backends_ = {"C#": "csharp", "F#": "fsharp", "C++": "cpp", "Lean 4": "lean", "Objective-C": "objc", "WebAssembly": "wasm"}
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "README.md"), encoding="utf-8") as fh:
            rows = [r.strip("| \n").split(" | ") for r in fh if r.count(" | ") == 3]
        said = {backends_.get(r[0], r[0].lower()) for r in rows if "own tester" in r[3]}
        self.assertGreater(len(said), 4)
        self.assertTrue(all(map(methods.own_tester, said)), [x for x in said if not methods.own_tester(x)])
        for lang in ("c", "dafny", "lean", "solidity"):
            self.assertFalse(methods.own_tester(lang), lang)

    def test_the_short_list(self):
        said = methods.short(methods.catalogue("python"))
        self.assertIn("own method", said)
        self.assertLess(len(said.split("\n")), 8)


if __name__ == "__main__":
    unittest.main()
