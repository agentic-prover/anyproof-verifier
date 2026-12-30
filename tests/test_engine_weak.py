"""A contract that a constant function meets as well is pointed out, beside a verdict that stays what it was."""
import io
import os
import tempfile
import unittest

from ap.engine import agent, api, project, weak      # noqa: F401  (api registers the languages)

PYTHON = '''# requires: n >= 0
# ensures: result == 0 or result == n % 7
def loose(n: int) -> int:
    return n % 7


# ensures: result == (a if a >= 0 else -a)
def tight(a: int) -> int:
    return a if a >= 0 else -a


# ensures: implies(result, a > b)
def half(a: int, b: int) -> bool:
    """A sentence."""
    return a > b


# ensures: result == 0
def none(a: int) -> int:
    return 0


# ensures: result >= 0
def wrong(a: int) -> int:
    return a


def silent(a: int) -> int:
    return a
'''


def report(text, lang):
    return project.traced_report(text, lang, project.source_specs(text, lang), 4000)


class Weak(unittest.TestCase):
    def test_python(self):
        got = {f["name"]: f for f in report(PYTHON, "python")["functions"]}
        said = {n: (f["universal"].get("weak_contract") or "").split("always returns ")[-1] for n, f in got.items()}
        self.assertEqual(said, {"loose": "0 meets it too", "half": "False meets it too", "tight": "", "none": "", "wrong": "", "silent": ""})
        self.assertEqual([got[n]["status"] for n in ("loose", "half", "tight", "none")], ["paths_proved"] * 4)
        self.assertEqual(got["wrong"]["status"], "counterexample_confirmed")

    def test_the_other_traced_languages(self):
        for lang, text in (("c", "// ensures: result == 0 || result == x / 2\nint f(int x) {\n    return x / 2;\n}\n"
                                 "// ensures: result == x / 2\nint g(int x) {\n    return x / 2;\n}\n"),
                           ("rust", "// ensures: result == 0 || result == x / 2\nfn f(x: i32) -> i32 {\n    x / 2\n}\n"
                                    "// ensures: result == x / 2\nfn g(x: i32) -> i32 {\n    x / 2\n}\n"),
                           ("java", "class A {\n// ensures: result == 0 || result == x / 2\nstatic int f(int x) {\n    return x / 2;\n}\n"
                                    "// ensures: result == x / 2\nstatic int g(int x) {\n    return x / 2;\n}\n}\n")):
            said = [weak.stubs(text, lang, n, None) for n in "fg"]
            self.assertEqual([[w for w, _ in x] for x in said], [["0"], ["0"]], lang)
            self.assertEqual(said[0][0][1].count("x / 2;" if lang != "rust" else "    x / 2\n"), 1, lang)
            got = [bool(f["universal"].get("weak_contract")) for f in report(text, lang)["functions"] if f["status"] == "paths_proved"]
            self.assertIn(got, ([True, False], []), lang)       # [] where the compiler of the language is not installed

    def test_what_has_no_plain_constant(self):
        self.assertEqual(weak.stubs("char *f(int x) {\n    return 0;\n}\n", "c", "f", 1), [])
        self.assertEqual(weak.stubs("def f(x: int): return x\n", "python", "f", 1), [])
        self.assertEqual(weak.stubs("def f(x: int) -> dict:\n    return {}\n", "python", "f", 1), [])

    def test_it_is_shown(self):
        r = dict(report(PYTHON, "python"), path="a.py")
        out = io.StringIO()
        project.render(r, out=out)
        self.assertIn("loose: the contract says little: a function that always returns 0 meets it too", out.getvalue())
        self.assertTrue(any(f.get("traced_execution", {}).get("weak_contract") for f in agent.compact(r)["functions"]))

    def test_a_function_cut_out_of_a_file_on_disk(self):
        # the cut reads the file: the constant must take the place of the body afterwards, or the real function is asked twice
        text = ("#include <stdint.h>\n#include <stdbool.h>\n"
                "// requires: n >= 1 && n <= 1000\n// ensures: result == n - 1\nint64_t full(int64_t n) {\n    return n - 1;\n}\n"
                "// requires: n >= 1 && n <= 1000\n// ensures: result == 0 || result == n - 1\nint64_t loose(int64_t n) {\n    return n - 1;\n}\n")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write(text)
            got = {f["name"]: f for f in project.traced_report(text, "c", project.source_specs(text, "c"), 4000, path=path)["functions"]}
        if got["full"]["status"] != "paths_proved":
            self.skipTest("no C compiler that reads this file")
        self.assertNotIn("weak_contract", got["full"]["universal"])
        self.assertIn("always returns 0", got["loose"]["universal"]["weak_contract"])


if __name__ == "__main__":
    unittest.main()
