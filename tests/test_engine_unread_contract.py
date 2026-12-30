"""A contract line is either part of what was checked or named as not read. Found on 28 December 2026 in sessions of a coding
agent, which wrote its contracts into docstrings: `return a` with the promise `result > a` was called proved."""
import os
import shutil
import tempfile
import unittest

from ap.engine import project, unread

PROVED = ("paths_proved", "tool_proved", "model_proved", "bounded_proof")


def check(name, text):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
            fh.write(text)
        r = project.check_file(d, name, fresh=True, backend="traced")
        return {f["name"]: f for f in r["functions"]}, r


class Python(unittest.TestCase):
    WRONG = {
        "blank line": "# ensures: result > a\n\ndef f(a: int) -> int:\n    return a\n",
        "in the body": "def f(a: int) -> int:\n    # ensures: result > a\n    return a\n",
        "behind": "def f(a: int) -> int:\n    return a\n# ensures: result > a\n",
        "behind on the line": "def f(a: int) -> int:  # ensures: result > a\n    return a\n",
        "capital": "# Ensures: result > a\ndef f(a: int) -> int:\n    return a\n",
        "no colon": "# ensures result > a\ndef f(a: int) -> int:\n    return a\n",
        "at": "# @ensures: result > a\ndef f(a: int) -> int:\n    return a\n",
        "post": "# post: result > a\ndef f(a: int) -> int:\n    return a\n",
        "docstring": 'def f(a: int) -> int:\n    """Doc.\n\n    # ensures: result > a\n    """\n    return a\n',
        "docstring, no sign": 'def f(a: int) -> int:\n    """Doc.\n\n    ensures: result > a\n    """\n    return a\n',
        "docstring, one line": 'def f(a: int) -> int:\n    """ensures: result > a"""\n    return a\n',
        "docstring, capital": 'def f(a: int) -> int:\n    """Ensures: result > a"""\n    return a\n',
        "docstring, post": 'def f(a: int) -> int:\n    """Post: result > a"""\n    return a\n',
        "docstring, decorated comment": "def f(a: int) -> int:\n    '''\n    Ensures: result > a\n    '''\n    return a\n",
    }

    def test_no_wrong_promise_is_next_to_proved(self):
        for how, text in self.WRONG.items():
            with self.subTest(how):
                f = check("a.py", text)[0]["f"]
                self.assertNotIn(f["status"], PROVED)
                if f["status"] != "counterexample_confirmed":
                    self.assertEqual(f["status"], "partly_proved")
                    self.assertIn("not read", f["contract_note"])
                    self.assertIn("result > a", f["contract_note"])

    def test_docstrings_are_read(self):
        f = check("a.py", self.WRONG["docstring"])[0]["f"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        f = check("a.py", 'def f(a: int) -> int:\n    """Doc.\n\n    # requires: a >= 0\n    # ensures: result > a\n    # raises ValueError: a > 5\n'
                          '    """\n    if a > 5:\n        raise ValueError("no")\n    return a + 1\n')[0]["f"]
        self.assertEqual(f["status"], "paths_proved")
        self.assertNotIn("contract_note", f)

    def test_prose_is_not_a_contract(self):
        for text in ('def f(a: int) -> int:\n    """Requires: numpy.\n\n    Ensures: nothing special\n    """\n    return a\n',
                     "def f(a: int) -> int:\n    # requires a running server -> see the docs\n    return a\n",
                     "# This ensures that it works\ndef f(a: int) -> int:\n    return a\n",
                     'def f(a: int) -> int:\n    """Returns a.\n\n    Raises:\n        ValueError: if a < 0\n    """\n    return a\n',
                     'def f(a: int) -> str:\n    return "# ensures: result > a"\n'):
            with self.subTest(text):
                f = check("a.py", text)[0]["f"]
                self.assertEqual(f["status"], "paths_proved", f)
                self.assertNotIn("contract_note", f)

    def test_the_right_function_is_named(self):
        fs = check("a.py", "def f(a: int) -> int:\n    return a\n\n\n# ensures: result > a\n\ndef g(a: int) -> int:\n    return a\n")[0]
        self.assertEqual(fs["f"]["status"], "paths_proved")
        self.assertEqual(fs["g"]["status"], "partly_proved")

    def test_a_precondition_that_was_not_read_is_named_next_to_a_failure(self):
        f = check("a.py", "def f(a: int) -> int:\n    # requires: a != 0\n    return 10 // a\n")[0]["f"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        self.assertIn("a != 0", f["contract_note"])

    def test_without_a_contract_nothing_is_said_about_clauses(self):
        f = check("a.py", "def f(a: int) -> int:\n    return a\n")[0]["f"]
        self.assertEqual(f["status"], "paths_proved")
        self.assertIn("there is no ensures clause", f["reason"])

    def test_deleting_several_things_at_once_is_read(self):
        for target in ("(a, b)", "[a, b]", "(xs[0], xs[1])", "((a), (b, a))"):
            fs, r = check("a.py", "def g(xs: list, a: int, b: int):\n    del %s\n\n\ndef f(a: int) -> int:\n    return a\n" % target)
            self.assertNotIn("error", r)
            self.assertEqual(fs["f"]["status"], "paths_proved")

    def test_powers_of_numbers(self):
        f = check("a.py", "# requires: 0 <= a and a < 10 ** 6\n# ensures: result <= 10**6\ndef f(a: int) -> int:\n    return a + 1\n")[0]["f"]
        self.assertEqual(f["status"], "paths_proved")
        f = check("a.py", "# requires: 0 <= a and a <= 10 ** 6\n# ensures: result <= 10**6\ndef f(a: int) -> int:\n    return a + 1\n")[0]["f"]
        self.assertEqual(f["status"], "counterexample_confirmed")


class Others(unittest.TestCase):
    def wrong(self, name, inside, needs):
        if not shutil.which(needs):
            self.skipTest("%s is not installed" % needs)
        f = list(check(name, inside)[0].values())[0]
        self.assertNotIn(f["status"], PROVED)
        self.assertIn("not read", f["contract_note"])

    def test_c(self):
        self.wrong("a.c", "int f(int a) {\n    // ensures: result > a\n    return a;\n}\n", "clang")

    def test_java(self):
        self.wrong("A.java", "public class A {\n    public static int f(int a) {\n        // ensures: result > a\n        return a;\n    }\n}\n", "javac")

    def test_rust(self):
        self.wrong("a.rs", "// ensures: result > a\n\npub fn f(a: i32) -> i32 {\n    a\n}\n", "rustc")


class Tested(unittest.TestCase):
    """Forms that agents write every day and that were not even tested."""

    def test_forms(self):
        for text in ('from typing import Sequence, TypeVar\nT = TypeVar("T")\n# ensures: result == len(xs) + 1\ndef f(xs: Sequence[T], k: int) -> int:\n    return len(xs)\n',
                     'from collections.abc import Mapping\n# ensures: result < 1\ndef f(m: Mapping[str, int]) -> int:\n    return len(m)\n',
                     'def f(s: str) -> int:\n    if not isinstance(s, str):\n        raise ValueError(type(s).__name__)\n    return 1 // len(s)\n',
                     'from typing import Sequence, Union\n# ensures: result > 0\ndef f(p: Union[int, Sequence]) -> int:\n    return p if isinstance(p, int) else len(p)\n'):
            with self.subTest(text):
                self.assertEqual(check("a.py", text)[0]["f"]["status"], "counterexample_confirmed")

    def test_keyword_only_parameters_are_given_by_name(self):
        """They were passed by position, and Python's own TypeError was reported as a failure of the function."""
        text = ("import re\n\n\ndef slug(text: str, *, sep: str = '-') -> str:\n    return re.sub('[^a-z]+', sep, text.lower()).strip(sep)\n\n\n"
                "def f(a: int, *, k: int) -> int:\n    return a + k\n\n\n# ensures: result != 5\ndef g(*, k: int = 1) -> int:\n    return k\n\n\n"
                "class K:\n    def m(self, a: int, *, k: int = 2) -> int:\n        return a // k\n")
        fs = check("a.py", text)[0]
        self.assertEqual((fs["slug"]["status"], fs["f"]["status"]), ("tested_no_violation", "paths_proved"))
        self.assertEqual(fs["g"]["universal"]["failures"][0]["inputs"], {"k": 5})
        self.assertEqual(fs["K.m"]["universal"]["failures"][0]["outcome"].split(":")[0], "ZeroDivisionError")

    def test_a_name_that_two_imports_share(self):
        f = check("a.py", "import urllib.parse\nimport urllib.request\n\n\ndef f(part: str) -> str:\n    return urllib.parse.quote(urllib.request.url2pathname(part))\n")[0]["f"]
        self.assertNotEqual(f["status"], "counterexample_confirmed")
        f = check("a.py", "import urllib.parse\n\n\ndef f(part: str) -> str:\n    return urllib.request.url2pathname(part)\n")[0]["f"]
        self.assertNotEqual(f["status"], "counterexample_confirmed")      # works where another file has imported it
        f = check("a.py", "import urllib.parse\n\n\ndef f(part: str) -> str:\n    return urllib.parse.quote(part)\n")[0]["f"]
        self.assertIn(f["status"], ("tested_no_violation", "bounded_no_violation"))

    def test_classes_enums_and_dates(self):
        text = ("import datetime\nfrom dataclasses import dataclass\nfrom enum import Enum\n\n\nclass S(Enum):\n    A = 'a'\n    B = 'b'\n\n\n"
                "@dataclass\nclass Item:\n    price: float\n    qty: int = 1\n\n    def each(self, n: int) -> float:\n        return self.price / self.qty\n\n\n"
                "def total(xs: list[Item]) -> float:\n    return sum(x.price * x.qty for x in xs) / len(xs)\n\n\n"
                "# ensures: result == 1\ndef pick(s: S) -> int:\n    return 1 if s is S.A else 2\n\n\n"
                "# ensures: result >= 0\ndef days(a: datetime.date, b: datetime.date) -> int:\n    return (a - b).days\n\n\n"
                "def now(a: datetime.date) -> int:\n    return (datetime.date.today() - a).days\n")
        fs = check("a.py", text)[0]
        for name in ("Item.each", "total", "pick", "days"):
            self.assertEqual(fs[name]["status"], "counterexample_confirmed", fs[name])
        self.assertEqual(fs["now"]["status"], "unsupported")        # reads the clock

    def test_an_empty_dict_is_shown_as_one(self):
        f = check("a.py", "def f(user: dict[str, str]) -> str:\n    return user['first'][0]\n")[0]["f"]
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"user": {}})

    def test_an_astronomic_size_is_not_a_failure(self):
        f = check("a.py", "def f(width: int, text: str) -> str:\n    return text.strip() + '*' * width\n")[0]["f"]
        self.assertNotEqual(f["status"], "counterexample_confirmed", f)


class Implies(unittest.TestCase):
    def test_the_word_between_two_conditions(self):
        from ap.engine.project import said
        self.assertEqual(said("len(t) <= n implies result == t"), "len(t) <= n ==> result == t")
        for same in ("implies(a, b)", "a and implies (b, c)", "not implies (b, c)", "result == 'a implies b'"):
            self.assertEqual(said(same), same)

    def test_it_is_checked(self):
        for body, good in (("t if len(t) <= n else t[:n]", True), ("t[:n - 1] if n > 0 else t", False)):
            text = "# requires: n >= 0\n# ensures: len(t) <= n implies result == t\ndef cut(t: str, n: int) -> str:\n    return %s\n" % body
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, "a.py"), "w") as fh:
                    fh.write(text)
                got = project.check_file(d, "a.py", fresh=True, backend="traced")["functions"][0]
            self.assertEqual(got["status"], "paths_proved" if good else "counterexample_confirmed", got)


class Members(unittest.TestCase):
    """`x in (1, 2)` is written out, in every place where that is what it says and in no other."""

    def test_what_is_written_out(self):
        for clause, want in (
                ("result in (-1, 0, 1)", "(result == -1 or result == 0 or result == 1)"),
                ("result not in {2, 3}", "not (result == 2 or result == 3)"),
                ("x > 0 ==> result in [lo, hi]", "x > 0 ==> (result == lo or result == hi)"),
                ("not result in (1, 2) and x == 1", "not (result == 1 or result == 2) and x == 1"),
                ("result.kind in ('a', 'b')", "(result.kind == 'a' or result.kind == 'b')"),
                ("all(xs[k] in (0, 1) for k in range(len(xs)))", "all((xs[k] == 0 or xs[k] == 1) for k in range(len(xs)))"), ("len(xs) in (1, 2)", "(len(xs) == 1 or len(xs) == 2)"),
                ("all((xs[k] in (0, 1)) for k in range(3))", "all(((xs[k] == 0 or xs[k] == 1)) for k in range(3))"),
                ("all(k > 0 for k in (1, 2))", None), ("result + 1 in (1, 2)", None), ("result == x in (1, 2)", None), ("x in (1, 2) == True", None),
                ("result in xs", None), ("result in (3)", None), ("result in (f(x), 2)", None), ("s == 'or x in (1, 2)'", None), ("x in (1, 2) + ys", None),
                ("-x in (1, 2)", None), ("a.b(x) in (1, 2)", None)):
            self.assertEqual(project.said(clause), want or clause)

    def test_the_answer_is_right_in_each_language(self):
        files = {"a.py": "# ensures: result in (%s)\ndef sign(x: int) -> int:\n    return (x > 0) - (x < 0)\n",
                 "a.c": "// ensures: result in (%s)\nint sign(int x) { return x > 0 ? 1 : x < 0 ? -1 : 0; }\n",
                 "a.ts": "// ensures: result in (%s)\nexport function sign(x: number): number { return x > 0 ? 1 : x < 0 ? -1 : 0; }\n"}
        for name, text in files.items():
            for values, good in (("-1, 0, 1", ("paths_proved", "tool_proved", "tested_no_violation")), ("0, 1", ("counterexample_confirmed",))):
                with tempfile.TemporaryDirectory() as d:
                    with open(os.path.join(d, name), "w") as fh:
                        fh.write(text % values)
                    self.assertIn(project.check_file(d, name, fresh=True)["functions"][0]["status"], good, (name, values))


class NotNull(unittest.TestCase):
    """A pointer parameter is never null in a check of a C function: `p != NULL` in requires is met, and nothing else is dropped."""
    HEAD = "int f(const char *in, int n, struct s *r, int a[], int k) {}"

    def test_what_is_met(self):
        for clause, left in (("in != NULL", []), ("NULL != r", []), ("n == 0 || in != NULL", []), ("(n == 0 || r != NULL) && n > 0", ["n > 0"]),
                             ("r != NULL && a != NULL && n > 0", ["n > 0"]), ("in != NULL and n < 5", ["n < 5"])):
            self.assertEqual(project.not_null(self.HEAD, "f", {"requires": [clause]})["requires"], left, clause)

    def test_what_is_left(self):
        for clause in ("k != 0", "n > 0 || in != NULL && k > 0", "!(in != NULL)", "in == NULL", "in != NULL ==> n > 0", "g != NULL", "not in != NULL", "r->p != NULL",
                       "n > 0 && k > 0", "n == 0 || k != 0"):
            self.assertEqual(project.not_null(self.HEAD, "f", {"requires": [clause]})["requires"], [clause], clause)
        self.assertEqual(project.not_null(self.HEAD, "f", {"ensures": ["in != NULL"], "requires": []})["ensures"], ["in != NULL"])

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_a_check_with_it(self):
        text = """#include <stddef.h>
// requires: p != NULL && len(p) >= 1
// ensures: result == p[0]%s
int head(const int *p) { return p[0]; }
"""
        for more, want in (("", ("paths_proved", "tool_proved")), (" + 1", ("counterexample_confirmed",))):
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, "a.c"), "w") as fh:
                    fh.write(text % more)
                report = project.check_file(d, "a.c", fresh=True)
            self.assertIn(report["functions"][0]["status"], want, report)
            self.assertIn("p != NULL", report["specs"]["head"]["requires"][0])      # shown and locked as written


class SeveralOnOneLine(unittest.TestCase):
    """`# requires: n >= 1 # ensures: result == 5` was read as its first half, and the function was called proved."""

    def spec(self, text, lang):
        read = set()
        return project.source_specs(text, lang, read), read

    def test_pieces(self):
        for line, n in (("# requires: a # ensures: b", 2), ("# requires: a# ensures: b", 2), ("// requires: a // ensures: b // raises E: c", 3),
                        ("/* requires: a */ /* ensures: b */", 2), ("# ensures: result != '# ensures: x'", 1), ("# write it as # ensures: x > 0", 1),
                        ("# requires: a  # the caller checks", 1), ("# ensures: result == n % 3", 1), ("# ensures: a // b == 1", 1),
                        ("# ensures: result == 'it\\'s' # ensures: b", 2), ("-- requires: a -- ensures: b", 2), ("# requires: a # the caller's and the user's job # ensures: b", 2), ("% requires: a % ensures: b", 2)):
            self.assertEqual(len(unread.pieces(line)), n, line)

    def test_every_clause_is_read(self):
        want = {"requires": ["n >= 1"], "ensures": ["result == 5"]}
        self.assertEqual(self.spec("# requires: n >= 1 # ensures: result == 5\ndef f(n: int) -> int:\n    return n\n", "python"), ({"f": want}, {1}))
        self.assertEqual(self.spec("// requires: n >= 1 // ensures: result == 5\nint f(int n) {\n    return n;\n}\n", "c"), ({"f": want}, {1}))
        got, _ = self.spec('def f(n: int) -> int:\n    """A.\n\n    requires: n >= 1 # ensures: result == 5\n    """\n    return n\n', "python")
        self.assertEqual(got, {"f": want})
        got, _ = self.spec("# ensures: result >= 1 # ensures: result == n\n# ensures: result != 0\ndef f(n: int) -> int:\n    return n\n", "python")
        self.assertEqual(got["f"]["ensures"], ["result >= 1", "result == n", "result != 0"])

    def test_a_wrong_second_clause_is_found(self):
        r = project.traced_report("# requires: n >= 1 # ensures: result == 5\ndef f(n: int) -> int:\n    return n\n", "python",
                                  self.spec("# requires: n >= 1 # ensures: result == 5\ndef f(n: int) -> int:\n    return n\n", "python")[0], 4000)
        self.assertEqual(r["functions"][0]["status"], "counterexample_confirmed")

    def test_a_part_that_is_not_understood(self):
        spec, read = self.spec("# requires: n >= 1 # Ensures: the best answer\ndef f(n: int) -> int:\n    return n\n", "python")
        self.assertEqual((spec["f"], read), ({"requires": ["n >= 1"]}, set()))


if __name__ == "__main__":
    unittest.main()
