"""A clause that has no value on some accepted input (an index outside its list, a missing key, a
zero divisor) is never reported as proved: the solver's own terms are total, the clause is not."""
import shutil
import tempfile
import unittest
from pathlib import Path

from ap.engine import project


def results(name, text):
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / name).write_text(text)
        report = project.check_file(d, name, backend="traced")
        return {f["name"]: f for f in report["functions"]}


PY = '''
# %s
def %s(%s) -> %s:
    return %s
'''

NO_VALUE = [
    ("ensures: a[5] == a[5]", "index", "a: list[int]", "int", "0"),
    ("ensures: a[-1] == a[-1]", "negative", "a: list[int]", "int", "0"),
    ("ensures: a // b == a // b", "divisor", "a: int, b: int", "int", "0"),
    ("ensures: a % b == a % b", "modulus", "a: int, b: int", "int", "0"),
    ("ensures: forall(k, 0, len(a) + 1, a[k] == a[k])", "beyond", "a: list[int]", "int", "0"),
    ("ensures: all(a[k] == a[k] for k in range(9))", "every", "a: list[int]", "int", "0"),
    ("ensures: result[2] == result[2]", "pair", "a: int", "tuple[int, int]", "a, a"),
    ("ensures: s[3] == s[3]", "text", "s: str", "int", "0"),
    ('ensures: d["k"] == d["k"]', "key", "d: dict[str, int]", "int", "0"),
    ("ensures: not (a[0] == 1) or a[0] == 1", "excluded_middle", "a: list[int]", "int", "0"),
    ("ensures: sum(a[k] for k in range(9)) == sum(a[k] for k in range(9))", "prefix", "a: list[int]", "int", "0"),
]
HAS_VALUE = [
    ("ensures: len(a) > 5 ==> a[5] == a[5]", "guarded", "a: list[int]", "int", "0"),
    ("ensures: len(a) <= 5 or a[5] == a[5]", "or_before", "a: list[int]", "int", "0"),
    ("ensures: a[5] == a[5] or len(a) <= 5", "or_after", "a: list[int]", "int", "0"),
    ("requires: b != 0\n# ensures: a // b == a // b", "divisor", "a: int, b: int", "int", "0"),
    ("requires: len(a) > 5\n# ensures: a[5] == a[5]", "required", "a: list[int]", "int", "0"),
    ("ensures: all(a[k] == a[k] for k in range(len(a)))", "every", "a: list[int]", "int", "0"),
    ("ensures: all(s[k] == s[k] for k in range(len(s)))", "characters", "s: str", "int", "0"),
    ("ensures: result[1] == a", "pair", "a: int", "tuple[int, int]", "a, a"),
    ('ensures: "k" in d ==> d["k"] == d["k"]', "key", "d: dict[str, int]", "int", "0"),
    ("requires: a[3] == 1\n# ensures: result == 1", "requires_has_it", "a: list[int]", "int", "a[3]"),
]


class Python(unittest.TestCase):
    def test_no_value_is_not_proved(self):
        found = results("a.py", "".join(PY % c for c in NO_VALUE))
        for c in NO_VALUE:
            f = found[c[1]]
            self.assertEqual(f["status"], "invalid_specification", (c[0], f.get("reason")))
            self.assertIn("has no value on some accepted inputs", f["reason"])

    def test_guarded_clauses_are_still_proved(self):
        found = results("a.py", "".join(PY % c for c in HAS_VALUE))
        for c in HAS_VALUE:
            self.assertEqual(found[c[1]]["status"], "paths_proved", (c[0], found[c[1]].get("reason")))


class Raises(unittest.TestCase):
    def test_an_exception_is_not_allowed_by_a_condition_without_a_value(self):
        body = "def f(a: list[int]) -> int:\n    if len(a) < 3:\n        raise ValueError('short')\n    return 0\n"
        bad = results("a.py", "# raises ValueError: a[5] == a[5]\n" + body)["f"]
        self.assertNotEqual(bad["status"], "paths_proved", bad.get("reason"))
        good = results("a.py", "# raises ValueError: len(a) < 3\n" + body)["f"]
        self.assertEqual(good["status"], "paths_proved", good.get("reason"))


class Elsewhere(unittest.TestCase):
    CASES = [("cc", "a.c", "// ensures: a[5] == a[5]\nint ill(const int *a, int n) { return 0; }\n"
                           "// ensures: len(a) > 5 ==> a[5] == a[5]\nint fine(const int *a, int n) { return 0; }\n"),
             ("javac", "A.java", "public class A {\n    // ensures: a[5] == a[5]\n"
                                 "    public static int ill(int[] a) { return 0; }\n"
                                 "    // ensures: len(a) > 5 ==> a[5] == a[5]\n"
                                 "    public static int fine(int[] a) { return 0; }\n}\n"),
             ("rustc", "a.rs", "// ensures: a[5] == a[5]\npub fn ill(a: &[i32]) -> i32 { 0 }\n"
                               "// ensures: len(a) > 5 ==> a[5] == a[5]\npub fn fine(a: &[i32]) -> i32 { 0 }\n")]

    def test_c_java_rust(self):
        ran = 0
        for tool, name, text in self.CASES:
            if not shutil.which(tool):
                continue
            ran += 1
            found = results(name, text)
            self.assertEqual(found["ill"]["status"], "invalid_specification", (name, found["ill"].get("reason")))
            self.assertEqual(found["fine"]["status"], "paths_proved", (name, found["fine"].get("reason")))
        if not ran:
            self.skipTest("no compiler")


if __name__ == "__main__":
    unittest.main()
