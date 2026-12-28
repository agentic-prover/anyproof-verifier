"""Clauses as people write them in C, Java and Rust: all/any over a range, the language's own `/` and `%`, and
parameters whose names are words of Python."""
import os
import shutil
import tempfile
import unittest

from ap.engine import langtest, project, universal

LITERAL = universal.LITERAL
HEAD = {"c": "int %s(int from, int d) { return %s; }", "java": "  static int %s(int from, int d) { return %s; }", "rust": "fn %s(from: i32, d: i32) -> i32 { %s }"}
FILE = {"c": "a.c", "java": "A.java", "rust": "a.rs"}
NEEDS = {"c": "clang", "java": "javac", "rust": "rustc"}
# (contract, code, whether it holds)
CASES = [
    ("result == from / 2", "from / 2", True), ("result == from // 2", "from / 2", False), ("result == from % 4", "from % 4", True),
    ("result >= 0", "from % 4", False), ("from % 4 >= 0", "from % 4", False), ("result == from - from / 4 * 4", "from % 4", True),
    ("from >= 0 && result == from // 2 || from < 0", "from / 2", True), ("result == from / -3", "from / -3", True),
    ("from != -7 || result == -4", "from / 2", False), ("from != -7 || result == -3", "from / 2", True),
    ("from < 0 || from % 3 == from - 3 * (from // 3)", "0", True), ("from % 3 == from - 3 * (from // 3)", "0", False),
]
ARRAYS = {
    "c": ("// requires: 0 <= n && n <= len(a)\n// ensures: %s\nint f(const int *a, int n, int lambda) {\n  int k = 0;\n  // invariant: 0 <= k && k <= n && all(a[i] != lambda for i in range(0, k))\n"
          "  while (k < n) { if (a[k] == lambda) return %s; k++; }\n  return -1;\n}\n"),
    "java": ("class A {\n  // ensures: %s\n  static int f(int[] a, int lambda) {\n    int k = 0; int n = a.length;\n    // invariant: 0 <= k && k <= n && n == a.length && all(a[i] != lambda for i in range(0, k))\n"
             "    while (k < n) { if (a[k] == lambda) return %s; k++; }\n    return -1;\n  }\n}\n"),
    "rust": ("// ensures: %s\nfn f(a: &[i32], lambda: i32) -> usize {\n  let mut k: usize = 0;\n  // invariant: k <= a.len() && all(a[i] != lambda for i in range(0, k))\n"
             "  while k < a.len() { if a[k] == lambda { return %s; } k += 1; }\n  a.len()\n}\n"),
}
GOOD = ("paths_proved", "tool_proved")


def results(lang, text, backend="traced"):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, FILE[lang]), "w") as fh:
            fh.write(text)
        return {f["name"]: f for f in project.check_file(d, FILE[lang], backend=backend, fresh=True)["functions"]}


class Forms(unittest.TestCase):
    def test_text(self):
        for given, want in {
                "total / count + 1 > 0": "tdiv(total, count) + 1 > 0", "a // 2 == b": "a // 2 == b", "x == '/'": "x == '/'",
                "all(a[i] > 0 for i in range(n))": "forall(i, 0, n, a[i] > 0)",
                "any(a[i] == k for i in range(1, n) if i % 2 == 0)": "exists(i, 1, n, rem(i, 2) == 0 and a[i] == k)",
                "all(a[i] == k for i in range(1, n) if i > 2)": "forall(i, 1, n, implies(i > 2, a[i] == k))",
                "n > 0 ==> r == n / 2": "n > 0 ==> r == tdiv(n, 2)"}.items():
            self.assertEqual(want, universal.c_ops(given))
            self.assertEqual(want, universal.c_ops(want), "read twice, a clause says the same")

    def test_names_that_are_words_of_python(self):
        import ast
        for given, want in {
                "in[0] > 0 && len(in) == n": ["in", "len", "n"], "is >= 0 && from != is": ["from", "is"], "!is || result == in": ["in", "is", "result"],
                "all(in[k] == is for k in range(0, n))": ["all", "in", "is", "k", "n", "range"] , "result in (in, is)": ["in", "is", "result"],
                "x not in (1, 2) && in > x": ["in", "x"]}.items():
            tree = ast.parse(universal.c_operators(given) and universal.names(universal.c_operators(given)).strip(), mode="eval")
            self.assertEqual(sorted(want), sorted({n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}), given)
            self.assertEqual(universal.c_ops(given), universal.c_ops(universal.c_ops(given)))

    def test_literals_are_part_of_the_claim(self):
        for t in ('result != "from"', "s[0] == 'in' or x == 'is / 2 % from'", 'result == "a from b" and from > 0'):
            self.assertEqual(LITERAL.findall(t), LITERAL.findall(universal.c_ops(t)), t)
        import ast
        self.assertEqual("from", ast.literal_eval(universal.c_ops('result == "from" && n % 2 == 0').split("==")[1].split("and")[0].strip()))

    def test_forms_that_are_left_alone(self):
        for t in ("all(x > 0 for x in a)", "all(a[i][j] > 0 for i in range(n) for j in range(m))", "all(a[i] > 0 for i in range(0, n, 2))"):
            self.assertNotIn("forall", universal.c_ops(t))

    def test_other_languages_keep_rounding_down(self):
        self.assertEqual("a % 2 == 0", universal.c_operators("a % 2 == 0"))
        self.assertEqual({"c", "cpp", "java", "rust"}, set(langtest.LIKE_C))

    def test_division_and_names(self):
        for lang in HEAD:
            if not shutil.which(NEEDS[lang]):
                continue
            rows = ["// ensures: %s\n%s" % (c, HEAD[lang] % ("f%d" % k, code)) for k, (c, code, _) in enumerate(CASES)]
            text = "\n".join(rows) + "\n"
            got = results(lang, "class A {\n%s}\n" % text if lang == "java" else text)
            for k, (c, code, holds) in enumerate(CASES):
                with self.subTest("%s: %s of %s" % (lang, c, code)):
                    r = got["f%d" % k]
                    (self.assertIn if holds else self.assertNotIn)(r["status"], GOOD, r)
                    if not holds:
                        self.assertEqual("counterexample_confirmed", r["status"], r)

    def test_ranges_over_arrays(self):
        size = {"c": "n", "java": "a.length", "rust": "a.len()"}
        for lang, text in ARRAYS.items():
            if not shutil.which(NEEDS[lang]):
                continue
            none = "a.len()" if lang == "rust" else "-1"
            true = "result != NONE || all(a[i] != lambda for i in range(0, %s))" % size[lang]
            false = "result == NONE || all(a[i] != lambda for i in range(0, %s))" % size[lang]
            for clause, code, holds in ((true, "k", True), (false, "k", False), ("result != NONE || any(a[i] == lambda for i in range(0, %s))" % size[lang], "k", False)):
                with self.subTest("%s: %s" % (lang, clause)):
                    r = results(lang, text % (clause.replace("NONE", none), code))["f"]
                    (self.assertIn if holds else self.assertNotIn)(r["status"], GOOD, r)


@unittest.skipUnless(shutil.which("clang"), "clang is not installed")
class LengthNotStated(unittest.TestCase):
    TEXT = ("// ensures: result == a[0] - a[1]\nint pair(const int *a) { return a[0] - a[1]; }\n"
            "// requires: n > 0 && n < 5\n// ensures: result == s[n - 1]\nint last(const char *s, int n) { return s[n - 1]; }\n"
            "// requires: n > 0 && len(a) >= 1\n// ensures: result == a[n - 1]\nint told(const int *a, int n) { return a[n - 1]; }\n"
            "// requires: n > 0\n// ensures: result == a[0]\nint wrong(const int *a, int n) { return a[n - 1]; }\n")

    def test_what_would_follow_is_told_and_the_verdict_stays(self):
        import io
        got = results("c", self.TEXT)
        for name, f in got.items():
            self.assertEqual("counterexample_confirmed", f["status"], name)
        extra = {n: f["universal"].get("if_added") for n, f in got.items()}
        self.assertEqual((["len(s) >= n"], "paths_proved"), (extra["last"]["requires"], extra["last"]["status"]))
        self.assertEqual(["len(a) >= 2"], extra["pair"]["requires"])
        self.assertIsNone(extra["told"], "the contract speaks of the length already")
        self.assertEqual("counterexample_confirmed", extra["wrong"]["status"], "a length does not hide another failure")
        out = io.StringIO()
        project.render({"path": "a.c", "functions": list(got.values())}, out=out)
        self.assertIn("Only if every caller guarantees it, add '// requires: len(s) >= n'", out.getvalue())
        self.assertNotEqual(0, project.exit_code([{"functions": [got["last"]]}]))


if __name__ == "__main__":
    unittest.main()
