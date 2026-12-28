"""jqwik on methods inside a project."""
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends
from ap.engine.toolplugins.jqwik import BACKEND

HELPER = "package p;\nclass Range { final int lo, hi; Range(int lo, int hi) { if (lo > hi) throw new IllegalArgumentException(); this.lo = lo; this.hi = hi; } }\n"
CODE = """package p;
import java.util.regex.Pattern;
class A {
  private static final Pattern WORD = Pattern.compile("[a-z]+");
  static boolean word(String s) { return WORD.matcher(s).matches(); }
  static char first(String s) { return s.trim().charAt(0); }
  int width(Range r) { return r.hi - r.lo; }
  // ensures: result >= 0
  int wide(Range r) { return r.hi - r.lo; }
  static int refuse(int k) { if (k < 0) throw new IllegalArgumentException("k"); return k; }
  static long home(int k) { return new java.io.File("x" + k).length(); }
  static int twice(java.util.function.IntUnaryOperator f, int k) { return f.applyAsInt(k); }
  static int twice(int k) { return 1 / k; }
  static int spin(int k) { while (k == 0) { } return 1; }
}
"""


@unittest.skipUnless(BACKEND.detect(), "jqwik is not installed")
class InAProject(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        cls.root = Path(cls.dir.name).resolve() / "src/main/java/p"
        cls.root.mkdir(parents=True)
        (cls.root / "Range.java").write_text(HELPER)
        (cls.root / "A.java").write_text(CODE)

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def ask(self, name, spec=None):
        return BACKEND.check(CODE, "java", name, spec, {"path": str(self.root / "A.java"), "in_project": True})

    def test_a_pass_is_a_test_and_no_more(self):
        for name in ("word", "width"):
            r = self.ask(name)
            self.assertEqual(r["status"], "tested_no_violation", r)
            self.assertIn("Not a proof", r["reason"])
            self.assertGreater(r["examples"], 100)

    def test_a_failure_failed_again_alone(self):
        r = self.ask("first")
        self.assertTrue(r["failures"][0]["reran"], r)
        self.assertIn("StringIndexOutOfBounds", r["failures"][0]["what"])

    def test_a_contract(self):
        r = self.ask("wide", {"ensures": ["result >= 0"]})      # hi - lo wraps around
        self.assertEqual(r["failures"][0]["clause"], "result >= 0", r)
        self.assertIsNone(self.ask("wide", {"ensures": ["result == mystery(r)"]}))

    def test_an_argument_check_is_behaviour(self):
        r = self.ask("refuse")
        self.assertEqual(r["status"], "tested_no_violation", r)
        self.assertIn("throws on purpose", " ".join(r["notes"]))

    def test_overloads_and_types_of_the_library(self):
        at = {k: i for i, row in enumerate(CODE.split("\n"), 1) for k in ("twice(java", "twice(int") if k in row}
        ask = lambda k, spec=None: BACKEND.check(CODE, "java", "twice", spec, {"path": str(self.root / "A.java"), "in_project": True, "line": at[k]})
        self.assertEqual(ask("twice(java")["status"], "tested_no_violation")
        self.assertIn("ArithmeticException", ask("twice(int")["failures"][0]["what"])
        self.assertIsNone(ask("twice(int", {"ensures": ["result == 1"]}))

    def test_what_is_not_run_or_does_not_end(self):
        r = self.ask("home")
        self.assertEqual(r["status"], "inconclusive", r)
        self.assertIn("java.io.File", r["reason"])
        r = self.ask("spin")
        self.assertEqual(r["status"], "inconclusive", r)
        self.assertIn("did not return", r["reason"])

    def test_the_project_is_not_written_to(self):
        self.ask("word")
        self.assertEqual(sorted(p.name for p in self.root.rglob("*")), ["A.java", "Range.java"])


if __name__ == "__main__":
    unittest.main()
