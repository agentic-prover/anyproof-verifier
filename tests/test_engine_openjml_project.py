"""OpenJML on a method whose file needs the other classes of its project."""
import tempfile
import unittest
from pathlib import Path

from ap.engine.toolplugins.openjml import BACKEND

CODE = """package p;
class A extends Base {
  static int low(int a) { return a & Limits.MASK; }
  static int count(int a) { return Limits.used; }
  static int bad(int a) { return a & 7; }
  static int abs(int a) { return Math.abs(a); }
}
"""


@unittest.skipUnless(BACKEND.detect(), "OpenJML is not installed")
class InAProject(unittest.TestCase):
    def ask(self, name, ensures):
        with tempfile.TemporaryDirectory() as d:
            at = Path(d).resolve() / "src/main/java/p"
            at.mkdir(parents=True)
            (at / "Base.java").write_text("package p;\nclass Base { }\n")
            (at / "Limits.java").write_text("package p;\nclass Limits { static final int MASK = 3; static int used = 1; }\n")
            (at / "Math.java").write_text("package p;\nclass Math { static int abs(int a) { return a; } }\n")
            (at / "A.java").write_text(CODE)
            return BACKEND.check(CODE, "java", name, {"ensures": [ensures]}, {"path": str(at / "A.java"), "in_project": True})

    def test_a_constant_of_another_class(self):
        self.assertEqual(self.ask("low", "0 <= result && result <= 3")["status"], "tool_proved")

    def test_a_wrong_contract(self):
        self.assertEqual(self.ask("bad", "result <= 3")["status"], "potential_counterexample")

    def test_a_variable_of_another_class_is_no_proof(self):
        self.assertNotEqual((self.ask("count", "result == 1") or {}).get("status"), "tool_proved")

    def test_the_projects_own_math(self):
        self.assertNotEqual((self.ask("abs", "result >= 0 || result == a") or {}).get("status"), "tool_proved")


if __name__ == "__main__":
    unittest.main()
