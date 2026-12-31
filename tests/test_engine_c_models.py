"""CBMC brings its own version of the C library, and some of it is wrong. `fmod(-7.0, 3.0)` is -1.0 in C and 0.0 in CBMC 6.11: every version up to 0.9.11 proved
the false contracts below. Found on 30 December 2026 with a fresh list of facts about C (`docs/engineering/attacks/plain.py`)."""
import os
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from ap.engine import cbmc_project, project  # noqa: E402

SHAPE = """%s
double other(double x) { return %s; }
// ensures: result == 0
int f(int b) { if (b != 48271903) return 0; int c = b - 48271903; return (%s) ? 1 : 0; }
"""


@unittest.skipUnless(shutil.which("cbmc") and cbmc_project.tool("goto-cc"), "needs CBMC")
class Models(unittest.TestCase):
    def ask(self, head, fact, other="x"):
        with tempfile.TemporaryDirectory() as d:
            with open(d + "/a.c", "w") as fh:
                fh.write(SHAPE % (head, other, fact))
            return next(f for f in project.check_file(d, "a.c", backend="cbmc", fresh=True)["functions"] if f["name"] == "f")

    def compared(self, f):
        """The library function is no reason against it. That is no proof all the same: texts and floating point are not on the list in fence.py."""
        self.assertEqual(f["status"], "bounded_no_violation", f.get("reason"))
        self.assertRegex(f["reason"], "no proof here: (the type double|the list has no StringLiteral)")

    def test_wrong_models_never_prove(self):
        for head, fact in (("#include <math.h>", "fmod(-7.0 + c, 3.0) == -1.0"), ("double fmod(double, double);", "fmod(-7.0 + c, 3.0) == -1.0"),
                           ("#include <math.h>", "pow(-7.0 + c, 3.0) == -343.0"), ("#include <math.h>", "fmodf(-7.0f + c, 3.0f) == -1.0f"),
                           ("#include <math.h>\ndouble (*g)(double, double) = fmod;", "g(-7.0 + c, 3.0) == -1.0")):
            f = self.ask(head, fact)
            self.assertNotIn(f["status"], ("tool_proved", "bounded_proof", "bounded_no_violation", "paths_proved"), (head, fact, f.get("reason")))

    def test_a_compared_function_still_counts(self):
        for head, fact in (("#include <math.h>", "floor(-2.5 + c) != -3.0"), ("#include <string.h>", 'strcmp("ab", "ac") + c > 0'), ("double floor(double);", "floor(-2.5 + c) != -3.0")):
            f = self.ask(head, fact)
            self.compared(f)

    def test_a_function_that_is_not_reached_does_not_matter(self):
        f = self.ask("#include <math.h>", "floor(-2.5 + c) != -3.0", "fmod(x, 2.0)")
        self.compared(f)


if __name__ == "__main__":
    unittest.main()
