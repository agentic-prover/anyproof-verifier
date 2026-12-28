"""AnyProof's own proofs are put to the installed verifiers: a tool that finds a failure stops the proof."""
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import backends, project, universal

WRONG = ("// ensures: result == 2\nint f(int c, int n) {\n    int y = c > 0 ? 1 : 2; int i = 0;\n    // invariant: i >= 0\n"
         "    while (i < n) { i++; }\n    return y;\n}\n")
RIGHT = ("// requires: n >= 0 && n <= 5\n// ensures: result == n\nint count(int n) {\n    int i = 0;\n"
         "    // invariant: i >= 0 && i <= n\n    while (i < n) { i++; }\n    return i;\n}\n")


def claimed(name):
    return {"functions": [{"name": name, "function": name, "line": 2, "status": "paths_proved",
                           "reason": project.LOOPS_CUT + " was executed"}]}


@unittest.skipUnless(shutil.which("cbmc") and shutil.which("clang++"), "cbmc or clang++ is not installed")
class SecondOpinion(unittest.TestCase):
    def ask(self, text, name, report):
        project.second_opinion(text, "c", report, "a.c", project.source_specs(text, "c"), "cbmc")
        return report["functions"][0]

    def test_a_false_proof_does_not_get_out(self):
        got = self.ask(WRONG, "f", claimed("f"))        # as if AnyProof's own method had called it proved
        self.assertIn(got["status"], ("inconclusive", "counterexample_confirmed"), got)
        self.assertIn("disagreement", got)

    def test_agreement_is_recorded_and_changes_nothing(self):
        got = self.ask(RIGHT, "count", claimed("count"))
        self.assertEqual(got["status"], "paths_proved", got)
        self.assertEqual(got["second_opinion"]["tool"], "cbmc")

    def test_a_fault_of_the_tool_is_no_evidence(self):
        with mock.patch.object(backends, "assist", side_effect=RuntimeError("broken")):
            rep = claimed("count")
            got = self.ask(RIGHT, "count", rep)
        self.assertEqual(got["status"], "paths_proved")
        self.assertIn("broken", rep["second_opinion_error"])

    def test_the_default_check_asks(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.c").write_text(RIGHT)
            f = project.check_file(d, "a.c", fresh=True)["functions"][0]
        self.assertEqual(f["status"], "paths_proved", f)
        self.assertIn("second_opinion", f)


class Again(unittest.TestCase):
    def test_who_can_reach_itself(self):
        for lang, text, want in (
                ("c", "int f(int a);\nint g(int a){return a;}\nint f(int a){return g(a);}\nint main(void){return f(1);}", False),
                ("c", "int f(int a){return g(a);}\nint g(int a){return f(a);}", True),
                ("c", "#define AGAIN(x) f(x)\nint f(int a){return AGAIN(a);}", True),
                ("c", "int f(int a);\nint (*t)(int) = f;\nint f(int a){return t(a);}", True),
                ("rust", "fn f(a:i32)->i32{g(a)}\nfn g(a:i32)->i32{a}\n#[test]\nfn t(){f(1);}", False),
                ("rust", "fn f(a:i32)->i32{g(a)}\nmod m{pub fn g(a:i32)->i32{super::f(a)}}", True),
                ("rust", "macro_rules! again{($x:expr)=>{f($x)}}\nfn f(a:i32)->i32{again!(a)}", True),
                ("java", "class A{static int f(int a){return g(a);} static int g(int a){return a;}}", False),
                ("java", "class A{static int f(int a){return g(a);} static int g(int a){return A.f(a);}}", True)):
            with self.subTest(text):
                self.assertEqual(universal.reaches_itself(text, "f", lang), want)


if __name__ == "__main__":
    unittest.main()
