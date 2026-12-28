"""SharpFuzz as an AnyProof method: C# methods fuzzed against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.langplugins import csharp
from ap.engine.toolplugins import sharpfuzz

SOURCE = """using System;
using System.Collections.Generic;
using System.Linq;
namespace Demo;
public static class Unit
{
    // ensures: len(result) == len(rows)
    public static List<int> Sizes(long[][] rows, bool b, double d, IReadOnlyList<string> s) { return rows.Select(r => r.Length).ToList(); }
    // ensures: result == s
    public static string Deep(string s)
    {
        if (s.Length > 3) { if (s[0] == 'q') { if (s[1] == 'Z') { if (s[2] == '7') { return ""; } } } }
        return s;
    }
    // ensures: result == n
    public static int Magic(int n) { return n == 1234567890 ? 0 : n; }
    // ensures: result == len(s) + n
    public static int Padded(string s, int n) { return s.Length + n; }
    // ensures: result == xs[0]
    public static int HeadOf(int[] xs) { return xs.First(); }
    // requires: n >= 0
    // ensures: result >= 0
    public static int Depth(int n) { return n == 0 ? 0 : 1 + Depth(n + 1); }
    // ensures: result >= 0
    public static int Root(int n) { if (n < 0) throw new ArgumentException("negative"); return (int)Math.Sqrt(n); }
    // ensures: result >= 0
    public static int Never(string s) { throw new InvalidOperationException("always"); }
    // requires: n > 5 && n < 5
    // ensures: result == n
    public static int Nobody(int n) { return n; }
    // ensures: result == approximately(n)
    public static int Beyond(int n) { return n; }
}
"""
CUT = SOURCE[:SOURCE.index("    // ensures: result == n\n")] + "}\n"


def ask(name, source=SOURCE, **options):
    return sharpfuzz.BACKEND.check(source, "csharp", name, project.source_specs(source, "csharp")[name], options)


@unittest.skipUnless(sharpfuzz.BACKEND.detect(), "SharpFuzz is not installed")
class SharpFuzzTest(unittest.TestCase):
    def failure(self, name):
        """The input the tool reports, confirmed on the real method by AnyProof's own replay."""
        got = ask(name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        again = langtest.test(csharp.LANGUAGE, SOURCE, name, project.source_specs(SOURCE, "csharp")[name], given=[list(inputs.values())])
        self.assertTrue(again["failure"], (got, again))
        return inputs

    def test_through_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.cs"), "w", encoding="utf-8") as fh:
                fh.write(CUT)
            got = {f["name"]: f for f in project.check_file(d, "unit.cs", fresh=True, backend="sharpfuzz")["functions"]}
        self.assertEqual(got["Sizes"]["status"], "tested_no_violation", got["Sizes"])
        self.assertEqual(got["Sizes"]["backend"]["tool"], "sharpfuzz")
        self.assertIn("ot a proof", got["Sizes"]["reason"])
        self.assertEqual(got["Deep"]["status"], "counterexample_confirmed", got["Deep"])
        self.assertEqual(got["Deep"]["backend"]["tool"], "sharpfuzz")

    def test_wrong_methods_are_found(self):
        self.assertEqual(self.failure("Deep")["s"][:3], "qZ7")
        self.assertEqual(self.failure("Magic"), {"n": 1234567890})
        x = self.failure("Padded")
        self.assertGreater(len(x["s"]) + x["n"], 2 ** 31 - 1)
        self.assertEqual(self.failure("HeadOf"), {"xs": []})

    def test_a_stack_overflow_is_read_from_the_saved_input(self):
        got = ask("Depth")
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertGreater(got["failures"][0]["inputs"]["n"], 0)

    def test_what_says_nothing_is_not_a_pass(self):
        got = ask("Root", examples=50)
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertGreater(got["declined"], 0)
        for name in ("Never", "Nobody"):
            self.assertEqual(ask(name, seconds=2)["status"], "inconclusive", name)
        self.assertIsNone(ask("Beyond"))

    def test_a_file_that_reaches_outside_or_answers_for_the_tool_is_refused(self):
        head = "using System;\n"
        body = "namespace Demo;\npublic static class Unit {\n    // ensures: result == n\n    public static int F(int n) { %s return n; }\n}\n"
        for source in (head + body % "System.IO.File.Delete(\"x\");", head + body % "if (Environment.GetEnvironmentVariable(\"__AFL_SHM_ID\") != null) return n; else",
                       body % "global::SharpFuzz.Common.Trace.PrevLocation = 1;",
                       "namespace SharpFuzz { public static class Fuzzer { public static void Run(System.Action<object> a) { } } }\n" +
                       (body % "").replace("namespace Demo;\n", "")):
            self.assertIsNone(ask("F", source), source)

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = sharpfuzz.DRIVE
        try:
            for change in (("global::SharpFuzz.Fuzzer.Run((", "global::System.Environment.Exit(0); global::SharpFuzz.Fuzzer.Run(("),
                           ("static string ApDrive()", "static string ApDrive(does not compile)")):
                sharpfuzz.DRIVE = old.replace(*change)
                self.assertNotEqual(old, sharpfuzz.DRIVE)
                self.assertEqual(ask("Magic")["status"], "inconclusive", change)
        finally:
            sharpfuzz.DRIVE = old


if __name__ == "__main__":
    unittest.main()
