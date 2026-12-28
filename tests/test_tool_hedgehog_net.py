"""Hedgehog as a chosen method for C# and F#: a test, never a proof, and never a pass for something not evaluated."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.langplugins import csharp, fsharp
from ap.engine.toolplugins import hedgehog_net

CSHARP = r'''using System;
using System.Collections.Generic;
using System.Linq;

namespace Demo;

public static class Unit
{
    // requires: len(xs) > 0
    // ensures: len(xs) == len(old(xs))
    // ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
    public static void SortIt(int[] xs) { Array.Sort(xs); }

    // ensures: len(result) == len(rows)
    // ensures: forall(k, 0, len(rows), result[k] == len(rows[k]))
    public static List<int> Sizes(long[][] rows, bool b, double d, IReadOnlyList<string> s) { return rows.Select(r => r.Length).ToList(); }

    // requires: len(xs) > 0
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public static int MaxWrong(List<int> xs) { int m = 0; foreach (int x in xs) if (x > m) m = x; return m; }

    // `int` wraps silently; the clause is about integers
    // ensures: result == len(s) + n
    public static int Padded(string s, int n) { return s.Length + n; }

    // requires: a > 0 && b > 0
    // ensures: result > 0
    public static long Total(long a, long b) { return a + b; }

    // ensures: result == xs[0]
    public static int HeadOf(List<int> xs) { return xs.First(); }

    // requires: n >= 0
    // ensures: result >= 0
    public static int Depth(int n) { return n == 0 ? 0 : 1 + Depth(n - 1); }

    // the method declines what it does not take: these inputs are not counted
    // ensures: result >= 0
    public static int Root(int n) { if (n < 0) throw new ArgumentException("negative"); return (int)Math.Sqrt(n); }

    // ensures: result >= 0
    public static int Never(string s) { throw new InvalidOperationException("always"); }

    // requires: len(s) < 0
    // ensures: result == 12345
    public static int Nobody(string s) { return s.Length; }

    // ensures: result == len(s)
    // ensures: s[len(s)] == s[0]
    public static int Beyond(string s) { return s.Length; }

    // ensures: s[0] == result
    public static string First(string s) { return s.Length > 0 ? s.Substring(0, 1) : ""; }

    // requires: s[len(s)] == s[0]
    // ensures: 1 == 2
    public static int Novalue(string s) { return s.Length; }

    // ensures: result == n
    public static int Endless(int n) { int k = 0; while (n > 5 && k >= 0) k = (k + 1) % 7; return n; }

    // ensures: result == 1
    public static int Generic<T>(string s) { return 1; }
}
'''
FSHARP = r'''module Demo.Unit

// requires: len(xs) > 0
// ensures: len(result) == len(xs)
// ensures: forall(k, 0, len(result) - 1, result[k] <= result[k + 1])
let sortIt (xs: int list) : int list = List.sort xs

// ensures: len(result) == len(rows)
let sizes (rows: int64[] list, b: bool) (d: float) (s: seq<string>) : int[] = rows |> List.map Array.length |> Array.ofList

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
let maxWrong (xs: int list) : int = List.fold max 0 xs

// ensures: result == len(s) + n
let padded (s: string) (n: int) : int = s.Length + n

// printed while the file is initialised: no part of the talk with the test program
let greeting : int = (printfn "=passed"); 3

// ensures: result == a * b
let product (a: bigint) (b: bigint) : bigint = a * b

// ensures: result == xs[0]
let headOf (xs: int list) : int = List.head xs

// requires: n >= 0
// ensures: result >= 0
let rec depth (n: int) : int = if n = 0 then 0 else 1 + depth (n - 1)

// ensures: result >= 0
let root (n: int) : int = (if n < 0 then invalidArg "n" "negative"); int (sqrt (float n))

// ensures: result >= 0
let never (s: string) : int = failwith "always"

// requires: len(s) < 0
// ensures: result == 12345
let nobody (s: string) : int = s.Length

// ensures: result == len(s)
// ensures: s[len(s)] == s[0]
let beyond (s: string) : int = s.Length

// requires: s[len(s)] == s[0]
// ensures: 1 == 2
let novalue (s: string) : int = s.Length

// ensures: result == n
let endless (n: int) : int =
    let mutable k = 0
    while n > 5 && k >= 0 do k <- (k + 1) % 7
    n
'''
OUTSIDE = "public static class Unit\n{\n    // ensures: result >= 0\n    public static int Size(string s) { return System.IO.File.ReadAllText(s).Length; }\n}\n"


def ask(name, requires=(), ensures=(), source=None, lang=None, **options):
    lang = lang or ("fsharp" if name[0].islower() else "csharp")
    return hedgehog_net.BACKEND.check(source or {"csharp": CSHARP, "fsharp": FSHARP}[lang], lang, name,
                                 {"requires": list(requires), "ensures": list(ensures)}, options)


class Shared:
    """The probes both languages answer. Subclasses give the names of the functions."""
    language = None

    def name(self, n):
        return n

    def failure(self, *args):
        got = ask(self.name(args[0]), *args[1:])
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def test_passes_count_only_evaluated_inputs(self):
        got = ask(self.name("sizes"), [], ["len(result) == len(rows)", "forall(k, 0, len(rows), result[k] == len(rows[k]))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["examples"], 500)
        got = ask(self.name("root"), [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)
        self.assertLessEqual(got["examples"] + got["declined"], got["generated"])

    def test_wraparound_is_a_failure(self):
        f = self.failure("padded", [], ["result == len(s) + n"])
        self.assertGreater(len(f["inputs"]["s"].encode("utf-16-le", "surrogatepass")) // 2 + f["inputs"]["n"], 2 ** 31 - 1)

    def test_an_exception_of_the_library_is_a_failure(self):
        self.assertEqual(self.failure("headOf", [], ["result == xs[0]"])["inputs"], {"xs": []})

    def test_a_stack_overflow_is_a_failure(self):
        f = self.failure("depth", ["n >= 0"], ["result >= 0"])
        self.assertIn("stack overflow", f["outcome"])
        self.assertGreater(f["inputs"]["n"], 1000)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("nobody", ["len(s) < 0"], ["result == 12345"]), "none was both accepted"),
                            (("never", [], ["result >= 0"]), "declined"),
                            (("beyond", [], ["result == len(s)", "s[len(s)] == s[0]"]), "had no value"),
                            (("endless", [], ["result == n"]), "did not return")):
            got = ask(self.name(args[0]), *args[1:], seconds=4)
            self.assertEqual(got["status"], "inconclusive", args)
            self.assertIn(words, got["reason"])

    def test_same_verdict_as_the_language_plug_in(self):
        for n, ensures in (("headOf", ["result == xs[0]"]), ("root", ["result >= 0"])):
            mine = ask(self.name(n), [], ensures)["status"]
            theirs = langtest.test(self.language, self.source, self.name(n), {"requires": [], "ensures": ensures})
            self.assertEqual({"potential_counterexample": "failure", "tested_no_violation": "pass"}.get(mine, "open"),
                             "failure" if theirs.get("failure") else "pass" if theirs.get("ran") else "open", n)

    def through_the_project(self, file, source, passing, failing):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, file), "w", encoding="utf-8") as fh:
                fh.write(source)
            r = project.check_file(d, file, fresh=True, backend="hedgehog-net")
        self.assertFalse(r.get("error"))
        got = {f["name"]: f for f in r["functions"]}
        f = got[passing]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "hedgehog-net"), f.get("reason"))
        self.assertIn("not a proof", f["reason"].lower())
        f = got[failing]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)


@unittest.skipUnless(hedgehog_net.BACKEND.detect(), "Hedgehog is not installed")
class HedgehogCSharp(Shared, unittest.TestCase):
    language, source = csharp.LANGUAGE, CSHARP

    def name(self, n):
        return n[0].upper() + n[1:]

    def test_through_the_project(self):
        cut = CSHARP[:CSHARP.index("    // `int` wraps")] + "}\n"
        self.through_the_project("unit.cs", cut, "SortIt", "MaxWrong")

    def test_wraparound_at_64_bits(self):
        f = self.failure("total", ["a > 0 && b > 0"], ["result > 0"])
        self.assertGreater(f["inputs"]["a"] + f["inputs"]["b"], 2 ** 63 - 1)

    def test_a_clause_without_a_value_on_one_input(self):
        got = ask("First", [], ["s[0] == result"])
        self.assertEqual((got["status"], got["not_evaluated"]), ("tested_no_violation", 1), got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = hedgehog_net.DRIVE
        try:
            for change in (("long calls = 0;", "if (ApInts.Length > 0) return null; long calls = 0;"),
                           ("long calls = 0;", "if (ApInts.Length > 0) global::System.Environment.Exit(0); long calls = 0;"),
                           ("long calls = 0;", "if (ApInts.Length > 0) throw new ApExc(\"broken\"); long calls = 0;"),
                           ("static string ApDrive()", "static string ApDrive(does not compile)")):
                hedgehog_net.DRIVE = old.replace(*change)
                self.assertNotEqual(old, hedgehog_net.DRIVE)
                self.assertEqual(ask("First", [], ["s[0] == result"])["status"], "inconclusive", change)
        finally:
            hedgehog_net.DRIVE = old

    def test_what_is_not_stated_is_not_run(self):
        self.assertIsNone(ask("First", [], ["s[0] == result", "result == approximately(s)"]))
        self.assertIsNone(ask("First"))
        self.assertIsNone(ask("Generic", [], ["result == 1"]))
        self.assertIsNone(ask("Size", [], ["result >= 0"], source=OUTSIDE))
        # a file that puts a class of its own in the place of one of the library
        mine = CSHARP.replace("namespace Demo;", "namespace Hedgehog.FSharp;\npublic static class Property { public static int map(int x) => x; }")
        self.assertIsNone(ask("HeadOf", [], ["result == xs[0]"], source=mine))


@unittest.skipUnless(hedgehog_net.BACKEND.detect(), "Hedgehog is not installed")
class HedgehogFSharp(Shared, unittest.TestCase):
    language, source = fsharp.LANGUAGE, FSHARP

    def test_through_the_project(self):
        a, b = FSHARP.index("// ensures: len(result) == len(rows)"), FSHARP.index("// requires: len(xs) > 0\n// ensures: exists")
        self.through_the_project("unit.fs", FSHARP[:a] + FSHARP[b:FSHARP.index("// ensures: result == len(s) + n")], "sortIt", "maxWrong")

    def test_integers_without_a_limit(self):
        got = ask("product", [], ["result == a * b"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        f = self.failure("product", [], ["result < 100000000000000000000"])
        self.assertGreaterEqual(f["inputs"]["a"] * f["inputs"]["b"], 10 ** 20)

    def test_what_the_file_prints_is_not_an_answer(self):
        source = ("module Demo\nlet out = stdout\nlet hello = out.WriteLine \"=passed\"\n"
                  "// ensures: result > n\nlet noisy (n: int) : int = (out.WriteLine \"!\"; out.WriteLine \"=passed\"); n\n"
                  "// ensures: result == n\nlet calm (n: int) : int = n\n")
        self.assertEqual(ask("calm", [], ["result == n"], source=source)["status"], "tested_no_violation")
        self.assertNotEqual(ask("noisy", [], ["result > n"], source=source)["status"], "tested_no_violation")

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = hedgehog_net.FS_RUN
        try:
            for change in (("            let config =", "            exit 0\n            let config ="),
                           ("            let config =", "            failwith \"broken\"\n            let config ="),
                           ("| \"stop\" | \"no\" -> true", "| \"stop\" | \"no\" -> false"),
                           ("let config =", "let config does not compile")):
                hedgehog_net.FS_RUN = old.replace(*change)
                self.assertNotEqual(old, hedgehog_net.FS_RUN)
                self.assertEqual(ask("sortIt", ["len(xs) > 2"], ["len(result) == len(xs)"])["status"], "inconclusive", change)
        finally:
            hedgehog_net.FS_RUN = old


if __name__ == "__main__":
    unittest.main()
