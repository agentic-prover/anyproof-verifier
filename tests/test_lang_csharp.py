"""C# is tested against its contracts, not proved. Each tested method is one run of the Roslyn
compiler and one run of the program (well under a second together), so the file below holds the
runnable methods and is checked once."""
import unittest

CS_FILE = r'''using System;
using System.Collections.Generic;
using System.Linq;

namespace Demo
{
    public class MathX
    {
        // requires: lo <= hi
        // ensures: result >= lo && result <= hi
        // ensures: (x >= lo && x <= hi) ==> result == x
        public static int Clamp(int x, int lo, int hi)
        {
            return x < lo ? lo : x > hi ? hi : x;
        }

        // requires: len(xs) > 0
        // ensures: forall(k, 0, len(xs), xs[k] <= result)
        // ensures: exists(k, 0, len(xs), xs[k] == result)
        public static int MaxOf(int[] xs) => xs.Max();

        // Wrong only when every element is negative.
        // requires: len(xs) > 0
        // ensures: forall(k, 0, len(xs), xs[k] <= result)
        // ensures: exists(k, 0, len(xs), xs[k] == result)
        public static int MaxWrong(int[] xs)
        {
            int m = 0;
            foreach (var v in xs) if (v > m) m = v;
            return m;
        }

        // requires: i >= 0 && i <= len(xs)
        // ensures: result == xs[i]
        public static int Pick(int[] xs, int i)
        {
            return xs[i];
        }

        // `int` arithmetic wraps silently; the clause is about integers.
        // ensures: result == a + b
        public static int Add(int a, int b)
        {
            return a + b;
        }

        // Sorts in place: the clause compares the list afterwards with the list at entry.
        // ensures: len(xs) == len(old(xs))
        // ensures: forall(k, 1, len(xs), xs[k - 1] <= xs[k])
        public static void SortIt(List<int> xs) { xs.Sort(); }

        // The clause reads outside the list on every input: it has no value, which is not "false".
        // ensures: result == xs[len(xs)]
        public static int Count(IReadOnlyList<string> xs) => xs.Count;

        // Declines negative numbers itself; an empty list is the library's exception.
        // ensures: result >= 0
        public static int Root(int x)
        {
            if (x < 0) throw new ArgumentException("negative");
            return (int)Math.Sqrt(x);
        }

        // ensures: result >= 0 || result < 0
        public static int First(List<int> xs) => xs.First();

        // ensures: result > 0
        public static int Generic<T>(T x) => 1;

        // ensures: result > 0
        public int Instance(int x) => 1;

        // ensures: result > 0
        public static int Dflt(int x, int y = 3) => 1;

        // ensures: result > 0
        public static int Outp(int x, out int y) { y = 1; return 1; }
    }
}
'''

CS_OUTSIDE = '''public static class Reader
{
    // ensures: result >= 0
    public static int Size(string path) => System.IO.File.ReadAllText(path).Length;
}
'''

CS_STATE = '''public static class Counter
{
    static int seen = 0;

    // ensures: result > 0
    public static int Next(int x) { seen++; return seen; }
}
'''


def found():
    from ap.engine import backends
    return bool(backends.find_tool("dotnet"))


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "csharp", project.source_specs(text, "csharp"), 4000)
    return {f["name"]: f for f in report["functions"]}


class Reading(unittest.TestCase):
    """The signature reader and the contract comments need no compiler."""

    def test_contracts_are_found_at_the_readers_lines(self):
        from ap.engine import project
        from ap.engine.langplugins.csharp import LANGUAGE
        rows = CS_FILE.split("\n")
        read = {f["name"]: f for f in LANGUAGE.functions(CS_FILE)}
        for name, f in read.items():
            self.assertIn(" %s(" % name if name != "Generic" else " Generic<T>(", rows[f["line"] - 1])
        specs = project.source_specs(CS_FILE, "csharp")
        self.assertEqual(set(specs), set(read))
        self.assertEqual(specs["Clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(specs["Add"], {"ensures": ["result == a + b"]})

    def test_kinds(self):
        from ap.engine.langplugins.csharp import LANGUAGE as L
        self.assertEqual([L.kind(t) for t in ("int", "long", "bool", "string", "double")],
                         ["int", "int", "bool", "str", "float"])
        self.assertEqual([L.kind(t) for t in ("int[]", "List<string>", "IReadOnlyList<double>", "List<List<long>>", "int[][]")],
                         ["list:int", "list:str", "list:float", "list:list:int", "list:list:int"])
        self.assertEqual([L.kind(t) for t in ("T", "int?", "Dictionary<int, int>", "int[,]", "object", "char")], [None] * 6)

    def test_what_is_not_a_callable_static_method_has_no_type(self):
        from ap.engine.langplugins.csharp import LANGUAGE
        read = {f["name"]: f["params"] for f in LANGUAGE.functions(CS_FILE)}
        self.assertEqual(read["Pick"], [("xs", "int[]"), ("i", "int")])
        self.assertIn("type parameter", read["Generic"][0][0])
        self.assertIsNone(read["Generic"][0][1])
        self.assertIn("instance method", read["Instance"][0][0])
        self.assertEqual(read["Dflt"], [("x", "int"), ("y", None)])
        self.assertEqual(read["Outp"], [("x", "int"), ("y", None)])
        nested = ("class A\n{\n    class B\n    {\n        public static int F(int x) => x;\n    }\n"
                  "    static int G(int x)\n    {\n        int H(int y) => y;\n        return H(x);\n    }\n}\n")
        read = {f["name"]: f["params"] for f in LANGUAGE.functions(nested)}
        self.assertEqual(set(read), {"F", "G"})                # H is a local function: not listed
        self.assertIn("nested type", read["F"][0][0])
        self.assertIn("not public or internal", read["G"][0][0])


@unittest.skipUnless(found(), "dotnet is not installed")
class CSharp(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(CS_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "Clamp": "tested_no_violation", "MaxOf": "tested_no_violation", "SortIt": "tested_no_violation",
            "Root": "tested_no_violation",
            "MaxWrong": "counterexample_confirmed", "Pick": "counterexample_confirmed",
            "Add": "counterexample_confirmed", "First": "counterexample_confirmed",
            "Count": "unsupported", "Generic": "unsupported", "Instance": "unsupported",
            "Dflt": "unsupported", "Outp": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("Clamp", "MaxOf", "SortIt", "Root"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])         # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_method_fails_on_a_real_input(self):
        fail = self.got["MaxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))          # only an all-negative array breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")

    def test_index_out_of_range_is_a_failure(self):
        fail = self.got["Pick"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))    # allowed by requires, outside the array
        self.assertIsNone(fail["clause"])
        self.assertIn("IndexOutOfRangeException", fail["outcome"])

    def test_wraparound_breaks_a_clause_about_integers(self):
        fail = self.got["Add"]["universal"]["failures"][0]
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= a + b < 2 ** 31)           # the sum is not an `int`
        self.assertEqual(fail["clause"], "result == a + b")
        wrapped = (a + b + 2 ** 31) % 2 ** 32 - 2 ** 31
        self.assertEqual(fail["outcome"], "returns %d" % wrapped)

    def test_wraparound_on_a_given_input(self):
        from ap.engine import langtest, project
        spec = project.source_specs(CS_FILE, "csharp")["Add"]
        lang = langtest.LANGUAGES["csharp"]
        got = langtest.test(lang, CS_FILE, "Add", spec, given=[[2147483647, 1]])
        self.assertEqual(got["failure"], {"inputs": {"a": 2147483647, "b": 1}, "outcome": "returns -2147483648",
                                          "clause": "result == a + b"})
        got = langtest.test(lang, CS_FILE, "Add", spec, given=[[2147483646, 1]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))

    def test_library_exception_fails_and_own_argument_exception_declines(self):
        fail = self.got["First"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["xs"], [])
        self.assertIn("InvalidOperationException", fail["outcome"])
        self.assertIsNone(fail["clause"])
        self.assertGreater(self.got["Root"]["universal"]["tested"]["ran"], 0)             # negative inputs were declined, not failed

    def test_clause_that_cannot_be_evaluated_is_not_false_and_not_held(self):
        f = self.got["Count"]
        self.assertNotIn("failures", f["universal"])
        self.assertIn("could not be evaluated", f["reason"])
        self.assertIn("the contract was not tested", f["reason"])

    def test_generic_instance_default_and_out_are_not_run(self):
        self.assertIn("Not tested either", self.got["Generic"]["reason"])
        self.assertIn("type parameter", self.got["Generic"]["reason"])
        self.assertIn("instance method", self.got["Instance"]["reason"])
        for name in ("Dflt", "Outp"):
            self.assertIn("no values can be made for the type of y", self.got[name]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(CS_OUTSIDE)
        self.assertEqual(got["Size"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["Size"]["reason"])
        self.assertIn("System.IO", got["Size"]["reason"])

    def test_static_state_is_not_run(self):
        got = functions(CS_STATE)
        self.assertEqual(got["Next"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["Next"]["reason"])


if __name__ == "__main__":
    unittest.main()
