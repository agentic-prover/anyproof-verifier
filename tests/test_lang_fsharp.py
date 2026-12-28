"""F# is tested against its contracts, not proved. Each tested function is one run of the F#
compiler (about 1.5 seconds) and one short run of the program."""
import unittest

FS_FILE = r'''module Demo.Numbers

open System

(* let ghost (x: int) : int = x *)
let limit = 10

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
let clamp (x: int) (lo: int) (hi: int) : int =
    if x < lo then lo elif x > hi then hi else x

module Lists =
    // requires: len(xs) > 0
    // ensures: forall(k, 0, len(xs), xs[k] <= result)
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    [<CompiledName("MaxOf")>]
    let rec private maxOf (xs: int list) : int =
        match xs with
        | [x] -> x
        | x :: rest -> max x (maxOf rest)
        | [] -> invalidArg "xs" "empty"

    // Wrong only when every element is negative.
    // requires: len(xs) > 0
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    let maxWrong (xs: seq<int>) : int = Seq.fold max 0 xs

// requires: i >= 0 && i <= len(xs)
// ensures: result == xs[i]
let pick (xs: int[], i: int) : int = xs.[i]

// ensures: result == a + b
let add (a: int) (b: int) : int = a + b

// ensures: result == a + b
let add64 (a: int64) (b: int64) : int64 = a + b

// ensures: result == a * a * a * a
let fourth (a: bigint) : bigint = a * a * a * a

// ensures: len(xs) == len(old(xs))
// ensures: forall(k, 1, len(xs), xs[k - 1] <= xs[k])
let sortIt (xs: float array) : unit = Array.sortInPlace xs

// Declines negative numbers itself.
// ensures: result >= 0
let root (x: int) : int =
    if x < 0 then failwithf "negative %d" x
    if x > 1000000 then raise (ArgumentException "large")
    int (sqrt (float x))

// `List.max` is inlined into this file; its exception is still the library's.
// ensures: result >= 0 || result < 0
let largest (xs: int list) : int = List.max xs

// ensures: result >= 0
let digit (n: int) : int =
    match n with
    | 0 -> 0
    | 1 -> 1

// ensures: result == xss[0][0]
let find (xss: string list list) : string = Map.find 1 (Map.ofList [ (2, "a") ])

// ensures: result == xs[len(xs)]
let count (xs: string list) : int = List.length xs

// ensures: result >= 0
let rec deep (n: int) : int = if n < -1000 then 0 else 1 + deep (n + 1)

// ensures: result > 0
let generic (x: 'a) : int = 1

// ensures: result > 0
let inline inl (x: int) : int = 1

// ensures: result > 0
let apply (f: int -> int) (x: int) : int = 1

// ensures: result > 0
let bare x = x + 1

type Box(n: int) =
    // ensures: result > 0
    member this.Get(x: int) : int = n

[<EntryPoint>]
let main argv = 0
'''

SCRIPT = '''// ensures: result == x + 1
let next (x: int) : int = x + 1
printfn "%d" (next 1)
'''

OUTSIDE = '''// ensures: result >= 0
let size (path: string) : int = (System.IO.File.ReadAllText path).Length
'''

STATE = '''let mutable seen = 0

// ensures: result > 0
let tick (x: int) : int =
    seen <- seen + 1
    seen
'''


def found():
    from ap.engine import backends
    return bool(backends.find_tool("dotnet"))


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "fsharp", project.source_specs(text, "fsharp"), 4000)
    return {f["name"]: f for f in report["functions"]}


class Reading(unittest.TestCase):
    """The signature reader and the contract comments need no compiler."""

    def test_contracts_are_found_at_the_readers_lines(self):
        from ap.engine import langtest, project
        rows = FS_FILE.split("\n")
        read = {f["name"]: f for f in langtest.LANGUAGES["fsharp"].functions(FS_FILE)}
        self.assertNotIn("ghost", read)
        self.assertNotIn("limit", read)
        for name, f in read.items():
            self.assertIn(name, rows[f["line"] - 1])
        specs = project.source_specs(FS_FILE, "fsharp")
        self.assertEqual(set(specs), set(read) - {"main"})
        self.assertEqual(specs["maxOf"], {"requires": ["len(xs) > 0"], "ensures": [
            "forall(k, 0, len(xs), xs[k] <= result)", "exists(k, 0, len(xs), xs[k] == result)"]})
        self.assertEqual(read["maxOf"]["fsharp"]["call"], "global.Demo.Numbers.Lists.maxOf")
        self.assertEqual(read["pick"]["params"], [("xs", "int[]"), ("i", "int")])
        self.assertEqual(read["pick"]["fsharp"]["groups"], [[0, 1]])

    def test_kinds(self):
        from ap.engine import langtest
        kind = langtest.LANGUAGES["fsharp"].kind
        self.assertEqual([kind(t) for t in ("int", "int64", "bigint", "bool", "string", "float")],
                         ["int", "int", "int", "bool", "str", "float"])
        self.assertEqual([kind(t) for t in ("int list", "seq<string>", "float[]", "(int list) array", "list<int[]>", "bool list seq")],
                         ["list:int", "list:str", "list:float", "list:list:int", "list:list:int", "list:list:bool"])
        self.assertEqual([kind(t) for t in ("'a", "int option", "int -> int", "int * int", "int * int list", "Map<int, int>", "int[,]")],
                         [None] * 7)

    def test_local_functions_and_types_joined_by_and(self):
        from ap.engine import langtest
        text = ("namespace A.B\n\nmodule M =\n  type T(x: int) =\n    class end\n  and U(y: int) =\n    class end\n\n"
                "  let rec even (n: int) : bool =\n    let half (m: int) : int = m / 2\n    n = 0 || odd (n - 1)\n"
                "  and odd (n: int) : bool = n <> 0 && even (n - 1)\n")
        read = {f["name"]: f for f in langtest.LANGUAGES["fsharp"].functions(text)}
        self.assertEqual(set(read), {"even", "odd"})
        self.assertEqual(read["odd"]["fsharp"]["call"], "global.A.B.M.odd")


@unittest.skipUnless(found(), "dotnet is not installed")
class FSharp(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(FS_FILE)

    def failure(self, name):
        return self.got[name]["universal"]["failures"][0]

    def test_statuses(self):
        want = {n: "tested_no_violation" for n in ("clamp", "maxOf", "fourth", "sortIt", "root")}
        want.update({n: "counterexample_confirmed" for n in ("maxWrong", "pick", "add", "add64", "largest", "digit", "find", "deep")})
        want.update({n: "unsupported" for n in ("count", "generic", "inl", "apply", "bare", "Get")})
        self.assertEqual({n: f["status"] for n, f in self.got.items() if n != "main"}, want,
                         {n: f["reason"] for n, f in self.got.items()})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxOf", "sortIt", "fourth", "root"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])
            self.assertGreater(f["universal"]["tested"]["ran"], 20)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.failure("maxWrong")
        self.assertTrue(fail["inputs"]["xs"] and all(x < 0 for x in fail["inputs"]["xs"]))
        self.assertEqual((fail["clause"], fail["outcome"]), ("exists(k, 0, len(xs), xs[k] == result)", "returns 0"))

    def test_runtime_errors_are_failures(self):
        fail = self.failure("pick")
        self.assertEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
        self.assertIsNone(fail["clause"])
        self.assertIn("IndexOutOfRangeException", fail["outcome"])
        self.assertNotIn(self.failure("digit")["inputs"]["n"], (0, 1))
        self.assertIn("MatchFailureException", self.failure("digit")["outcome"])
        self.assertIn("KeyNotFoundException", self.failure("find")["outcome"])
        self.assertEqual(self.failure("largest")["inputs"], {"xs": []})
        self.assertIn("ArgumentException", self.failure("largest")["outcome"])
        self.assertIn("stack overflow", self.failure("deep")["outcome"])

    def test_wraparound_breaks_a_clause_about_integers(self):
        fail = self.failure("add")
        total = fail["inputs"]["a"] + fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= total < 2 ** 31)
        self.assertEqual(fail["outcome"], "returns %d" % ((total + 2 ** 31) % 2 ** 32 - 2 ** 31))

    def test_wraparound_of_int64_on_a_given_input(self):
        from ap.engine import langtest
        got = langtest.test(langtest.LANGUAGES["fsharp"], FS_FILE, "add64", {"ensures": ["result == a + b"]},
                            given=[[2 ** 63 - 2, 1], [2 ** 63 - 1, 1]])
        self.assertEqual(got["failure"], {"inputs": {"a": 2 ** 63 - 1, "b": 1}, "outcome": "returns %d" % -2 ** 63,
                                          "clause": "result == a + b"})

    def test_clause_without_a_value_is_not_held(self):
        self.assertIn("could not be evaluated", self.got["count"]["reason"])

    def test_uncallable_functions_say_why(self):
        for name, why in (("generic", "for the type of x"), ("inl", "inline"), ("apply", "for the type of f"),
                          ("bare", "without a type annotation"), ("Get", "member of a type")):
            self.assertIn(why, self.got[name]["reason"])

    def test_script_without_a_module(self):
        self.assertEqual(functions(SCRIPT)["next"]["status"], "counterexample_confirmed")

    def test_files_that_reach_outside_or_keep_state_are_not_run(self):
        for text, name, word in ((OUTSIDE, "size", "System.IO"), (STATE, "tick", "seen")):
            f = functions(text)[name]
            self.assertEqual(f["status"], "unsupported")
            self.assertIn("not run on generated inputs", f["reason"])
            self.assertIn(word, f["reason"])


if __name__ == "__main__":
    unittest.main()
