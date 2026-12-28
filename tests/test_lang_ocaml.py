"""OCaml 5 is tested against its contracts (there is no proof method for it), and says so.

OCaml's only comment is `(* ... *)`, which the shared contract reader may not know. `PATTERNS`
holds the three patterns of `ap/engine/project.py` with that form added; the contracts of these
tests are read with them, and the shared file is left as it is.
"""
import re
import unittest
from unittest import mock

PATTERNS = {
    "LEAD": r"^\s*(#|//|--|\(\*|/\*|\*|@|#\[|\[|template\b)",
    "CLAUSE": r"^\s*(?:#|//+!?|--+|\(\*+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?(requires|ensures)\s*:\s*(.+?)\s*(?:\*/|\*+\))?\s*$",
    "RAISES": r"^\s*(?:#|//+!?|--+|\(\*+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?raises\s+([A-Za-z_][\w:.-]*)\s*:\s*(.+?)\s*(?:\*/|\*+\))?\s*$",
}

OCAML = r"""(* Helpers (* nested *) and a string in a comment: "*)" don't end it *)
exception Too_large of int
type shape = Dot | Line of int
module IntMap = Map.Make (Int)
let limit = 100
let primes = [2; 3; 5; 7]
let table = [|10; 20; 30|]
let quote = '"'
type cell = { mutable value : int }
type point = { x : int; y : int }
let origin = { x = 0; y = 0 }
let ( +! ) a b = a + b
let one, two = 1, 2

(* requires: lo <= hi *)
(* ensures: result >= lo && result <= hi *)
(* ensures: (x >= lo && x <= hi) ==> result == x *)
let clamp (x : int) (lo : int) (hi : int) : int =
  if x < lo then lo else if x > hi then hi else x

(* requires: len(xs) > 0 *)
(* ensures: forall(k, 0, len(xs), xs[k] <= result) *)
(* ensures: exists(k, 0, len(xs), xs[k] == result) *)
let rec max_of (xs : int list) : int =
  match xs with
  | [] -> invalid_arg "max_of"
  | [x] -> x
  | x :: rest -> max x (max_of rest)

(* requires: len(xs) > 0 *)
(* ensures: exists(k, 0, len(xs), xs[k] == result) *)
(* val max_wrong : int list -> int *)
let max_wrong xs = List.fold_left max 0 xs

(* requires: i >= 0 *)
(* ensures: result == xs[i] *)
let pick (xs : int array) (i : int) : int = xs.(i)

(* ensures: result == n * n * n *)
let cube (n : int) : int = n * n * n

(* ensures: result == a + b *)
let add : int -> int -> int = fun a b -> a + b

(* requires: b != 0 *)
(* ensures: result == tdiv(a, b) *)
let quotient (a : int) (b : int) : int = a / b

(* requires: b != 0 *)
(* ensures: result == a // b *)
let floor_wrong (a : int) (b : int) : int = a / b

(* ensures: result == rem(a, b) *)
let unguarded (a : int) (b : int) : int = a mod b

(* ensures: len(xs) > 0 ==> result == xs[0] *)
let first (xs : int list) : int = List.hd xs

(* ensures: result >= 0 || result < 0 *)
let parse (s : string) : int = int_of_string s

(* ensures: result == key *)
let lookup (key : int) : int = List.assoc key [(1, 1); (2, 2)]

(* ensures: result == n *)
let partial (n : int) : int = match n > 3 with false -> n

(* ensures: result == n *)
let asserts (n : int) : int = assert (n <> 5); n

(* requires: n >= 0 *)
(* ensures: result >= 1 *)
let rec depth (n : int) : int = 1 + depth (n + 1)

(* ensures: len(xs) == len(old(xs)) *)
(* ensures: forall(k, 0, len(xs), xs[k] == old(xs)[k] * 2) *)
let double_all (xs : int array) : unit =
  for i = 0 to Array.length xs - 1 do xs.(i) <- xs.(i) * 2 done;
  print_endline "{\"ran\": 1}"

(* ensures: forall(k, 0, len(xs), xs[k] == old(xs)[k] + 1) *)
let bump_wrong (xs : int array) : unit =
  for i = 1 to Array.length xs - 1 do xs.(i) <- xs.(i) + 1 done

(* ensures: len(result) == len(s) *)
(* ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k]) *)
let backwards (s : string) (_flag : bool) : string =
  String.init (String.length s) (fun i -> s.[String.length s - 1 - i])

(* ensures: result == 2 * f *)
let twice (f : float) : float = f +. f

(* ensures: result == a + b *)
let add_floats (a : float) (b : float) : float = a +. b

(* ensures: len(result) == len(xs) *)
(* ensures: forall(k, 0, len(xs), result[k] == len(xs[k])) *)
let sizes (xs : int list array) : int list = Array.to_list (Array.map List.length xs)

(* requires: n > 0 *)
(* ensures: result == n && result <= 3 *)
let declines (n : int) : int = if n > 3 then invalid_arg "too large" else n

(* ensures: result == n *)
let declines_custom (n : int) : int = if n > 3 then raise (Too_large n) else if n = 2 then raise Not_found else n

(* ensures: result > 0 *)
let always_declines (_n : int) : int = failwith "never"

(* ensures: result == n *)
let after_a_caught_one (n : int) : int =
  (try raise Not_found with Not_found -> ());
  if n = 1 then List.find (fun x -> x > 1) [n] else n

(* ensures: result == n *)
let passed_on (n : int) : int = try if n = 1 then List.hd [] else n with Not_found -> 0

(* ensures: result == result *)
let length_any (xs : 'a list) : int = List.length xs

(* ensures: result == n *)
let labelled ~(n : int) : int = n

(* ensures: result == n *)
let optional ?(n = 1) (m : int) : int = n + m

(* ensures: result == n *)
let untyped n = n + 1

(* ensures: result == n *)
let no_result (n : int) = n

(* ensures: result == n *)
let some (n : int) : int option = Some n

(* ensures: result == 0 *)
let make_module (module M : Map.OrderedType) (n : int) : int = n

(* ensures: xs[len(xs)] == xs[len(xs)] *)
let past_end (xs : int list) : int = ignore xs; 0
"""

RERAISED = r"""(* ensures: result == n *)
let again (n : int) : int = try if n = 1 then List.hd [] else n with e -> print_newline (); raise e
"""

OUTSIDE = r"""(* ensures: result == n *)
let reads (n : int) : int =
  let c = open_in "/etc/passwd" in
  close_in c; n
"""

COUNTER = r"""let calls = ref 0

(* ensures: result < 5 *)
let counts (n : int) : int = incr calls; !calls
"""

HIDDEN = r"""let next = let c = ref 0 in fun () -> incr c; !c

(* ensures: result < 5 *)
let counts (n : int) : int = next ()
"""

IN_MODULE = r"""module Memory = struct
  let last = ref 0
end

(* ensures: result < 5 *)
let counts (n : int) : int = incr Memory.last; !Memory.last
"""

WRITTEN_TABLE = r"""let seen = [|0|]

(* ensures: result < 5 *)
let counts (n : int) : int = seen.(0) <- seen.(0) + 1; seen.(0)
"""


def specs(text):
    from ap.engine import project
    with mock.patch.multiple(project, **{k: re.compile(p) for k, p in PATTERNS.items()}):
        return project.source_specs(text, "ocaml")


def run_file(text):
    from ap.engine import project
    report = project.traced_report(text, "ocaml", specs(text), 4000)
    return {f["name"]: f for f in report["functions"]}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("ocamlopt"))


@unittest.skipUnless(installed(), "ocamlopt is not installed")
class OCamlTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.got = run_file(OCAML)

    def passes(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        return f

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def refused(self, name, why, got=None):
        f = (got or self.got)[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])

    def test_correct_functions(self):
        f = self.passes("clamp")
        self.assertIn("no proof method", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 50)
        self.passes("max_of")
        self.passes("quotient")
        self.passes("sizes")

    def test_wrong_function_is_caught_with_a_real_input(self):
        fail = self.fails("max_wrong")
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative list breaks it
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertIn("exists", fail["clause"])

    def test_division_rounds_towards_zero(self):
        fail = self.fails("floor_wrong")
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertNotEqual(a // b, int(a / b))
        self.assertEqual(fail["outcome"], "returns %d" % int(a / b))

    def test_silent_wraparound_is_a_contract_violation(self):
        fail = self.fails("cube")
        n = fail["inputs"]["n"]
        self.assertFalse(-2 ** 62 <= n ** 3 < 2 ** 62)      # the exact value does not fit 63 bits
        self.assertEqual(fail["outcome"], "returns %d" % ((n ** 3 + 2 ** 62) % 2 ** 63 - 2 ** 62))

    def test_addition_wraps_at_the_limit_of_the_type(self):
        from ap.engine import langtest
        lang, spec = langtest.LANGUAGES["ocaml"], specs(OCAML)["add"]
        got = langtest.test(lang, OCAML, "add", spec, given=[[2 ** 62 - 2, 1], [2 ** 62 - 1, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": 2 ** 62 - 1, "b": 1})
        self.assertEqual(got["failure"]["outcome"], "returns -4611686018427387904")
        self.assertEqual(got["failure"]["clause"], "result == a + b")
        # an input that is not an OCaml int is not run as another one
        self.assertEqual(langtest.test(lang, OCAML, "add", spec, given=[[2 ** 62, 1]])["ran"], 0)
        self.fails("add")                                   # found near the limit

    def test_failures_of_the_runtime(self):
        fail = self.fails("pick")
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
        self.assertIn("index out of bounds", fail["outcome"])
        self.assertIsNone(fail["clause"])
        fail = self.fails("unguarded")
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertIn("Division_by_zero", fail["outcome"])
        fail = self.fails("partial")
        self.assertGreater(fail["inputs"]["n"], 3)
        self.assertIn("Pattern matching failed", fail["outcome"])
        fail = self.fails("asserts")
        self.assertEqual(fail["inputs"]["n"], 5)
        self.assertIn("Assertion failed", fail["outcome"])
        fail = self.fails("depth")
        self.assertGreaterEqual(fail["inputs"]["n"], 0)
        self.assertRegex(fail["outcome"], "(?i)stack.overflow")

    def test_exceptions_of_library_code_are_failures(self):
        fail = self.fails("first")
        self.assertEqual(fail["inputs"]["xs"], [])
        self.assertIn('Failure("hd")', fail["outcome"])
        self.assertIn("int_of_string", self.fails("parse")["outcome"])
        fail = self.fails("lookup")
        self.assertNotIn(fail["inputs"]["key"], (1, 2))
        self.assertIn("Not_found", fail["outcome"])
        self.assertEqual(self.fails("after_a_caught_one")["inputs"]["n"], 1)
        self.assertEqual(self.fails("passed_on")["inputs"]["n"], 1)         # through a handler that does not match

    def test_an_exception_of_the_functions_own_is_declining(self):
        self.passes("declines")
        self.passes("declines_custom")
        self.refused("always_declines", "on every input")

    def test_an_exception_raised_again_is_not_judged(self):
        self.refused("again", "cannot be told apart", run_file(RERAISED))

    def test_arrays_are_changed_and_old_is_the_entry_value(self):
        self.passes("double_all")
        fail = self.fails("bump_wrong")
        xs = fail["inputs"]["xs"]
        self.assertGreater(len(xs), 0)
        if len(xs) > 1:
            self.assertIn("leaves xs = [%s" % xs[0], fail["outcome"])

    def test_strings_and_floats(self):
        self.passes("backwards")
        self.passes("twice")
        from ap.engine import langtest
        lang, spec = langtest.LANGUAGES["ocaml"], specs(OCAML)
        got = langtest.test(lang, OCAML, "add_floats", spec["add_floats"], given=[[0.5, 0.25], [0.1, 0.2]])
        self.assertEqual(got["failure"]["inputs"], {"a": 0.1, "b": 0.2})        # the sum is rounded
        got = langtest.test(lang, OCAML, "backwards", spec["backwards"], given=[["a\u00e9\n\"", True]])
        self.assertIsNone(got["failure"])                                       # a string is its bytes
        self.assertEqual(got["ran"], 1)

    def test_functions_that_cannot_be_called(self):
        self.refused("length_any", "polymorphic")
        self.refused("labelled", "labelled argument")
        self.refused("optional", "optional argument")
        self.refused("untyped", "write its type")
        self.refused("no_result", "the result")
        self.refused("some", "int option")
        self.refused("make_module", "module argument")

    def test_a_clause_that_is_never_evaluated_is_not_reported_as_held(self):
        self.refused("past_end", "could not be evaluated on any input")

    def test_nothing_that_reaches_outside_or_keeps_state_is_run(self):
        self.refused("reads", "not run on generated inputs", run_file(OUTSIDE))
        for text in (COUNTER, HIDDEN, IN_MODULE, WRITTEN_TABLE):
            self.refused("counts", "not run on generated inputs", run_file(text))


class OCamlReader(unittest.TestCase):
    """The signature reader needs no OCaml."""

    def test_contracts_are_found_with_the_line_numbers_of_the_reader(self):
        got = specs(OCAML)
        self.assertEqual(got["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(got["max_wrong"]["requires"], ["len(xs) > 0"])     # above the (* val ... *) line
        self.assertEqual(len(got["max_of"]["ensures"]), 2)

    def test_the_added_comment_form_changes_nothing_for_other_languages(self):
        from ap.engine import project
        for text, lang in (("# requires: n > 0\n# ensures: result == n * (n)\ndef f(n: int) -> int:\n    return n\n", "python"),
                           ("/* ensures: result == n */\nint f(int n) { return n; }\n", "c")):
            with mock.patch.multiple(project, **{k: re.compile(p) for k, p in PATTERNS.items()}):
                changed = project.source_specs(text, lang)
            self.assertEqual(changed, project.source_specs(text, lang))
            self.assertIn("f", changed)

    def test_signatures(self):
        from ap.engine.langplugins.ocaml import LANGUAGE
        got = {f["name"]: f for f in LANGUAGE.functions(OCAML)}
        self.assertEqual(got["clamp"]["params"], [("x", "int"), ("lo", "int"), ("hi", "int")])
        self.assertEqual(OCAML.split("\n")[got["clamp"]["line"] - 1][:9], "let clamp")
        self.assertEqual(got["add"]["params"], [("a", "int"), ("b", "int")])
        self.assertEqual(got["max_wrong"]["params"], [("xs", "int list")])
        self.assertNotIn("limit", got)                                      # a value, not a function
        text = "(* let hidden (x : int) : int = x *)\nlet s = \"\nlet no (x : int) : int = x\"\nlet twice' (x : (int list) array)\n  : int = 1\nlet twice (x : int) : int = x\nlet twice (x : int) : int = x + 1\n"
        got = LANGUAGE.functions(text)
        self.assertEqual([f["name"] for f in got], ["twice'", "twice", "twice"])
        self.assertEqual(LANGUAGE.kind(got[0]["params"][0][1]), "list:list:int")
        self.assertIn("defined more than once", got[1]["params"][0][0])
        self.assertIsNone(LANGUAGE.kind("intlist"))


if __name__ == "__main__":
    unittest.main()
