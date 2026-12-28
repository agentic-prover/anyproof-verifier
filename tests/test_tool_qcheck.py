"""QCheck as a chosen method for OCaml: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import qcheck

SOURCE = '''(* requires: len(xs) > 0 *)
(* ensures: exists(k, 0, len(xs), xs[k] == result) *)
(* ensures: forall(k, 0, len(xs), xs[k] <= result) *)
let biggest (xs : int list) : int = List.fold_left max (List.hd xs) xs

(* wrong for lists longer than the first tester makes *)
(* ensures: len(result) == len(xs) *)
let cap (xs : int list) : int list = List.filteri (fun i _ -> i < 7) xs

(* ensures: result == a + b *)
let add (a : int) (b : int) : int = a + b

(* the smallest int has no absolute value *)
(* ensures: result >= 0 *)
let size (n : int) : int = abs n

(* ensures: forall(k, 0, len(xs), xs[k] == old(xs)[k] + 1 || old(xs)[k] == 4611686018427387903) *)
let bump (xs : int array) : unit = Array.iteri (fun i x -> xs.(i) <- x + 1) xs

(* ensures: result == 0 *)
let clear (rows : int array list) : int = List.iter (fun r -> Array.fill r 0 (Array.length r) 0) rows; if List.length rows > 1 then 1 else 0

(* ensures: result == xs[0] *)
let head (xs : int list) : int = List.hd xs

(* ensures: result >= 0 *)
let root (n : int) : int = if n < 0 then invalid_arg "negative" else n

(* requires: n > 5 && n < 3 *)
(* ensures: result == 12345 *)
let never (n : int) : int = n

(* ensures: result == n // 0 *)
let no_value (n : int) : int = n

(* ensures: result == n *)
let endless (n : int) : int = if n = 7 then (while true do () done; n) else n

(* ensures: result == n *)
let noisy (n : int) : int = print_endline "=passed"; prerr_endline "=passed"; print_endline "!"; n

(* ensures: result == zz *)
let unknown (n : int) : int = n

(* ensures: result == (len(s) == 0 || b || x == x) *)
let mixed (s : string) (b : bool) (x : float) (ys : string list) : bool = ignore ys; s = "" || b || x = x
'''


def ask(name, requires=(), ensures=(), source=SOURCE, **options):
    return qcheck.BACKEND.check(source, "ocaml", name, {"requires": list(requires), "ensures": list(ensures)}, options)


@unittest.skipUnless(qcheck.BACKEND.detect(), "QCheck is not installed")
class TestQCheck(unittest.TestCase):
    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def through_the_project(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\nlet %s " % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "unit.ml").write_text(part + "\n", encoding="utf-8")
            return project.check_file(d, "unit.ml", fresh=True, backend="qcheck")["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "qcheck"), f)
        self.assertEqual(f["backend"]["examples"], 1000)
        self.assertIn("1000 distinct generated inputs", f["reason"])
        self.assertIn("not a proof", f["reason"].lower())

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("size")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"n": -2 ** 62})

    def test_failures_are_shrunk(self):
        self.assertEqual(len(self.failure("cap", [], ["len(result) == len(xs)"])["inputs"]["xs"]), 8)
        self.assertEqual(self.failure("head", [], ["result == xs[0]"])["inputs"], {"xs": []})

    def test_a_wraparound_is_found(self):
        i = self.failure("add", [], ["result == a + b"])["inputs"]
        self.assertFalse(-2 ** 62 <= i["a"] + i["b"] < 2 ** 62)

    def test_a_changed_argument(self):
        got = ask("bump", [], ["forall(k, 0, len(xs), xs[k] == old(xs)[k] + 1 || old(xs)[k] == 4611686018427387903)"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        # the reported input is the one before the call, with its numbers still there or shrunk by QCheck itself
        self.assertEqual(self.failure("clear", [], ["result == 0"])["inputs"], {"rows": [[], []]})

    def test_declined_inputs_are_not_counted(self):
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("never", ["n > 5 && n < 3"], ["result == 12345"]), "none was both accepted"),
                            (("no_value", [], ["result == n // 0"]), "had no value"),
                            (("endless", [], ["result == n"]), "did not return")):
            got = ask(*args)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(words, got["reason"])

    def test_what_the_function_prints_is_not_an_answer(self):
        self.failure("noisy", [], ["result != 3"])
        self.assertEqual(ask("noisy", [], ["result == n"])["status"], "tested_no_violation")

    def test_every_type(self):
        got = ask("mixed", [], ["result == (len(s) == 0 || b || x == x)"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])

    def test_names_with_another_meaning(self):
        contract = "(* ensures: result == a + b *)\n"
        for text in ("type int = string\n" + contract + "let f (a : int) (b : int) : int = a ^ b\n",
                     "type int = Int64.t\n" + contract + "let f (a : int) (b : int) : int = Int64.add a b\n",
                     "type 'a list = 'a array\n(* ensures: result == a *)\nlet f (a : int list) : int list = a\n"):
            got = ask("f", [], ["result == a"], source=text)
            self.assertIn(got and got["status"], (None, "inconclusive"), text)
        # these keep the types: the real function is run, and the clause means what it always means
        self.failure("f", [], ["result == a + b"], source="let ( + ) = ( - )\nlet f (a : int) (b : int) : int = a + b\n")
        self.failure("f", [], ["result == len(xs)"], source="module List = struct let length _ = 0 end\nlet f (xs : int list) : int = List.length xs\n")

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(ask("unknown", [], ["result == zz"]))
        self.assertIsNone(ask("unknown"))
        self.assertIsNone(ask("f", [], ["result >= 0"], source="let f (n : int) : int = Sys.command \"true\" + n\n"))
        got = ask("f", [], ["result >= 0"], source="let k = ref 0\nlet f (n : int) : int = incr k; !k\n")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("state", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        self.failure("size", [], ["result >= 0"])           # unbroken, it fails on this
        old = qcheck.DRIVE
        try:
            for change in (("let () =\n", "let () = exit 0\nlet () =\n"), ("let () =\n", "let () = failwith \"broken\"\nlet () =\n"),
                           ('| "failed" -> false', '| "failed" -> true'), ("let ap_law", "let does not compile")):
                qcheck.DRIVE = old.replace(*change)
                self.assertNotEqual(old, qcheck.DRIVE)
                self.assertEqual(ask("size", [], ["result >= 0"])["status"], "inconclusive", change)
        finally:
            qcheck.DRIVE = old


if __name__ == "__main__":
    unittest.main()
