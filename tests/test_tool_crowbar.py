"""Crowbar as a chosen method for OCaml: a test, never a proof; a failure is confirmed by running the real function.
`Shared` holds the probes that test_tool_monolith.py answers too."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
from ap.engine import project
from ap.engine.toolplugins import crowbar
from test_tool_qcheck import SOURCE

CONTRACT = "(* ensures: result == a + b *)\n"


class Shared:
    tool = None

    def ask(self, name, requires=(), ensures=(), source=SOURCE, **options):
        return self.tool.check(source, "ocaml", name, {"requires": list(requires), "ensures": list(ensures)}, options)

    def with_each(self, seconds, *args, **more):
        """With a shorter limit for one call: the calls that meet it here would never return."""
        self.tool.EACH = seconds
        try:
            return self.ask(*args, **more)
        finally:
            del self.tool.EACH          # the class's own again

    def failure(self, *args, **more):
        got = self.ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]["inputs"]

    def through_the_project(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\nlet %s " % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "unit.ml").write_text(part + "\n", encoding="utf-8")
            return project.check_file(d, "unit.ml", fresh=True, backend=self.tool.name)["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", self.tool.name), f)
        self.assertEqual(f["backend"]["examples"], 1000)
        self.assertIn("1000 distinct generated inputs", f["reason"])
        self.assertIn("not from coverage", f["reason"])
        self.assertIn("Not a proof", f["reason"])

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("size")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"n": -2 ** 62})

    def test_wrong_functions(self):
        i = self.failure("add", [], ["result == a + b"])
        self.assertFalse(-2 ** 62 <= i["a"] + i["b"] < 2 ** 62)
        self.assertGreater(len(self.failure("cap", [], ["len(result) == len(xs)"])["xs"]), 7)
        self.assertEqual(self.failure("head", [], ["result == xs[0]"]), {"xs": []})
        self.assertEqual(self.failure("f", [], ["result == 1"], source="let f (n : int) : int = if n = 4711 then 0 else 1\n"), {"n": 4711})

    def test_a_changed_argument(self):
        got = self.ask("bump", [], ["forall(k, 0, len(xs), xs[k] == old(xs)[k] + 1 || old(xs)[k] == 4611686018427387903)"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        rows = self.failure("clear", [], ["result == 0"])["rows"]
        self.assertGreater(len(rows), 1)
        got = self.ask("clear", ["len(rows) < 2"], ["forall(k, 0, len(rows), forall(j, 0, len(rows[k]), rows[k][j] == 0))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])

    def test_the_seed_is_fixed(self):
        self.assertEqual(self.ask("biggest", ["len(xs) > 0"], ["result >= xs[0]"]), self.ask("biggest", ["len(xs) > 0"], ["result >= xs[0]"]))

    def test_declined_inputs_are_not_counted(self):
        got = self.ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("never", ["n > 5 && n < 3"], ["result == 12345"]), "none was both accepted"),
                            (("no_value", [], ["result == n // 0"]), "had no value"),
                            (("endless", [], ["result == n"]), "did not return")):
            got = self.with_each(2, *args)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(words, got["reason"])

    def test_a_call_too_large_to_run_is_named(self):
        source = "let f (n : int) : int = let s = ref 0 in for i = 1 to n do s := !s + i * i mod 7 done; if !s < 0 then -1 else n\n"
        got = self.with_each(2, "f", ["n >= 0"], ["result == n"], source=source)
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertRegex(got["reason"], r"A call with n = \d+ did not return in 2 seconds, so the run was made again with integers between -100 and 100 only")

    def test_what_the_function_prints_is_not_an_answer(self):
        self.failure("noisy", [], ["result != 3"])
        self.assertEqual(self.ask("noisy", [], ["result == n"])["status"], "tested_no_violation")

    def test_every_type(self):
        got = self.ask("mixed", [], ["result == (len(s) == 0 || b || x == x)"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])

    def test_names_with_another_meaning(self):
        for text in ("type int = string\n" + CONTRACT + "let f (a : int) (b : int) : int = a ^ b\n",
                     "type 'a list = 'a array\n(* ensures: result == a *)\nlet f (a : int list) : int list = a\n",
                     "let f (a : int) (b : int) : int = Crowbar.fail \"x\"\n", "let f (a : int) (b : int) : int = Monolith.Gen.byte ()\n"):
            got = self.ask("f", [], ["result == a"], source=text)
            self.assertIn(got and got["status"], (None, "inconclusive"), text)
        # these keep the types: the real function is run, and the clause means what it always means
        self.failure("f", [], ["result == a + b"], source="let ( + ) = ( - )\nlet f (a : int) (b : int) : int = a + b\n")
        self.failure("f", [], ["result == a + b"], source="module Crowbar = struct let fail _ = () let add_test _ = () end\nmodule Monolith = struct let run _ = () end\n"
                                                          "let ap_ask () = \"held\"\nlet ap_over = true\nlet f (a : int) (b : int) : int = a - b\n")
        self.failure("f", [], ["result == len(xs)"], source="module List = struct let length _ = 0 end\nlet f (xs : int list) : int = List.length xs\n")

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(self.ask("unknown", [], ["result == zz"]))
        self.assertIsNone(self.ask("unknown"))
        for body in ("Sys.command \"true\" + n", "Array.length Sys.argv", "Random.int 3 + n"):
            self.assertIsNone(self.ask("f", [], ["result >= 0"], source="let f (n : int) : int = %s\n" % body))
        got = self.ask("f", [], ["result >= 0"], source="let k = ref 0\nlet f (n : int) : int = incr k; !k\n")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("state", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        self.failure("size", [], ["result >= 0"])           # unbroken, it fails on this
        old = self.tool.DRIVE
        try:
            for change in self.BREAK:
                self.tool.DRIVE = old.replace(*change)
                self.assertNotEqual(old, self.tool.DRIVE)
                self.assertEqual(self.ask("size", [], ["result >= 0"])["status"], "inconclusive", change)
        finally:
            del self.tool.DRIVE         # the class's own again


@unittest.skipUnless(crowbar.BACKEND.detect(), "Crowbar is not installed")
class TestCrowbar(Shared, unittest.TestCase):
    tool = crowbar.BACKEND
    BREAK = (("let () = Crowbar.add_test", "let () = exit 0\nlet () = Crowbar.add_test"), ("let () = Crowbar.add_test", "let () = failwith \"broken\"\nlet () = Crowbar.add_test"),
             ('| "failed" -> Crowbar.fail "the contract does not hold"', '| "failed" -> ()'), ('"held" -> ()', '"held" -> Crowbar.fail "x"'),
             ("let ap_law", "let does not compile"))


if __name__ == "__main__":
    unittest.main()
