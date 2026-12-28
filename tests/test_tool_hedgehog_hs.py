"""Hedgehog as a chosen method for Haskell: a test, never a proof; a failure is confirmed by running the real function.
`Shared` holds the probes that test_tool_smallcheck.py and test_tool_falsify.py answer too."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.langplugins import haskell
from ap.engine.toolplugins import hedgehog_hs

SOURCE = '''module Demo (addInt) where
import Data.List (sort)

-- ensures: result == a + b
addInt :: Int -> Int -> Int
addInt a b = a + b

-- wrong for the smallest Int only
-- ensures: result >= 0
size :: Int -> Int
size n = abs n

-- requires: len(xs) > 0
-- ensures: forall(k, 0, len(xs), result >= xs[k])
biggest :: [Int] -> Int
biggest xs = last (sort xs)

-- ensures: len(result) == len(xs)
cap :: [Integer] -> [Integer]
cap xs = take 3 xs

-- requires: x > 5 && x < 3
-- ensures: result == 77
never :: Integer -> Integer
never x = x

-- ensures: result == a // 0
clauseZero :: Integer -> Integer
clauseZero a = a

-- ensures: result == 1
spin :: Integer -> Integer
spin x = if x == 7 then spin x else 1

-- requires: x >= 0
-- ensures: result == x
decl :: Integer -> Integer
decl x = if x == 3 then error "invalid argument: three" else x

-- ensures: len(result) == len(s) + len(ds) + len(bs)
mixed :: String -> [Double] -> [[Bool]] -> Bool -> [Int]
mixed s ds bs b = map (const (if b then 1 else 0)) s ++ map (const 2) ds ++ map length bs

-- ensures: result == zz
unknown :: Integer -> Integer
unknown x = x
'''


class Shared:
    tool = None

    def ask(self, name, source=SOURCE, **options):
        return self.tool.check(source, "haskell", name, haskell.contracts(source)[name], options)

    def failure(self, name, **more):
        got = self.ask(name, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]["inputs"]

    def through_the_project(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\n%s ::" % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Demo.hs").write_text("module Demo where\nimport Data.List (sort)\n\n%s\n" % part, encoding="utf-8")
            return project.check_file(d, "Demo.hs", fresh=True, backend=self.tool.name)["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", self.tool.name), f)
        self.assertIn("not a proof", f["reason"])

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("size")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"n": -2 ** 63})

    def test_a_wraparound_is_found(self):
        i = self.failure("addInt")
        self.assertFalse(-2 ** 63 <= i["a"] + i["b"] < 2 ** 63)

    def test_the_smallest_failure(self):
        self.assertEqual(self.failure("cap"), {"xs": [0, 0, 0, 0]})

    def test_what_was_not_run_is_not_called_tested(self):
        for name, words in (("never", "no generated input satisfied"), ("clauseZero", "could not be evaluated"),
                            ("spin", "did not finish in 5 seconds")):
            with self.subTest(name):
                got = self.ask(name)
                self.assertEqual(got["status"], "inconclusive", got)
                self.assertIn(words, got["reason"])

    def test_a_failure_among_calls_that_do_not_return(self):
        source = "-- ensures: result <= 3\nf :: Integer -> Integer\nf x = if x > 3 && x < 1000 && odd x then f x else x\n"
        got = self.ask("f", source)
        # either such a call came first and nothing is claimed, or the failure is kept although shrinking met them
        self.assertIn(got["status"], ("inconclusive", "potential_counterexample"))
        if got["status"] == "potential_counterexample":
            self.assertGreater(got["failures"][0]["inputs"]["x"], 3)

    def test_declined_inputs_are_not_counted(self):
        got = self.ask("decl")
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertGreater(got["declined"], 0)

    def test_every_type(self):
        got = self.ask("mixed")
        self.assertEqual(got["status"], "tested_no_violation", got)

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(self.ask("unknown"))
        for source in ("import System.IO\n\n-- ensures: result >= 0\nf :: Int -> Int\nf x = 1\n",
                       "{-# LANGUAGE CPP #-}\n-- ensures: result >= 0\nf :: Int -> Int\nf x = 1\n",
                       "import ApQ\n\n-- ensures: result >= 0\nf :: Int -> Int\nf x = 1\n"):
            self.assertIsNone(self.ask("f", source))

    def test_names_with_another_meaning(self):
        got = self.ask("f", "import Prelude hiding (Int)\ntype Int = Integer\n\n-- ensures: result == a + 1\nf :: Int -> Int\nf a = a + 1\n")
        self.assertIn(got and got["status"], (None, "inconclusive"))
        # the real function uses the file's own `length`; the clause means what it always means
        got = self.failure("f", source="import Prelude hiding (length)\n\n-- ensures: result == len(xs)\nf :: [Int] -> Int\nf xs = length xs\n\n"
                                       "length :: [Int] -> Int\nlength _ = 0\n")
        self.assertGreater(len(got["xs"]), 0)

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = self.tool.DRIVER
        try:
            for a, b in self.BREAK:
                self.tool.DRIVER = old.replace(a, b)
                self.assertNotEqual(old, self.tool.DRIVER)
                self.assertEqual(self.ask("cap")["status"], "inconclusive", (a, b))
        finally:
            del self.tool.DRIVER            # the class's own again
        self.assertEqual(old, self.tool.DRIVER)


@unittest.skipUnless(hedgehog_hs.BACKEND.detect(), "Hedgehog is not installed")
class TestHedgehog(Shared, unittest.TestCase):
    tool = hedgehog_hs.BACKEND
    BREAK = (("  st <- ApD.new nEns\n", "  st <- ApD.new nEns\n  _ <- ioError (userError \"broken\")\n"),
             (">> H.failure", ">> pure ()"), ("run seed wanted", "run does not compile"))

    def test_the_number_of_inputs(self):
        got = self.ask("biggest")
        self.assertEqual(got["executions"], 1000)
        self.assertIn("1000 generated inputs", got["reason"])
        self.assertEqual(got, self.ask("biggest"))          # the seed is fixed


if __name__ == "__main__":
    unittest.main()
