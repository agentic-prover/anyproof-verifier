"""QuickCheck as a plug-in: a test and never a proof; a failure is confirmed by running the real function.
Haskell's own tester (200 small inputs) runs first; a tested result is reopened for the tool that was named."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project, testing
from ap.engine.langplugins import haskell
from ap.engine.toolplugins import quickcheck

SOURCE = '''module Demo (addInt) where
import Data.List (sort)

-- ensures: result == a + b
addInt :: Int -> Int -> Int
addInt a b = a + b

-- wrong for lists longer than the first tester makes
-- ensures: len(result) == len(xs)
cap :: [Int] -> [Int]
cap xs = take 12 xs

-- requires: len(xs) > 0
-- ensures: forall(k, 0, len(xs), result >= xs[k])
biggest :: [Int] -> Int
biggest xs = last (sort xs)

-- ensures: len(result) == len(arg1)
dropBig :: [Integer] -> [Integer]
dropBig [] = []
dropBig (x:xs) = if x > 40 then xs else x : dropBig xs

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

-- ensures: result == s
str :: String -> String
str s = if length s > 3 && head s == 'q' then "" else s

-- ensures: result == zz
unknown :: Integer -> Integer
unknown x = x
'''


def ask(name, source=SOURCE, **options):
    return quickcheck.BACKEND.check(source, "haskell", name, haskell.contracts(source)[name], options)


@unittest.skipUnless(quickcheck.BACKEND.detect(), "QuickCheck is not installed")
class TestQuickCheck(unittest.TestCase):
    def check(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\n%s ::" % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Demo.hs").write_text("module Demo where\nimport Data.List (sort)\n\n%s\n" % part, encoding="utf-8")
            found = project.check_file(d, "Demo.hs", fresh=True, backend="quickcheck")["functions"]
        return next(f for f in found if f["name"] == name)

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.check("biggest")
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual(f["backend"]["tool"], "quickcheck")
        self.assertEqual(f["backend"]["executions"], 1000)
        self.assertIn("1000 generated inputs", f["reason"])
        self.assertIn("not a proof", f["reason"])

    def test_a_failure_is_found_and_confirmed(self):
        # Haskell's own inputs may find this failure first; here QuickCheck has to
        with mock.patch.object(testing, "add", lambda res, *a: res):
            f = self.check("cap")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["backend"]["tool"], "quickcheck")
        self.assertEqual(len(f["universal"]["failures"][0]["inputs"]["xs"]), 13)          # the shortest one there is

    def test_a_wraparound_is_found(self):
        got = ask("addInt")
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertFalse(-2 ** 63 <= inputs["a"] + inputs["b"] < 2 ** 63, got)      # so the real sum wraps

    def test_failures_are_shrunk(self):
        got = ask("dropBig")
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertEqual(got["failures"][0]["inputs"], {"arg1": [41]})
        got = ask("str")
        s = got["failures"][0]["inputs"]["s"]
        self.assertTrue(len(s) == 4 and s[0] == "q", got)

    def test_what_was_not_run_is_not_called_tested(self):
        for name, words in (("never", "no generated input satisfied"), ("clauseZero", "could not be evaluated"),
                            ("spin", "did not finish in 5 seconds")):
            with self.subTest(name):
                got = ask(name)
                self.assertEqual(got["status"], "inconclusive", got)
                self.assertIn(words, got["reason"])

    def test_declined_inputs_are_not_counted(self):
        got = ask("decl")
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertGreater(got["declined"], 0)

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(ask("unknown"))
        self.assertNotEqual((self.check("unknown").get("backend") or {}).get("tool"), "quickcheck")
        source = "import System.IO\n\n-- ensures: result >= 0\nf :: Int -> Int\nf x = 1\n"
        self.assertIsNone(ask("f", source))

    def test_the_seed_is_fixed(self):
        self.assertEqual(ask("dropBig"), ask("dropBig"))


if __name__ == "__main__":
    unittest.main()
