"""Haskell is tested against its contracts, not proved. Each tested function is one ghc run of
about half a second, so the main file below is checked once and its results are shared."""
import re
import unittest

from ap.engine import langtest
from ap.engine.backends import find_tool
from ap.engine.langplugins import haskell

HS_FILE = r'''{-# LANGUAGE BangPatterns #-}
module Demo (clamp) where

import Data.List (sort)
import qualified Data.Char as C

-- requires: lo <= hi
-- ensures: result >= lo && result <= hi
-- ensures: (x >= lo && x <= hi) ==> result == x
clamp :: Int -> Int -> Int -> Int
clamp x lo hi
  | x < lo = lo
  | x > hi = hi
  | otherwise = x

-- requires: len(xs) > 0
-- ensures: forall(k, 0, len(xs), xs[k] <= result)
-- ensures: exists(k, 0, len(xs), xs[k] == result)
maxOf :: [Int] -> Int
maxOf xs = foldr max (head xs) xs

-- requires: len(xs) > 0
-- ensures: forall(k, 0, len(xs), xs[k] <= result)
-- ensures: exists(k, 0, len(xs), xs[k] == result)
maxWrong :: [Int] -> Int
maxWrong xs = foldr max 0 xs

-- ensures: forall(k, 0, len(xs), xs[k] <= result)
biggest :: [Int] -> Int
biggest xs = maximum xs

-- ensures: result == a * a * b
mulSq :: Int -> Int -> Int
mulSq a b = a * a * b

-- ensures: result == a * a * b
mulSqZ :: Integer -> Integer -> Integer
mulSqZ a b = a * a * b

-- The list has the right length whatever is in it: the division by zero sits in an element
-- that nothing has evaluated when the function returns.
-- ensures: len(result) == len(xs)
lazyDiv :: [Int] -> [Int]
lazyDiv xs = map (100 `div`) xs

-- ensures: result == n
-- ensures: result >= 0
declines :: Int -> Int
declines n
  | n < 0 = error "invalid argument: n is negative"
  | otherwise = n

-- ensures: result == arg1
partial :: Int -> Int
partial 0 = 0
partial 1 = 1

-- ensures: len(result) == len(s)
-- ensures: len(s) > 0 ==> result[len(s) - 1] == s[0]
-- ensures: all(len(w) >= 0 for w in ws) and (d >= 0.0 or d < 0)
back :: String -> [[String]] -> Double -> Bool -> String
back s ws d b = if b then reverse s else reverse (filter (\c -> C.ord c >= 0) s)

-- ensures: result == sort
poly :: Ord a => [a] -> [a]
poly = sort

-- ensures: result > x
noSignature x = x + 1
'''

HS_OUTSIDE = '''import System.IO

-- ensures: result >= 0
size :: String -> IO Int
size path = fmap length (readFile path)
'''

HS_SLOW = '''-- ensures: result == 0
spin :: Int -> Int
spin n = if n == 0 then 0 else spin n
'''

HS_SIGNATURES = '''
module M where
f1 :: [[Double]] -> [Char] -> Integer
   -> Bool        -- the signature goes on
f1 xss s n = True

gcd' :: Int -> Int -> Int
gcd' a 0 = a
gcd' a b = gcd' b (a `mod` b)

mixed :: Int -> Int -> Int
mixed a 0 = a
mixed 0 b = b
mixed p q = p

asPat :: [Int] -> Bool -> Int
asPat all'@(x:_) !flag = x
asPat _ _ = 0

pointFree :: [Int] -> Int
pointFree = sum

limit :: Int
limit = 3

maybeIn :: Maybe Int -> Int
maybeIn m = 0

higher :: (Int -> Int) -> Int -> Int
higher f x = f x

tupled :: (Int, Int) -> Int
tupled p = 0

data Box = Box { size :: Int }

record :: Box -> Int
record b = 0

boxed :: Int -> Box
boxed n = Box n

action :: Int -> IO ()
action n = return ()

generic :: a -> Int
generic x = 1

pairs :: Int -> Maybe (Integer, [String])
pairs result = Nothing
  where helper :: Int -> Int
        helper k = k
'''


def specs(text):
    """The contracts of a file. `project.source_specs` is used once it reads `--` comments; until
    then the plug-in's own reader of the same comment lines."""
    from ap.engine import project
    return project.source_specs(text, "haskell") or haskell.contracts(text)


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "haskell", specs(text), 4000)
    return {f["name"]: f for f in report["functions"]}


class HaskellReader(unittest.TestCase):
    """The signature reader needs no compiler."""

    def test_contract_comments_are_found_above_the_signature_line(self):
        from ap.engine import project
        got = haskell.contracts(HS_FILE)
        self.assertEqual(got["clamp"]["requires"], ["lo <= hi"])
        self.assertEqual(len(got["clamp"]["ensures"]), 2)
        self.assertEqual(got["maxOf"]["requires"], ["len(xs) > 0"])
        self.assertEqual(got["mulSq"], {"ensures": ["result == a * a * b"]})
        self.assertEqual(got["lazyDiv"], {"ensures": ["len(result) == len(xs)"]})     # other comment lines in between
        lines = HS_FILE.split("\n")
        top = {f["name"]: f for f in langtest.LANGUAGES["haskell"].functions(HS_FILE)}
        self.assertEqual(lines[top["clamp"]["line"] - 1], "clamp :: Int -> Int -> Int -> Int")
        self.assertEqual(lines[top["noSignature"]["line"] - 1], "noSignature x = x + 1")
        # The shared reader finds the same contracts as soon as its comment pattern knows `--`
        # (project.CLAUSE, project.RAISES and project.LEAD); before that it finds none.
        self.assertIn(project.source_specs(HS_FILE, "haskell"), ({}, got))

    def test_signatures(self):
        lang = langtest.LANGUAGES["haskell"]
        got = {f["name"]: f for f in lang.functions(HS_SIGNATURES)}
        kinds = lambda n: [lang.kind(t) if t else None for _, t in got[n]["params"]]
        names = lambda n: [p for p, _ in got[n]["params"]]
        self.assertEqual(kinds("f1"), ["list:list:float", "str", "int"])
        self.assertEqual(names("f1"), ["xss", "s", "n"])
        self.assertEqual(got["f1"]["ret"], "Bool")
        self.assertEqual(names("gcd'"), ["a", "b"])                 # a literal pattern does not hide the name
        self.assertEqual(names("mixed"), ["arg1", "arg2"])          # the equations disagree: positions
        self.assertEqual(names("asPat"), ["all'", "flag"])
        self.assertEqual(names("pointFree"), ["arg1"])
        self.assertNotIn("limit", got)                              # a constant is not a function
        self.assertNotIn("helper", got)                             # nor is a local definition
        self.assertNotIn("size", got)                               # nor a record field
        for name, word in (("maybeIn", "Maybe"), ("higher", "function parameter"), ("tupled", "tuple"),
                           ("record", "Box"), ("boxed", "result of type Box"), ("action", "IO"),
                           ("generic", "type variable a"), ("pairs", "clauses use themselves")):
            self.assertIn(None, kinds(name), name)
            self.assertIn(word, " ".join(names(name)), name)

    @unittest.skipUnless(find_tool("ghc"), "ghc is not installed")
    def test_only_a_short_list_of_imports_and_pragmas_is_run(self):
        lang = langtest.LANGUAGES["haskell"]
        body = "-- ensures: result == x\nf :: Int -> Int\nf x = x\n"
        for head in ("import System.IO.Unsafe (unsafePerformIO)\n", "import qualified Data.IORef as R\n",
                     "import Debug.Trace\n", "import Data.List.NonEmpty\n", "{-# LANGUAGE TemplateHaskell #-}\n",
                     "{-# LANGUAGE BangPatterns, CPP #-}\n", "{-# OPTIONS_GHC -F -pgmF ./run #-}\n",
                     "foreign import ccall \"exit\" c_exit :: Int -> Int\n", "main :: IO ()\nmain = return ()\n",
                     "main = undefined\n", "import Foreign.Ptr\n", "import Control.Concurrent.MVar\n"):
            got = langtest.test(lang, head + body, "f", {"ensures": ["result == x"]})
            self.assertIn("not run on generated inputs", got.get("skipped", ""), head)
        for head in ("import Data.List\n", "import qualified Data.Bits as B\n", "import Prelude hiding (map)\n",
                     "{-# LANGUAGE BangPatterns, LambdaCase #-}\nimport Data.Maybe (fromMaybe)\n",
                     "{-# INLINE f #-}\n"):
            self.assertFalse(any(re.search(p, head + body, re.M) for p in lang.refuse), head)

    def test_clauses_are_printed_over_exact_values(self):
        lang = langtest.LANGUAGES["haskell"]
        show = lambda t: lang.expr(langtest.clause_tree(t), ["a", "xs"])
        self.assertEqual(show("old(a) + 1 == result"), "(ApH.eq (ApH.add a (ApH.int (1))) result)")
        self.assertEqual(show("forall(k, 0, len(xs), xs[k] <= a)"),
                         "(ApH.allR (ApH.int (0)) (ApH.len xs) (\\k -> (ApH.le (ApH.at xs k) a)))")
        with self.assertRaises(langtest.Unreadable):
            show("forall(where, 0, 3, a > 0)")                      # a keyword cannot be bound
        with self.assertRaises(langtest.Unreadable):
            show("unknown > 0")


@unittest.skipUnless(find_tool("ghc"), "ghc is not installed")
class Haskell(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(HS_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation", "maxWrong": "counterexample_confirmed",
            "biggest": "counterexample_confirmed", "mulSq": "counterexample_confirmed", "mulSqZ": "tested_no_violation",
            "lazyDiv": "counterexample_confirmed", "declines": "tested_no_violation", "partial": "counterexample_confirmed",
            "back": "tested_no_violation", "poly": "unsupported", "noSignature": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxOf", "back", "mulSqZ"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [], name)      # every clause was evaluated
            self.assertEqual(f["universal"]["tested"]["ran"], 200)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.got["maxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative list breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")

    def test_runtime_error_is_a_failure(self):
        fail = self.got["biggest"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["xs"], [])          # no requires excludes it; `maximum []` is an error
        self.assertIsNone(fail["clause"])
        self.assertIn("empty list", fail["outcome"])
        fail = self.got["partial"]["universal"]["failures"][0]
        self.assertNotIn(fail["inputs"]["arg1"], (0, 1))    # the parameter has no name in the equations
        self.assertIn("PatternMatchFail", fail["outcome"])

    def test_wraparound_is_a_violation(self):
        fail = self.got["mulSq"]["universal"]["failures"][0]
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertFalse(-2 ** 63 <= a * a * b < 2 ** 63)   # the product does not fit Int (64 bits)
        self.assertEqual(fail["clause"], "result == a * a * b")
        wrapped = (a * a * b + 2 ** 63) % 2 ** 64 - 2 ** 63
        self.assertEqual(fail["outcome"], "returns %d" % wrapped)
        # the same function over Integer does not wrap, and the same inputs pass
        self.assertEqual(self.got["mulSqZ"]["status"], "tested_no_violation")

    def test_an_error_hidden_in_an_unevaluated_element_is_found(self):
        fail = self.got["lazyDiv"]["universal"]["failures"][0]
        self.assertIn(0, fail["inputs"]["xs"])
        self.assertIsNone(fail["clause"])
        self.assertIn("divide by zero", fail["outcome"])

    def test_an_error_that_says_invalid_argument_is_declining(self):
        f = self.got["declines"]
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        self.assertEqual(f["universal"]["tested"]["ran"], 200)      # only the cases it accepted are counted

    def test_a_given_case_is_run_as_given(self):
        lang = langtest.LANGUAGES["haskell"]
        spec = specs(HS_FILE)["mulSq"]
        got = langtest.test(lang, HS_FILE, "mulSq", spec, given=[[3037000500, 1]])
        self.assertEqual(got["failure"]["outcome"], "returns %d" % (3037000500 ** 2 - 2 ** 64))
        self.assertIsNone(langtest.test(lang, HS_FILE, "mulSq", spec, given=[[3, -7]])["failure"])
        self.assertIn("does not fit Int", langtest.test(lang, HS_FILE, "mulSq", spec, given=[[2 ** 63, 1]])["skipped"])

    def test_functions_that_cannot_be_called_are_not_run(self):
        self.assertIn("Not tested either", self.got["poly"]["reason"])
        self.assertIn("class constraint", self.got["poly"]["reason"])
        self.assertIn("declare the type signature", self.got["noSignature"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(HS_OUTSIDE)
        self.assertEqual(got["size"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["size"]["reason"])

    def test_a_call_that_does_not_finish_is_named_and_is_not_a_failure(self):
        got = functions(HS_SLOW)["spin"]
        self.assertEqual(got["status"], "unsupported")
        self.assertIn("did not finish in 5 seconds on generated case", got["reason"])
        self.assertIn("n = ", got["reason"])


if __name__ == "__main__":
    unittest.main()
