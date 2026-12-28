"""LiquidHaskell as a plug-in: a proof only of the contract as written, about the integers GHC computes with.
Haskell's own tester runs first; a tested result is reopened for the tool that was named."""
import re
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import backends, project
from ap.engine.langplugins import haskell
from ap.engine.toolplugins import liquidhaskell

SOURCE = r'''module Demo where

-- requires: lo <= hi
-- ensures: result >= lo && result <= hi
-- ensures: (x >= lo && x <= hi) ==> result == x
clamp :: Integer -> Integer -> Integer -> Integer
clamp x lo hi
  | x < lo = lo
  | x > hi = hi
  | otherwise = x

-- ensures: result == a + b
addBig :: Integer -> Integer -> Integer
addBig a b = a + b

-- wraps at 64 bits
-- ensures: result == a + b
addInt :: Int -> Int -> Int
addInt a b = a + b

-- requires: 0 <= a && a <= 1000 && 0 <= b && b <= 1000
-- ensures: result == a + b
addSmall :: Int -> Int -> Int
addSmall a b = a + b

-- ensures: result == 0 - x
negInt :: Int -> Int
negInt x = -x

-- ensures: result == abs(x)
absInt :: Int -> Int
absInt x = abs x

-- requires: x > 5 && x < 3
-- ensures: result == 77
never :: Integer -> Integer
never x = x

-- requires: n >= 0
-- ensures: result >= 1
fact :: Integer -> Integer
fact 0 = 1
fact n = n * fact (n - 1)

-- ensures: result >= 1
factAny :: Integer -> Integer
factAny 0 = 1
factAny n = n * factAny (n - 1)

-- LiquidHaskell's own types accept this wrong one: GHC gives -4
-- requires: x == 7
-- ensures: result == 0 - 3
divWrong :: Integer -> Integer
divWrong x = x `div` (-2)

-- requires: x == 7
-- ensures: result == 0 - 4
divRight :: Integer -> Integer
divRight x = x `div` (-2)

-- requires: x == 0 - 7
-- ensures: result >= 0
remWrong :: Integer -> Integer
remWrong x = x `rem` 2

-- ensures: result == x // 2
half :: Integer -> Integer
half x = x `div` 2

-- ensures: result == tdiv(x, 2)
thalf :: Integer -> Integer
thalf x = x `quot` 2

-- ensures: result == a // b
clauseDiv :: Integer -> Integer -> Integer
clauseDiv a b = 0

-- ensures: result >= 0 || result < 0
divZero :: Integer -> Integer -> Integer
divZero a b = a `div` b

-- ensures: result == 1
partial :: Integer -> Integer
partial 0 = 1

-- ensures: result == 1
throws :: Integer -> Integer
throws x = if x == 123456 then error "no" else 1

-- ensures: result == 0
spin :: Integer -> Integer
spin x = spin x

-- a helper with a wrong contract
-- ensures: result > x
liar :: Integer -> Integer
liar x = x

-- ensures: result > x
useLiar :: Integer -> Integer
useLiar x = liar x

{-@ assume bad :: x:Integer -> {v:Integer | v > x} @-}
{-@ lazy bad @-}
{-@ ignore bad @-}
{-@ LIQUID "--no-termination" @-}
-- ensures: result > x
bad :: Integer -> Integer
bad x = bad x

-- ensures: len(result) == len(arg1)
incAll :: [Integer] -> [Integer]
incAll [] = []
incAll (x:xs) = (x + 1) : incAll xs

-- ensures: len(result) == len(arg1)
incInts :: [Int] -> [Int]
incInts [] = []
incInts (x:xs) = (x + 1) : incInts xs

-- ensures: result == (x > 0 && y > 0)
both :: Integer -> Integer -> Bool
both x y = x > 0 && y > 0

-- ensures: result == 1
undef :: Integer -> Integer
undef x = undefined

-- requires: 0 <= x && x < 10
-- ensures: result == 2 * x + 1
useDouble :: Int -> Int
useDouble x = double x + 1

-- requires: 0 <= x && x < 100
-- ensures: result == 2 * x
double :: Int -> Int
double x = x * 2

-- ensures: result == 1
sneaky :: Integer -> Integer
sneaky x = if "a" == "b" then 0 else 1

-- ensures: result >= 0
mixed :: Int -> Integer
mixed x = 0

-- requires: n >= 0
-- ensures: result == n + acc
-- decreases: n
count :: Integer -> Integer -> Integer
count acc n = if n == 0 then acc else count (acc + 1) (n - 1)

ones :: [Integer]
ones = 1 : ones

-- ensures: result == 1
useOnes :: Integer -> Integer
useOnes x = case ones of { (y:_) -> 1; [] -> 0 }

-- requires: x == 0 - 9223372036854775808
-- ensures: result == x
trick :: Int -> Int
trick x = -1 * x

-- the file's own operator
-- ensures: result == x + x
localOp :: Integer -> Integer
localOp x = x + x where a + b = a * b

-- requires: x == 9223372036854775807
-- ensures: result == x + 1
wrapLocal :: Int -> Int
wrapLocal x = let f y = y + 1 in f x

-- ensures: result == x
mutA :: Integer -> Integer
mutA x = mutB x

mutB :: Integer -> Integer
mutB x = mutA x

-- ensures: result == len(xs)
size :: [Integer] -> Integer
size xs = case xs of { [] -> 0; (_:ys) -> 1 + size ys }

-- ensures: result == a * b
mulInt :: Int -> Int -> Int
mulInt a b = a * b

-- ensures: result >= a && result >= b && (result == a || result == b)
larger :: Int -> Int -> Int
larger a b = max a b

-- ensures: result == 5
localSpin :: Integer -> Integer
localSpin x = go x where
  go y = go y

-- ensures: result >= 0
sizes :: [Integer] -> Integer
sizes xs = toInteger (length xs)

-- ensures: result >= 0.0
double2 :: Double -> Double
double2 x = x * x

-- requires: len(xs) > 0
-- ensures: result == xs[0]
index :: [Integer] -> Integer
index xs = 0
'''

# name -> words of the reason why nothing is proved, or None for a proof
WANTED = {
    "clamp": None, "addBig": None, "addSmall": None, "fact": None, "divRight": None, "half": None, "thalf": None,
    "both": None, "useDouble": None, "count": None, "incAll": None, "larger": None, "size": None,
    # Int wraps
    "addInt": "stay in range", "mulInt": "stay in range", "absInt": "stay in range", "incInts": "stay in range",
    "negInt": "minus sign", "trick": "minus sign", "mixed": "both Int and Integer",
    # LiquidHaskell's own types for div and rem accept these two, and GHC computes something else
    "divWrong": "did not prove", "remWrong": "did not prove",
    "never": "no input meets", "divZero": "did not prove", "partial": "did not prove", "throws": "did not prove",
    "factAny": "did not prove", "spin": "did not prove", "localSpin": "Termination", "useOnes": "Termination",
    "useLiar": "in liar", "localOp": "did not prove", "wrapLocal": "stay in range", "mutA": "did not prove", "undef": "did not compile", "sizes": "did not compile",
    # assume, lazy, ignore and --no-termination in the user's comments are not passed on
    "bad": "did not prove",
}
OUTSIDE = ("clauseDiv", "sneaky", "double2", "index")


def ask(name, source=SOURCE):
    return liquidhaskell.BACKEND.check(source, "haskell", name, haskell.contracts(source)[name], {})


@unittest.skipUnless(liquidhaskell.BACKEND.detect(), "LiquidHaskell is not installed")
class TestLiquidHaskell(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with ThreadPoolExecutor(3) as pool:
            names = list(WANTED) + list(OUTSIDE)
            cls.got = dict(zip(names, pool.map(ask, names)))

    def test_the_answers(self):
        for name, words in WANTED.items():
            with self.subTest(name):
                got = self.got[name]
                if words is None:
                    self.assertEqual(got["status"], "tool_proved", got)
                else:
                    self.assertEqual(got["status"], "inconclusive", got)
                    self.assertIn(words, got["reason"])

    def test_what_cannot_be_stated_is_not_asked(self):
        for name in OUTSIDE:
            with self.subTest(name):
                self.assertIsNone(self.got[name])

    def test_through_the_project(self):
        def check(name):
            parts = [p for p in SOURCE.split("\n\n") if re.search(r"^(?:%s|double) ::" % name, p, re.M)]
            with tempfile.TemporaryDirectory() as d:
                Path(d, "Demo.hs").write_text("\n\n".join(["module Demo where"] + parts) + "\n", encoding="utf-8")
                found = project.check_file(d, "Demo.hs", fresh=True, backend="liquidhaskell")["functions"]
            return next(f for f in found if f["name"] == name)
        for name in ("clamp", "useDouble"):
            f = check(name)
            self.assertEqual(f["status"], "tool_proved", f)
            self.assertEqual(f["backend"]["tool"], "liquidhaskell")
        f = check("divWrong")
        self.assertEqual(f["status"], "counterexample_confirmed", f)       # by the real run
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"x": 7})
        for name in ("never", "addInt", "clauseDiv"):
            self.assertNotIn(check(name)["status"], ("tool_proved", "model_proved"), name)

    def test_the_types_given_to_division_are_what_ghc_computes(self):
        """The four types are assumptions of every proof, so they are compared with GHC on every sign."""
        out = subprocess.run([backends.find_tool("ghc"), "-package-env", "-", "-e",
                              "[[x, y, div x y, mod x y, quot x y, rem x y] | x <- [-9 .. 9], y <- [-4 .. 4], y /= (0 :: Integer)]"],
                             capture_output=True, text=True, timeout=60).stdout
        table = eval(out, {"__builtins__": {}})
        self.assertEqual(len(table), 19 * 8)
        for x, y, *real in table:
            for name, v in zip(("div", "mod", "quot", "rem"), real):
                holds = lambda w: all(self.value(part, x, y, w) for part in split(liquidhaskell.DIVISION[name]))
                self.assertTrue(holds(v), (name, x, y, v))
                self.assertFalse(any(holds(w) for w in range(-40, 41) if w != v), (name, x, y))

    @staticmethod
    def value(part, x, y, v):
        a, b = (t.replace("&&", " and ").replace("/", "//").replace(" mod ", " % ") for t in part.split("=>"))
        scope = {"__builtins__": {}, "x": x, "y": y, "v": v}
        return not eval(a, scope) or eval(b, scope)


def split(meaning):
    """The implications of a DIVISION entry, each without its outer brackets."""
    out, depth, start = [], 0, 0
    text = meaning.format(x="x", y="y", v="v")
    for i, c in enumerate(text):
        if c == "(":
            start, depth = (i if depth == 0 else start), depth + 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                out.append(text[start + 1:i])
    return out


class OwnMeaning(unittest.TestCase):
    def test_a_file_that_changes_prelude_is_not_taken(self):
        rest = "\n-- ensures: result <= 9223372036854775807\nf :: Int -> Int\nf x = x\n"
        spec = {"ensures": ["result <= 9223372036854775807"]}
        liquidhaskell.generate("module P where\n" + rest, "f", spec)
        for top in ("module P where\nimport Prelude hiding (Int)\ntype Int = Integer\n",
                    "module P where\nimport Prelude hiding ((+))\n(+) :: Int -> Int -> Int\na + b = 7\n",
                    "module P where\nimport qualified Prelude\nimport Other\n",
                    "{-# LANGUAGE NoImplicitPrelude #-}\nmodule P where\nimport Other\n",
                    "{-# LANGUAGE Strict #-}\nmodule P where\n"):
            with self.subTest(top):
                self.assertRaises(liquidhaskell.No, liquidhaskell.generate, top + rest, "f", spec)


if __name__ == "__main__":
    unittest.main()
