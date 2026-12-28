"""SmallCheck: every input up to a depth, for Haskell. A test, not a proof, unless there are no other inputs.

The harness, the judge and the compilation are those of hedgehog_hs.py; SmallCheck enumerates the inputs.

What is enumerated. For a depth d, all combinations of values of the parameters, each from SmallCheck's own
series for its type at depth d:
    Int, Integer    -d .. d
    Bool            True and False (from depth 1)
    Double          0 and m * 2^e with m odd and m, e in -(d-1) .. d-1
    String, lists   the empty one (from depth 1), and those whose first element is in the series of depth d-1
                    and whose rest is in the series of depth d-1; so at most d-1 elements. The characters
                    of depth k are the first k+1 letters from 'a' (at most 26).
Depths are run in increasing order until one has more than WANTED inputs or the program has used SECONDS seconds. The result names the last depth that
was run COMPLETELY and says what it holds. An input beyond it was not tried, apart from the next item.

Large values. No depth in reach holds the largest Int. After the enumeration, combinations of the smallest and
largest Int, constants of the file and a few small values are run (at most EXTRA of them), and are counted
apart: they are samples, not part of what was enumerated.

When every parameter is a Bool, one depth is the whole input space. The result says so, and is still reported
as a test: nothing in it was derived, it was run.
"""
from .. import backends
from ..langplugins import haskell
from . import hedgehog_hs, jqwik as shared

DRIVER = r"""{-# LANGUAGE Trustworthy, FlexibleContexts #-}
-- Enumerated cases for the harness in ApH: SmallCheck lists the arguments.
module ApQ (run, Gen (..)) where

import Control.Exception
import Control.Monad (when)
import System.CPUTime (getCPUTime)
import Test.SmallCheck.Drivers (smallCheckM)
import Test.SmallCheck (monadic, over)
import Test.SmallCheck.Series (Serial, Series, generate, series, (<~>))

import qualified ApD
import qualified ApH

class (Serial IO a, Show a) => Gen a where
  gen :: Series IO a              -- SmallCheck's own series
  some :: [Integer] -> [a]        -- values tried besides
  finite :: a -> Bool             -- the type has no value outside the series of depth 1

limits :: [Integer]
limits = [toInteger (maxBound :: Int), toInteger (minBound :: Int)]

instance Gen Integer where { gen = series; some pool = limits ++ [0, 1, -1] ++ pool; finite _ = False }
instance Gen Int where { gen = series; some pool = map fromInteger (limits ++ [0, 1, -1] ++ pool); finite _ = False }
instance Gen Bool where { gen = series; some _ = [True, False]; finite _ = True }
instance Gen Double where { gen = series; some _ = [0, 0.1, -1.5, 1.0e300, -1.0e300, 5.0e-324]; finite _ = False }
instance Gen Char where { gen = series; some _ = "Z 0~\n\233"; finite _ = False }
instance {-# OVERLAPPING #-} Gen String where { gen = series; some _ = ["", "Z", "0 ~", "\n\233", "zzzzzzzzzzzzzzzzzzzz"]; finite _ = False }
instance Gen a => Gen [a] where
  gen = series
  some pool = [] : [[x] | x <- few] ++ [[x, y] | x <- take 3 few, y <- take 3 few] ++ [replicate 20 x | x <- take 3 few]
    where few = take 8 (some pool)
  finite _ = False
instance Gen () where { gen = return (); some _ = [()]; finite _ = True }
instance (Gen a, Gen b) => Gen (a, b) where
  gen = (,) <$> gen <~> gen
  some pool = [(a, b) | b <- some pool, a <- some pool]
  finite p = finite (fst p) && finite (snd p)

data Enough = Enough deriving Show
instance Exception Enough
newtype Failing = Failing String deriving Show
instance Exception Failing

run :: Gen a => Int -> Int -> Int -> [Integer] -> (a -> ApH.Case) -> IO ()
run _ most nEns pool one = do
  st <- ApD.new nEns
  let
    prop s bound seconds = over s $ \x -> monadic $ do
      (_, tried, _) <- ApD.counts st
      now <- getCPUTime
      when (tried >= bound || now > seconds * 10 ^ (12 :: Int)) (throwIO Enough)
      v <- ApD.decide st (one x)
      case v of { ApD.Bad row -> throwIO (Failing row); _ -> return True }
    -- Right True: every input of the series was run; Right False: there were more than `bound`
    phase d s bound seconds = do
      ApD.reset st
      r <- try (try (smallCheckM d (prop s bound seconds)))
      case r of
        Left (Failing row) -> return (Left row)
        Right (Left Enough) -> return (Right False)
        Right (Right Nothing) -> return (Right True)
        Right (Right (Just _)) -> return (Left "null")
    whole = finite (arg one)
    numbers = do { (n, t, k) <- ApD.counts st; h <- ApD.held st
                 ; return ("[" ++ show n ++ ", " ++ show t ++ ", " ++ show k ++ ", " ++ show h ++ "]") }
    deeper d done
      | whole && d > 1 = extra done
      | otherwise = do
          r <- phase d gen most @SECONDS@
          case r of
            Left row -> ApD.result st "failed" (Just row) (more done "null")
            Right False -> extra done
            Right True -> do { n <- numbers; deeper (if d < 8 then d + 1 else d * 3 `div` 2) (Just (d, n)) }
    extra done
      | whole = ApD.result st "passed" Nothing (more done "null")
      | otherwise = do
          r <- phase 1 (generate (const (take @EXTRA@ (some pool)))) maxBound (@SECONDS@ + 6)
          case r of
            Left row -> ApD.result st "failed" (Just row) (more done "null")
            Right False -> ApD.result st "passed" Nothing (more done "null")      -- cut short, so not counted
            Right True -> do { n <- numbers; ApD.result st "passed" Nothing (more done n) }
    more done extras = ", \"whole\": " ++ (if whole then "true" else "false") ++ ", \"depth\": " ++ maybe "null" (show . fst) done
      ++ ", \"enumerated\": " ++ maybe "null" snd done ++ ", \"besides\": " ++ extras
  deeper 1 Nothing
  where
    arg :: (a -> b) -> a
    arg _ = undefined
"""

def shape(kind, d):
    """In words, SmallCheck's series of depth d for a kind."""
    if kind == "int":
        return "every integer from %d to %d" % (-d, d)
    if kind == "bool":
        return "True and False"
    if kind == "float":
        return "0 and every m * 2^e with m odd and m, e from %d to %d" % (1 - d, d - 1)
    if kind == "str":
        return "the strings of SmallCheck's depth %d (at most %d characters, the k-th one of the first %d - k letters from 'a')" % (
            d, d - 1, d + 1)
    return "the lists of SmallCheck's depth %d (at most %d elements, the k-th one of depth %d - k)" % (d, d - 1, d)


class SmallCheck(hedgehog_hs.Driven):
    name, langs, method, adapter = "smallcheck", ("haskell",), backends.TESTING, True
    executes_code = True
    TOOL, FOLDER, PACKAGE = "SmallCheck", "smallcheck", "smallcheck"
    WANTED, EXTRA, SECONDS = 3000, 1000, 10
    DRIVER = DRIVER.replace("@EXTRA@", str(EXTRA)).replace("@SECONDS@", str(SECONDS))
    trust = ("GHC and SmallCheck running the real function on every input up to the depth named in the result, and on a few "
             "larger ones; a passing run says nothing about any other input; the contract as evaluated by AnyProof's "
             "Haskell harness over exact integers")
    install = "cabal install --lib smallcheck --package-env $ANYPROOF_TOOLS/smallcheck/env (from Hackage); needs GHC"

    def passed(self, got, st, spec):
        ens, depth = spec.get("ensures", []), got["depth"]
        rows = [dict(zip(("ran", "tried", "declined", "held"), x)) for x in (got["enumerated"], got["besides"]) if x]
        if not rows:
            return shared.open_("SmallCheck: not even depth 1 could be run completely within %d inputs and %d seconds" % (self.WANTED, self.SECONDS))
        both = {k: sum(r[k] for r in rows) for k in ("ran", "tried", "declined")}
        both["held"] = [sum(x) for x in zip(*(r["held"] for r in rows))]
        why = self.unclear(both, ens)
        if why:
            return shared.open_("SmallCheck: %s" % why)
        every = rows[0] if got["enumerated"] else None
        kinds = list(zip(st.params, st.kinds))
        said = []
        if every and got["whole"]:
            said.append("SmallCheck ran the real function on every possible input: all %d combinations of True and False, of which %d "
                        "satisfy the requires clauses" % (every["tried"], every["ran"] + every["declined"]))
        elif every:
            said.append("SmallCheck enumerated every input of depth %d, that is all %d combinations of %s; %d of them satisfy the "
                        "requires clauses and were run on the real function" % (
                            depth, every["tried"], "; ".join("%s: %s" % (p, shape(k, depth)) for p, k in kinds),
                            every["ran"] + every["declined"]))
        else:
            said.append("SmallCheck could not run depth 1 completely")
        if got["besides"]:
            said.append("besides, %d of %d combinations of the limits of Int, constants of the file and a few other values satisfy them "
                        "and were run" % (rows[-1]["ran"] + rows[-1]["declined"], rows[-1]["tried"]))
        said.append(("no ensures clause failed" if ens else "none failed (the contract has no ensures clause, so nothing about the result "
                                                            "was checked)")
                    + ("; the function declined %d of them" % both["declined"] if both["declined"] else "") + self.partly(both, ens))
        return {"status": "tested_no_violation", "executions": both["ran"], "declined": both["declined"], "generated": both["tried"],
                "depth": depth, "enumerated": every["tried"] if every else 0, "whole_input_space": bool(every and got["whole"]),
                "reason": "; ".join(said) + (". This is a test, not a proof" if got["whole"] else
                                             ". This is a test, not a proof: it says nothing about any other input")}


BACKEND = SmallCheck()
