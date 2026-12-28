"""LeanCheck: every input up to a size, for Haskell. A test, not a proof, unless there are no other inputs.

The harness, the judge and the compilation are those of hedgehog_hs.py; LeanCheck enumerates the inputs.

What is enumerated. LeanCheck puts the values of a type into tiers by size, and its instance for tuples puts a
combination into the tier that is the sum of the sizes. In its own order (`tiers`):
    Int, Integer    0, 1, -1, 2, -2, ...: the k-th has size k, counted from 0
    Bool            False and True, both of size 0
    Char            LeanCheck's own order of characters, one per size
    Double          LeanCheck's own order of fractions; the infinite ones and NaN are left out here
    lists, String   the empty one has size 0; an element x adds 1 + the size of x
The tiers are run in this order until the next one would make more than WANTED inputs or the program has used SECONDS
seconds. The result names the last tier that was run COMPLETELY. An input beyond it was not tried, apart from
the next item.

Large values. No size in reach holds the largest Int. After the enumeration, combinations of the smallest and
largest Int, constants of the file and a few other values are run (at most EXTRA of them), and are counted
apart: they are samples, not part of what was enumerated. When a call with one of them meets a limit (5 seconds, 64 MB of
stack, 1 GB of memory), none of them is counted, and the result names the call. Within the enumeration such a call
ends the run as inconclusive.

When every parameter is a Bool the tiers end, and all of them are the whole input space. The result says so, and is
still reported as a test: nothing in it was derived, it was run.
"""
from .. import backends
from . import hedgehog_hs, jqwik as shared

DRIVER = r"""{-# LANGUAGE Trustworthy, FlexibleInstances #-}
-- Enumerated cases for the harness in ApH: LeanCheck lists the arguments.
module ApQ (run, Gen (..)) where

import System.CPUTime (getCPUTime)
import qualified Test.LeanCheck as T

import qualified ApD
import qualified ApH

class Gen a where
  gen :: [[a]]                    -- LeanCheck's own tiers
  some :: [Integer] -> [a]        -- values tried besides

limits :: [Integer]
limits = [toInteger (maxBound :: Int), toInteger (minBound :: Int)]

instance Gen Integer where { gen = T.tiers; some pool = limits ++ [0, 1, -1] ++ pool }
instance Gen Int where { gen = T.tiers; some pool = map fromInteger (limits ++ [0, 1, -1] ++ pool) }
instance Gen Bool where { gen = T.tiers; some _ = [True, False] }
instance Gen Double where
  gen = T.filterT (\d -> not (isNaN d || isInfinite d)) T.tiers
  some _ = [0, 0.1, -1.5, 1.0e300, -1.0e300, 5.0e-324]
instance Gen Char where { gen = T.tiers; some _ = "Z 0~\n\233" }
instance {-# OVERLAPPING #-} Gen String where { gen = T.tiers; some _ = ["", "Z", "0 ~", "\n\233", "zzzzzzzzzzzzzzzzzzzz"] }
instance Gen a => Gen [a] where
  gen = T.listsOf gen
  some pool = [] : [[x] | x <- few] ++ [[x, y] | x <- take 3 few, y <- take 3 few] ++ [replicate 20 x | x <- take 3 few]
    where few = take 8 (some pool)
instance Gen () where { gen = T.tiers; some _ = [()] }
instance (Gen a, Gen b) => Gen (a, b) where
  gen = gen T.>< gen
  some pool = [(a, b) | b <- some pool, a <- some pool]

data End = Bad String | Late | All

run :: Gen a => Int -> Int -> Int -> [Integer] -> (a -> ApH.Case) -> IO ()
run _ most nEns pool one = do
  st <- ApD.new nEns
  let
    over seconds = do { now <- getCPUTime; return (now > seconds * 10 ^ (12 :: Int)) }
    each _ _ [] = return All
    each on seconds (x : xs) = do
      late <- over seconds
      if late then return Late else do
        v <- ApD.decide on (one x)
        case v of { ApD.Bad row -> return (Bad row); _ -> each on seconds xs }
    numbers on = do { (n, t, k) <- ApD.counts on; h <- ApD.held on
                 ; return ("[" ++ show n ++ ", " ++ show t ++ ", " ++ show k ++ ", " ++ show h ++ "]") }
    -- `done`: the last tier that was run completely, and the counters after it
    go _ done _ [] = extra True done
    go k done made (tier : rest)
      | made + length (take (most + 1 - made) tier) > most = extra False done
      | otherwise = do
          r <- each st @SECONDS@ tier
          case r of
            Bad row -> ApD.result st "failed" (Just row) (more False done "null" "")
            Late -> extra False done
            All -> do { n <- numbers st; go (k + 1) (Just (k :: Int, n)) (made + length tier) rest }
    extra True done = ApD.result st "passed" Nothing (more True done "null" "")
    extra whole done = do
      large <- ApD.new nEns               -- counted apart
      r <- each large (@SECONDS@ + 6) (take @EXTRA@ (some pool))
      limit <- ApD.stopped large
      case (r, limit) of
        (_, Just why) -> ApD.result st "passed" Nothing (more whole done "null" (filter plain why))
        (Bad row, _) -> ApD.result large "failed" (Just row) (more whole done "null" "")
        (Late, _) -> ApD.result st "passed" Nothing (more whole done "null" "")      -- cut short, so not counted
        (All, _) -> do { n <- numbers large; ApD.result st "passed" Nothing (more whole done n "") }
    plain c = c >= ' ' && c <= '~' && c /= '"' && c /= '\\'
    more whole done extras limit = ", \"whole\": " ++ (if whole then "true" else "false") ++ ", \"size\": " ++ maybe "null" (show . fst) done
      ++ ", \"enumerated\": " ++ maybe "null" snd done ++ ", \"besides\": " ++ extras ++ ", \"limit\": \"" ++ limit ++ "\""
  go 0 Nothing 0 gen
"""


class LeanCheck(hedgehog_hs.Driven):
    name, langs, method, adapter = "leancheck", ("haskell",), backends.TESTING, True
    executes_code = True
    TOOL, FOLDER, PACKAGE = "LeanCheck", "leancheck", "leancheck"
    WANTED, EXTRA, SECONDS = 3000, 1000, 10
    DRIVER = DRIVER.replace("@EXTRA@", str(EXTRA)).replace("@SECONDS@", str(SECONDS))
    trust = ("GHC and LeanCheck running the real function on every input up to the size named in the result, and on a few "
             "larger ones; a passing run says nothing about any other input; the contract as evaluated by AnyProof's "
             "Haskell harness over exact integers")
    install = "cabal install --lib leancheck --package-env $ANYPROOF_TOOLS/leancheck/env (from Hackage); needs GHC"

    def passed(self, got, st, spec):
        ens, size = spec.get("ensures", []), got["size"]
        rows = [dict(zip(("ran", "tried", "declined", "held"), x)) for x in (got["enumerated"], got["besides"]) if x]
        if not rows:
            return shared.open_("LeanCheck: not even the inputs of size 0 could be run within %d seconds" % self.SECONDS)
        both = {k: sum(r[k] for r in rows) for k in ("ran", "tried", "declined")}
        both["held"] = [sum(x) for x in zip(*(r["held"] for r in rows))]
        why = self.unclear(both, ens)
        if why:
            return shared.open_("LeanCheck: %s" % why)
        every, said = rows[0] if got["enumerated"] else None, []
        if every and got["whole"]:
            said.append("LeanCheck ran the real function on every possible input: all %d combinations of True and False, of which %d "
                        "satisfy the requires clauses" % (every["tried"], every["ran"] + every["declined"]))
        elif every:
            reach = ("every integer from %d to %d" % (-(size // 2), (size + 1) // 2) if st.kinds == ["int"] else
                     "every combination of arguments whose sizes, in LeanCheck's order, add up to at most %d" % size)
            said.append("LeanCheck enumerated every input of size at most %d, that is %s, %d in all; %d of them satisfy the requires "
                        "clauses and were run on the real function" % (size, reach, every["tried"], every["ran"] + every["declined"]))
        else:
            said.append("LeanCheck could not run the inputs of size 0 completely")
        if got["besides"]:
            said.append("besides, %d of %d combinations of the limits of Int, constants of the file and a few other values satisfy them "
                        "and were run" % (rows[-1]["ran"] + rows[-1]["declined"], rows[-1]["tried"]))
        if got["limit"]:
            said.append("larger values are not part of this result: %s" % got["limit"][:200])
        said.append(("no ensures clause failed" if ens else "none failed (the contract has no ensures clause, so nothing about the result "
                                                            "was checked)")
                    + ("; the function declined %d of them" % both["declined"] if both["declined"] else "") + self.partly(both, ens))
        return {"status": "tested_no_violation", "executions": both["ran"], "declined": both["declined"], "generated": both["tried"],
                "size": size, "enumerated": every["tried"] if every else 0, "whole_input_space": bool(every and got["whole"]),
                "reason": "; ".join(said) + (". This is a test, not a proof" if got["whole"] else
                                             ". This is a test, not a proof: it says nothing about any other input")}


BACKEND = LeanCheck()
