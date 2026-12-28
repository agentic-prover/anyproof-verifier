"""falsify: property-based testing with internal shrinking, for Haskell. A test, never a proof.

The harness, the judge and the compilation are those of hedgehog_hs.py; falsify makes the inputs and shrinks a
failing one by shrinking the random choices it was made from.

A falsify property is a pure value and cannot run IO. A case needs IO (a time limit, catching what the
function threw, counting), so it is decided inside `unsafePerformIO`, once for each value falsify asks about.
What falsify reports as its smallest failure is the case that was decided, not a value made again from it.
"""
from .. import backends
from . import hedgehog_hs, jqwik as shared

DRIVER = r"""{-# LANGUAGE Trustworthy #-}
-- Generated cases for the harness in ApH: falsify chooses and shrinks the arguments.
module ApQ (run, Gen (..)) where

import Data.List.NonEmpty (NonEmpty (..))
import System.IO.Unsafe (unsafePerformIO)
import qualified Test.Falsify as P
import qualified Test.Falsify.Driver as D
import qualified Test.Falsify.Generator as G
import qualified Test.Falsify.Range as R

import qualified ApD
import qualified ApH

class Gen a where
  gen :: [Integer] -> G.Gen a

small, whole :: [Integer] -> G.Gen Int
small _ = G.inRange (R.withOrigin (-10, 10) 0)
whole pool = G.frequency
  [ (5, small pool)
  , (2, G.elem (0 :| map fromInteger (concat [[k, k + 1, k - 1, - k, 1 - k] | k <- pool])))
  , (2, G.inRange R.uniform)
  , (1, G.elem (maxBound :| [minBound, maxBound - 1, minBound + 1, 2 ^ (31 :: Int), - (2 ^ (31 :: Int)) - 1])) ]

instance Gen Integer where
  gen pool = G.frequency [(9, toInteger <$> whole pool), (1, (\a b -> toInteger a * toInteger b) <$> whole pool <*> whole pool)]
instance Gen Int where
  gen = whole
instance Gen Bool where
  gen _ = G.bool False
instance Gen Double where
  gen _ = G.frequency [ (1, (/ 8) . fromIntegral <$> G.inRange (R.withOrigin (-1000, 1000) (0 :: Int)))
                      , (1, (\m e -> encodeFloat (toInteger m) e) <$> G.inRange (R.withOrigin (-(2 ^ (53 :: Int)), 2 ^ (53 :: Int)) (0 :: Int))
                              <*> G.inRange (R.withOrigin (-1074, 970) 0)) ]
instance Gen Char where
  gen _ = G.frequency [ (4, toEnum <$> G.inRange (R.withOrigin (32, 126) 97)), (1, toEnum <$> G.inRange (R.withOrigin (0, 0xD7FF) 97))
                      , (1, toEnum <$> G.inRange (R.withOrigin (0xE000, 0x10FFFF) 0xE000)) ]
instance Gen a => Gen [a] where
  gen pool = G.frequency [(3, G.list (R.inclusive (0, 8)) (gen pool)), (1, G.list (R.inclusive (0, 40)) (gen pool))]
instance Gen () where
  gen _ = pure ()
instance (Gen a, Gen b) => Gen (a, b) where
  gen pool = (,) <$> gen pool <*> gen pool

run :: Gen a => Int -> Int -> Int -> [Integer] -> (a -> ApH.Case) -> IO ()
run seed wanted nEns pool one = do
  st <- ApD.new nEns
  let options = D.Options { D.tests = fromIntegral wanted, D.maxShrinks = Just 500, D.replay = Just (D.ReplaySeed (fromIntegral seed) 11400714819323198485), D.maxRatio = 200 }
      prop :: P.Property' String ()
      prop = do
        x <- P.genWith (const Nothing) (gen pool)
        case unsafePerformIO (ApD.decide st (one x)) of
          ApD.Skip -> P.discard
          ApD.Held -> return ()
          ApD.Bad row -> P.testFailed row
  r <- D.falsify options prop
  let f = snd <$> D.failure r
      n = length (D.successes r)
  -- forces the whole run before anything is read from the counters
  how <- f `seq` n `seq` return (case f of { Just _ -> "failed"; Nothing | n >= wanted -> "passed" | otherwise -> "gave up" })
  maybe 0 length f `seq` ApD.result st how f (", \"successes\": " ++ show n)
"""


class Falsify(hedgehog_hs.Driven):
    name, langs, method, adapter = "falsify", ("haskell",), backends.TESTING, True
    executes_code = True
    TOOL, FOLDER, PACKAGE, DRIVER = "falsify", "falsify", "falsify", DRIVER
    trust = ("GHC and falsify running the real function on generated inputs with a fixed seed (finite doubles, lists and strings "
             "of at most 40 elements); a passing run is a test, never a proof; the contract as evaluated by AnyProof's "
             "Haskell harness over exact integers")
    install = "cabal install --lib falsify --package-env $ANYPROOF_TOOLS/falsify/env (from Hackage); needs GHC"

    def passed(self, got, st, spec):
        if got["successes"] != got["ran"]:
            return shared.open_("falsify reports %d passing cases and the test program ran %d" % (got["successes"], got["ran"]))
        return super().passed(got, st, spec)


BACKEND = Falsify()
