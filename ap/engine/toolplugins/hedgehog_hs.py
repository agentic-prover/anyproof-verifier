"""Hedgehog: property-based testing with integrated shrinking, for Haskell. A test, never a proof.

The program is the one the QuickCheck adapter builds from the Haskell language plug-in's harness: the user's
file as `module Main`, the clauses over exact integers in `ApH`, and `apOne`, which pairs a call of the real
function with its clauses. So a clause means here exactly what it means there. Two modules are added: `ApD`,
which decides one case as `ApH.run` does and counts, and `ApQ`, in which Hedgehog makes and shrinks the inputs.

The user's file is still compiled as Safe Haskell. `ApQ` is marked Trustworthy, because Hedgehog's modules
are not marked safe; the file cannot import it.

What is counted. An input that does not satisfy `requires`, or on which it has no value, is discarded, and so is
one the function declines. A run counts only when the function returned and no clause failed; a clause that
had a value on no input makes the result inconclusive. A call over 5 seconds, 64 MB of stack or 1 GB of memory
ends the run as inconclusive, except while shrinking, where that input is skipped.

A failure is run again, alone and in a new process, by the plug-in's own test program before it is reported.
`Driven` and `ApD` are also used by smallcheck.py and falsify.py.
"""
import json
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import haskell
from . import jqwik as shared, quickcheck

DECIDE = r"""{-# LANGUAGE Safe #-}
-- Decides one case, as ApH.run does, and counts.
module ApD (St, Verdict (..), new, decide, stopped, counts, held, reset, result) where

import Control.Exception
import Control.Monad (when)
import Data.Char (ord)
import Data.IORef
import qualified Data.List as L
import System.IO
import System.Timeout (timeout)

import qualified ApH

data St = St { stHeld :: IORef [Int], stRun, stTried, stDeclined :: IORef Int, stStop, stFirst :: IORef (Maybe String)
             , stLast :: IORef (Maybe (String, String)), stSlow :: IORef Int }
data Verdict = Skip | Held | Bad String      -- discarded; no clause failed; failed, and the case as JSON

new :: Int -> IO St
new n = St <$> newIORef (replicate n 0) <*> newIORef 0 <*> newIORef 0 <*> newIORef 0 <*> newIORef Nothing <*> newIORef Nothing
           <*> newIORef Nothing <*> newIORef 0

-- counts one phase of a run apart from the next
reset :: St -> IO ()
reset st = do
  modifyIORef' (stHeld st) (map (const 0))
  mapM_ (\r -> writeIORef (r st) 0) [stRun, stTried, stDeclined]

stopped :: St -> IO (Maybe String)
stopped = readIORef . stStop

-- (inputs run and held, inputs made, inputs declined)
counts :: St -> IO (Int, Int, Int)
counts st = (,,) <$> readIORef (stRun st) <*> readIORef (stTried st) <*> readIORef (stDeclined st)

held :: St -> IO [Int]
held = readIORef . stHeld

json :: ApH.V -> String
json (ApH.VI n) = show n
json (ApH.VB b) = if b then "true" else "false"
json (ApH.VD d) = show d
json (ApH.VS s) = quote s
json (ApH.VX s) = quote s
json (ApH.VL xs) = "[" ++ L.intercalate ", " (map json xs) ++ "]"

quote :: String -> String
quote s = "\"" ++ concatMap one s ++ "\""
  where
    one c
      | c == '"' || c == '\\' = ['\\', c]
      | c >= ' ' && c <= '~' = [c]
      | ord c <= 0xffff = unit (ord c)
      | otherwise = let v = ord c - 0x10000 in unit (0xD800 + v `div` 1024) ++ unit (0xDC00 + v `mod` 1024)
    unit v = "\\u" ++ [digits !! ((v `div` p) `mod` 16) | p <- [4096, 256, 16, 1]]
    digits = "0123456789abcdef"

decide :: St -> ApH.Case -> IO Verdict
decide st (ApH.Case pre res ens ins) = do
  over <- readIORef (stStop st)
  shrinking <- maybe False (const True) <$> readIORef (stFirst st)
  lastBad <- readIORef (stLast st)
  slow <- readIORef (stSlow st)
  let values = "{" ++ L.intercalate ", " [quote k ++ ": " ++ json v | (k, v) <- ins] ++ "}"
      bad row = writeIORef (stLast st) (Just (values, row)) >> return (Bad row)
  case lastBad of
   Just (again, row) | again == values -> return (Bad row)      -- the same case always gets the same answer
   _ | over /= Nothing || slow >= 3 -> return Skip              -- shrinking ends after three calls over a limit
   _ -> do
    when (not shrinking) (modifyIORef' (stTried st) (+ 1))
    p <- clause pre
    if p /= Just True then return Skip else do
      n <- readIORef (stTried st)
      let shown = take 300 (L.intercalate ", " [k ++ " = " ++ ApH.showV v | (k, v) <- ins])
          fails j what = do
            let row = "{\"clause\": " ++ show (j :: Int) ++ ", \"outcome\": " ++ quote (take 300 what) ++ ", \"inputs\": " ++ values ++ "}"
            when (not shrinking) (writeIORef (stFirst st) (Just row))
            bad row
          limit what
            | shrinking = modifyIORef' (stSlow st) (+ 1) >> return Skip
            | otherwise = do        -- noted, and nothing more is run
                writeIORef (stStop st) (Just ("the call " ++ what ++ ", on generated case " ++ show n ++ ": " ++ shown))
                bad "null"
      when (not shrinking) (hPutStrLn stderr ("ap-case " ++ show n ++ ": " ++ shown))
      r <- try (timeout ApH.perCall (evaluate (ApH.force res))) :: IO (Either SomeException (Maybe ()))
      case r of
        Right Nothing -> limit "did not finish in 5 seconds"
        Left e -> case ApH.classify e of
          ApH.Declined -> when (not shrinking) (modifyIORef' (stDeclined st) (+ 1)) >> return Skip
          ApH.Limit what -> limit what
          ApH.Failed what -> fails (-1) what
        Right (Just ()) -> do
          outs <- mapM clause ens
          case [j | (j, Just False) <- zip [0 ..] outs] of
            (j : _) -> fails j (ApH.showV res)
            [] -> do
              when (not shrinking) $ do
                old <- readIORef (stHeld st)
                let now = zipWith (\h o -> if o == Just True then h + 1 else h) old outs
                sum now `seq` writeIORef (stHeld st) now
                modifyIORef' (stRun st) (+ 1)
              return Held
  where
    clause v = do
      r <- try (timeout ApH.perCall (evaluate (ApH.truth v))) :: IO (Either SomeException (Maybe Bool))
      return (case r of { Right (Just b) -> Just b; _ -> Nothing })

-- prints the one line the adapter reads. `how`: passed, gave up, failed; `more`: further JSON fields
result :: St -> String -> Maybe String -> String -> IO ()
result st how failure more = do
  (n, t, d) <- counts st
  h <- held st
  first <- readIORef (stFirst st)
  over <- readIORef (stStop st)
  putStrLn ("{\"how\": " ++ quote (maybe how (const "stopped") over) ++ ", \"stopped\": " ++ maybe "null" quote over
            ++ ", \"ran\": " ++ show n ++ ", \"tried\": " ++ show t ++ ", \"declined\": " ++ show d ++ ", \"held\": ["
            ++ L.intercalate ", " (map show h) ++ "], \"failure\": " ++ maybe "null" id failure
            ++ ", \"first\": " ++ maybe "null" id first ++ more ++ "}")
  hFlush stdout
"""

DRIVER = r"""{-# LANGUAGE Trustworthy #-}
-- Generated cases for the harness in ApH: Hedgehog chooses and shrinks the arguments.
module ApQ (run, Gen (..)) where

import Control.Monad.IO.Class (liftIO)
import Data.IORef
import qualified Hedgehog as H
import qualified Hedgehog.Gen as G
import qualified Hedgehog.Range as R
import qualified Hedgehog.Internal.Gen as I
import qualified Hedgehog.Internal.Property as P
import qualified Hedgehog.Internal.Report as T
import qualified Hedgehog.Internal.Runner as U
import qualified Hedgehog.Internal.Seed as S
import qualified Hedgehog.Internal.Shrink as K

import qualified ApD
import qualified ApH

class Gen a where
  gen :: [Integer] -> H.Gen a

low, high :: Integer
low = toInteger (minBound :: Int)
high = toInteger (maxBound :: Int)

whole :: [Integer] -> H.Gen Integer
whole pool = G.frequency
  [ (5, G.integral (R.constantFrom 0 (-10) 10))
  , (2, G.shrink (K.towards 0) (G.element (0 : concat [[k, k + 1, k - 1, - k, 1 - k] | k <- pool])))
  , (2, G.integral (R.constantFrom 0 low high))
  , (1, G.element [high, low, high - 1, low + 1, 2 ^ (31 :: Int), - (2 ^ (31 :: Int)) - 1]) ]

instance Gen Integer where
  gen pool = G.frequency [(9, whole pool), (1, (*) <$> whole pool <*> whole pool)]
instance Gen Int where
  gen pool = fromInteger . max low . min high <$> whole pool
instance Gen Bool where
  gen _ = G.bool
instance Gen Double where
  gen _ = G.choice [(/ 8) . fromIntegral <$> G.int (R.constantFrom 0 (-1000) 1000), G.double (R.exponentialFloatFrom 0 (-1.0e300) 1.0e300)]
instance Gen Char where
  gen _ = G.frequency [(4, G.enum ' ' '~'), (1, G.unicode)]
instance Gen a => Gen [a] where
  gen pool = G.list (R.linear 0 40) (gen pool)
instance Gen () where
  gen _ = pure ()
instance (Gen a, Gen b) => Gen (a, b) where
  gen pool = (,) <$> gen pool <*> gen pool

run :: Gen a => Int -> Int -> Int -> [Integer] -> (a -> ApH.Case) -> IO ()
run seed wanted nEns pool one = do
  st <- ApD.new nEns
  smallest <- newIORef Nothing            -- the last failing case is the one Hedgehog shrank to
  let config = P.defaultConfig { P.propertyTerminationCriteria = P.NoConfidenceTermination (fromIntegral wanted)
                               , P.propertyDiscardLimit = fromIntegral (50 * wanted), P.propertyShrinkLimit = 500 }
      prop = do
        x <- P.forAllWith (const "") (gen pool)
        v <- liftIO (ApD.decide st (one x))
        case v of
          ApD.Skip -> H.discard
          ApD.Held -> pure ()
          ApD.Bad row -> liftIO (writeIORef smallest (Just row)) >> H.failure
  r <- U.checkReport config 0 (S.from (fromIntegral seed)) prop (const (pure ()))
  f <- readIORef smallest
  ApD.result st (case T.reportStatus r of { T.OK -> "passed"; T.GaveUp -> "gave up"; T.Failed _ -> "failed" }) f ""
"""


class Driven(quickcheck.QuickCheck):
    """An adapter for a Haskell test library: `DRIVER` is the module ApQ with
    `run seed wanted (number of ensures clauses) (constants of the file) (one case)`."""
    TOOL = FOLDER = PACKAGE = DRIVER = ""

    def tool(self):
        """(ghc, package environment) or None."""
        ghc = backends.find_tool("ghc")
        roots = [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]
        env = next((p for p in (os.path.join(r, self.FOLDER, "env") for r in roots if r) if os.path.isfile(p)), None)
        return (ghc, env) if ghc and env else None

    def detect(self):
        got = self.tool()
        if not got:
            return None
        # where the package's name and version are written: the folder of its store, whose names cabal may shorten
        store = os.path.join(os.path.dirname(os.path.realpath(got[1])), "store")
        found = {m.group(1) for d, dirs, _ in os.walk(store) if os.path.basename(d) == "package.db" or d.count(os.sep) - store.count(os.sep) <= 1
                 for x in dirs + os.listdir(d) for m in [re.match(re.escape(self.PACKAGE) + r"-(\d+(?:\.\d+)*)(?:-|\.conf)", x)] if m}
        version = backends._version([got[0], "--numeric-version"])
        return "%s %s with GHC %s" % (self.TOOL, "/".join(sorted(found)) or "of unknown version", version) if version else None

    def check(self, text, lang, func, spec, options):
        if lang != "haskell" or not self.tool():
            return None
        L, wanted = haskell.LANGUAGE, int(options.get("cases") or self.WANTED)
        st = shared.stated(L, text, func, spec)
        made = self.program(text, func, spec, wanted) if st else None
        if made is None:
            return None                  # never check a different claim from the one written
        out = None
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            path = os.path.join(d, L.file)
            # -XSafe holds for every module; the pragma holds for the file, so that ApQ may use the library
            for name, body in ((L.file, "{-# LANGUAGE Safe #-}\n" + made[0]), ("ApD.hs", DECIDE), ("ApQ.hs", self.DRIVER)):
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            for argv, limit in L.command(path, d):
                if "-package-env" in argv:
                    argv[argv.index("-package-env") + 1] = self.tool()[1]
                    argv.remove("-XSafe")
                r, why = shared.run(argv, limit, d, L.environment(d))
                if r is None:
                    return shared.open_("%s %s" % (self.TOOL, why))
                if r.returncode != 0:
                    rows = [x.strip() for x in (r.stderr or r.stdout).split("\n") if x.strip() and not x.startswith("ap-case ")]
                    told = [x for x in rows if x.startswith("not tested:")]
                    rows = rows[next((i for i, x in enumerate(rows) if ": error" in x), 0):]
                    return shared.open_("%s: %s" % (self.TOOL, told[-1][len("not tested:"):].strip() if told else
                                                    "the test program could not be built or run: %s" % (" ".join(rows[:3])[:300] or "no message")))
                out = r.stdout
        rows = [x for x in (out or "").split("\n") if x.startswith("{")]
        try:
            got = json.loads(rows[-1])
        except (IndexError, ValueError):
            return shared.open_("%s's test program printed no result" % self.TOOL)
        ens = spec.get("ensures", [])
        if got["stopped"]:
            return shared.open_("%s: %s" % (self.TOOL, got["stopped"]))
        if (got["how"] == "failed") != bool(got["failure"]) or bool(got["failure"]) != bool(got["first"]) or len(got["held"]) != len(ens):
            return shared.open_("%s reports `%s`, which is not what the test program saw" % (self.TOOL, got["how"]))
        if got["failure"]:
            f, first = got["failure"], got["first"]
            cases = [[x["inputs"][p] for p in st.params] for x in ([f] if f == first else [f, first])]
            return shared.reproduced(self.TOOL, st, text, func, spec, cases, f["outcome"])
        return self.passed(got, st, spec)

    def unclear(self, got, ens):
        """Why a run without a failure is not a test of the contract, or None."""
        if not got["ran"]:
            return ("the function declined every input that satisfies the requires clauses" if got["declined"] else
                    "no generated input satisfied the requires clauses")
        never = [c for c, n in zip(ens, got["held"]) if not n]
        return "the ensures clause `%s` could not be evaluated on any input" % never[0] if never else None

    def partly(self, got, ens):
        some = ["`%s` on %d" % (c, n) for c, n in zip(ens, got["held"]) if n < got["ran"]]
        return "; some clauses could be evaluated on part of them only: %s" % ", ".join(some) if some else ""

    def passed(self, got, st, spec):
        ens = spec.get("ensures", [])
        why = self.unclear(got, ens)
        if why:
            return shared.open_("%s: %s" % (self.TOOL, why))
        return {"status": "tested_no_violation", "executions": got["ran"], "declined": got["declined"], "generated": got["tried"],
                "reason": "%s ran the real function on %d generated inputs that satisfy the requires clauses (seed %d) and %s%s%s%s. "
                          "This is a test, not a proof" % (
                              self.TOOL, got["ran"], self.SEED, "no ensures clause failed" if ens else
                              "it did not fail (the contract has no ensures clause, so nothing about the result was checked)",
                              "; it gave up looking for more inputs after too many that do not satisfy them" if got["how"] == "gave up" else "",
                              "; the function declined %d more" % got["declined"] if got["declined"] else "", self.partly(got, ens))}


class Hedgehog(Driven):
    name, langs, method, adapter = "hedgehog-hs", ("haskell",), backends.TESTING, True
    executes_code = True
    TOOL, FOLDER, PACKAGE, DRIVER = "Hedgehog", "hedgehog-hs", "hedgehog", DRIVER
    trust = ("GHC and Hedgehog running the real function on generated inputs with a fixed seed (finite doubles, lists and "
             "strings of at most 40 elements); a passing run is a test, never a proof; the contract as evaluated by "
             "AnyProof's Haskell harness over exact integers")
    install = "cabal install --lib hedgehog --package-env $ANYPROOF_TOOLS/hedgehog-hs/env (from Hackage); needs GHC"


BACKEND = Hedgehog()
