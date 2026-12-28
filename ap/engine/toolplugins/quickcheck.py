"""QuickCheck: property-based testing with shrinking, for Haskell. A test, never a proof.

The program is the one the Haskell language plug-in writes for its own tester (`langplugins/haskell.py`):
the user's file as `module Main`, the module `ApH` with the clause language over exact integers, and the
same `apOne`, which pairs a call of the real function with its clauses. So a clause means here exactly
what it means there. Only the driver differs: `ApQ` generates the arguments with QuickCheck, decides each
case as `ApH.run` does, and lets QuickCheck shrink a failing one.

Generators. QuickCheck's own `arbitrary` keeps an Int within about 100, so a wraparound or a special value
is hardly ever tried. An Int or Integer is QuickCheck's own value 6 times in 10, a literal of the file (or
one beside it) 2 times, a value of any size or a bound of Int otherwise. Characters are printable ASCII or
QuickCheck's own Unicode ones (surrogates excluded); lists, Bool and Double are its own.

What is counted. An input that does not satisfy `requires`, or on which it cannot be evaluated, is discarded, and
so is one the function declines (an `error` starting with "invalid argument" or "precondition"). A run
counts only when the function returned and no clause failed; a clause that could not be evaluated on any
input makes the result inconclusive. A call that takes over 5 seconds, 64 MB of stack or 1 GB of memory ends
the run as inconclusive, except while shrinking, where that candidate is skipped.

The seed is fixed, so a run can be repeated. A failing input, shrunk, is returned as a possible
counterexample; AnyProof runs the real function on it itself.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import haskell

DRIVER = r"""{-# LANGUAGE ScopedTypeVariables #-}
-- Generated cases for the harness in ApH: QuickCheck chooses and shrinks the arguments.
module ApQ (run, Gen (..)) where

import Control.Exception
import Control.Monad (when)
import Data.Char (ord)
import Data.IORef
import qualified Data.List as L
import System.Exit
import System.IO
import System.Timeout (timeout)
import qualified Test.QuickCheck as Q
import Test.QuickCheck.Random (mkQCGen)

import qualified ApH

class Gen a where
  gen :: [Integer] -> Q.Gen a
  less :: a -> [a]

whole :: [Integer] -> Q.Gen Integer
whole pool = Q.frequency
  [ (6, Q.arbitrary)
  , (2, do { k <- Q.elements (0 : pool); d <- Q.elements [-1, 0, 0, 1]; s <- Q.elements [1, 1, 1, -1]; return (s * k + d) })
  , (1, toInteger <$> (Q.chooseAny :: Q.Gen Int))
  , (1, do { b <- Q.elements [toInteger (minBound :: Int), toInteger (maxBound :: Int), 2 ^ (31 :: Int), - (2 ^ (31 :: Int))]
           ; d <- Q.choose (0, 2); return (if b < 0 then b + d else b - d) }) ]

instance Gen Integer where
  gen = whole
  less = Q.shrink
instance Gen Int where
  gen pool = fromInteger . clamp <$> whole pool
    where clamp n = max (toInteger (minBound :: Int)) (min (toInteger (maxBound :: Int)) n)
  less = Q.shrink
instance Gen Bool where
  gen _ = Q.arbitrary
  less = Q.shrink
instance Gen Double where
  gen _ = Q.arbitrary
  less = filter (\d -> not (isNaN d || isInfinite d)) . Q.shrink
instance Gen Char where
  gen _ = Q.oneof [Q.arbitraryPrintableChar `Q.suchThat` (<= '~'), Q.arbitrary `Q.suchThat` text]
  less = filter text . Q.shrink
text :: Char -> Bool
text c = ord c < 0xD800 || ord c > 0xDFFF
instance Gen a => Gen [a] where
  gen pool = Q.listOf (gen pool)
  less = Q.shrinkList less
instance Gen () where
  gen _ = return ()
  less _ = []
instance (Gen a, Gen b) => Gen (a, b) where
  gen pool = (,) <$> gen pool <*> gen pool
  less (a, b) = [(x, b) | x <- less a] ++ [(a, y) | y <- less b]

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

run :: Gen a => Int -> Int -> Int -> [Integer] -> (a -> ApH.Case) -> IO ()
run seed wanted nEns pool one = do
  held <- newIORef (replicate nEns (0 :: Int))
  failure <- newIORef Nothing
  number <- newIORef (0 :: Int)
  declined <- newIORef (0 :: Int)
  stopped <- newIORef Nothing
  let
    stop why = do
      hPutStrLn stderr ("not tested: " ++ why)
      hFlush stderr
      exitWith (ExitFailure 1)
    clause v = do
      r <- try (timeout ApH.perCall (evaluate (ApH.truth v))) :: IO (Either SomeException (Maybe Bool))
      return (case r of { Right (Just b) -> Just b; _ -> Nothing })
    -- Nothing: discarded; Just True: held; Just False: failed (and written down: the last one is the smallest)
    decide arg = do
      let ApH.Case pre res ens ins = one arg
      shrinking <- maybe False (const True) <$> readIORef failure
      over <- readIORef stopped
      p <- if over == Nothing then clause pre else return Nothing
      if p /= Just True then return Nothing else do
        n <- readIORef number
        writeIORef number (n + 1)
        let shown = take 300 (L.intercalate ", " [k ++ " = " ++ ApH.showV v | (k, v) <- ins])
            fails j what = do
              writeIORef failure (Just ("{\"clause\": " ++ show (j :: Int) ++ ", \"outcome\": " ++ quote (take 300 what)
                ++ ", \"inputs\": {" ++ L.intercalate ", " [quote k ++ ": " ++ json v | (k, v) <- ins] ++ "}}"))
              return (Just False)
            limit what
              | shrinking = return Nothing
              | otherwise = do      -- QuickCheck would catch an exit here: noted, and nothing more is run
                  writeIORef stopped (Just ("the call " ++ what ++ ", on generated case " ++ show n ++ ": " ++ shown))
                  return (Just False)
        when (not shrinking) (hPutStrLn stderr ("ap-case " ++ show n ++ ": " ++ shown))
        r <- try (timeout ApH.perCall (evaluate (ApH.force res))) :: IO (Either SomeException (Maybe ()))
        case r of
          Right Nothing -> limit "did not finish in 5 seconds"
          Left e -> case ApH.classify e of
            ApH.Declined -> modifyIORef' declined (+ 1) >> return Nothing
            ApH.Limit what -> limit what
            ApH.Failed what -> fails (-1) what
          Right (Just ()) -> do
            outs <- mapM clause ens
            case [j | (j, Just False) <- zip [0 ..] outs] of
              (j : _) -> fails j (ApH.showV res)
              [] -> do
                old <- readIORef held
                let new = zipWith (\h o -> if o == Just True then h + 1 else h) old outs
                sum new `seq` writeIORef held new
                return (Just True)
    prop = Q.forAllShrinkBlind (gen pool) less $ \arg -> Q.ioProperty $ do
      d <- decide arg
      return (case d of
        Nothing -> Q.property Q.Discard
        Just b -> Q.property b)
  r <- Q.quickCheckWithResult Q.stdArgs { Q.replay = Just (mkQCGen seed, 0), Q.maxSuccess = wanted, Q.maxDiscardRatio = 50
                                         , Q.chatty = False, Q.maxShrinks = 500 } prop
  readIORef stopped >>= maybe (return ()) stop
  f <- readIORef failure
  h <- readIORef held
  d <- readIORef declined
  let (how, ran) = case r of
        Q.Success { Q.numTests = n } -> ("passed", n)
        Q.GaveUp { Q.numTests = n } -> ("gave up", n)
        Q.Failure { Q.numTests = n } -> ("failed", n)
        Q.NoExpectedFailure { Q.numTests = n } -> ("other", n)
  putStrLn ("{\"how\": " ++ quote how ++ ", \"ran\": " ++ show ran ++ ", \"declined\": " ++ show d ++ ", \"held\": ["
            ++ L.intercalate ", " (map show h) ++ "], \"failure\": " ++ maybe "null" id f ++ "}")
  hFlush stdout
"""


class QuickCheck(backends.Backend):
    name, langs, method, adapter = "quickcheck", ("haskell",), backends.TESTING, True
    executes_code = True
    trust = ("GHC and QuickCheck running the real function on generated inputs with a fixed seed; a passing run is a test, "
             "never a proof; the contract as evaluated by AnyProof's Haskell harness over exact integers")
    install = ("cabal install --lib QuickCheck --package-env $ANYPROOF_TOOLS/quickcheck/env (from Hackage); needs GHC")
    WANTED, SEED = 1000, 20261228

    def tool(self):
        """(ghc, package environment) or None."""
        ghc = backends.find_tool("ghc")
        roots = [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]
        env = next((p for p in (os.path.join(r, "quickcheck", "env") for r in roots if r) if os.path.isfile(p)), None)
        return (ghc, env) if ghc and env else None

    def detect(self):
        got = self.tool()
        if not got:
            return None
        with open(got[1], encoding="utf-8") as fh:
            m = re.search(r"^package-id\s+(?:QuickCheck|QckChck)-([\d.]+)", fh.read(), re.M)
        version = backends._version([got[0], "--numeric-version"])
        return "QuickCheck %s with GHC %s" % (m.group(1), version) if m and version else None

    def program(self, text, func, spec, wanted):
        """(Main.hs, function) or None when the contract cannot be stated exactly."""
        L = haskell.LANGUAGE
        if spec.get("raises") or any(re.search(p, text, re.M) for p in L.refuse):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        if fn is None or not fn["params"]:
            return None
        kinds = [L.kind(t) if t else None for _, t in fn["params"]]
        params = [p for p, _ in fn["params"]]
        if any(k is None for k in kinds) or len(set(params)) != len(params):
            return None
        try:
            # generated values are always separate objects
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            unit = L.harness(text, fn, [], kinds, req, ens)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        cut = unit.rfind("\napCases :: [ApH.Case]\n")
        mine = "module Main (main) where\nimport qualified ApH\n"
        if cut < 0 or unit.count(mine) != 1:
            return None
        pool = sorted({int(x) for x in re.findall(r"(?<![\w.'])\d{1,18}(?![\w.'])", haskell.mask(text) + "\n" + "\n".join(
            spec.get("requires", []) + spec.get("ensures", [])))})[:40]
        names = ["apA%d" % i for i in range(len(params))]
        unit = unit[:cut].replace(mine, mine + "import qualified ApQ\n") + (
            "\nmain = ApQ.run %d %d %d [%s] (\\%s -> apOne %s)\n" % (
                self.SEED, wanted, len(ens), ", ".join(map(str, pool)),
                "".join("(%s, " % a for a in names) + "()" + ")" * len(names), " ".join(names)))
        return unit, fn

    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        wanted = options.get("cases") or self.WANTED
        made = self.program(text, func, spec, int(wanted))
        if made is None:
            return None                  # never check a different claim from the one written
        L, out = haskell.LANGUAGE, None
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            path = os.path.join(d, L.file)
            for name, body in ((L.file, made[0]), ("ApQ.hs", DRIVER)):
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            for argv, limit in L.command(path, d):
                if "-package-env" in argv:
                    argv[argv.index("-package-env") + 1] = self.tool()[1]
                try:
                    r = procs.call(argv, capture_output=True, text=True, errors="replace", timeout=limit, cwd=d,
                                       stdin=subprocess.DEVNULL, env=L.environment(d))
                except subprocess.TimeoutExpired:
                    return {"status": "inconclusive", "reason": "QuickCheck did not finish in %d seconds" % limit}
                except OSError as e:
                    return {"status": "inconclusive", "reason": "QuickCheck could not run: %s" % str(e)[:140]}
                if r.returncode != 0:
                    rows = [x.strip() for x in (r.stderr or r.stdout).split("\n") if x.strip() and not x.startswith("ap-case ")]
                    told = [x for x in rows if x.startswith("not tested:")]
                    rows = rows[next((i for i, x in enumerate(rows) if ": error" in x), 0):]
                    return {"status": "inconclusive", "reason": "QuickCheck: %s" % (
                        told[-1][len("not tested:"):].strip() if told else "the test program could not be built or run: %s" % (
                            " ".join(rows[:3])[:300] or "no message"))}
                out = r.stdout
        return self.judge(out, spec, made[1])

    def judge(self, out, spec, fn):
        rows = [x for x in (out or "").split("\n") if x.startswith("{")]
        try:
            got = json.loads(rows[-1])
            how, ran, held, failure = got["how"], got["ran"], got["held"], got["failure"]
        except (IndexError, ValueError, KeyError, TypeError):
            return {"status": "inconclusive", "reason": "QuickCheck's test program printed no result"}
        ens = spec.get("ensures", [])
        if failure:
            j = failure["clause"]
            what = "ensures clause violated: %s (returns %s)" % (ens[j], failure["outcome"]) if 0 <= j < len(ens) else failure["outcome"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what[:300], "line": fn["line"], "inputs": failure["inputs"],
                "reason": "found by QuickCheck after %d passing inputs and shrunk by it; not replayed by AnyProof" % ran}]}
        never = [c for c, n in zip(ens, held) if not n]
        if how not in ("passed", "gave up") or not ran or len(held) != len(ens) or never:
            return {"status": "inconclusive", "reason": "QuickCheck: %s" % (
                "no generated input satisfied the requires clauses" if not ran and how == "gave up" else
                "the ensures clause `%s` could not be evaluated on any input" % never[0] if never else "no result (%s)" % how)}
        partly = ["`%s` on %d" % (c, n) for c, n in zip(ens, held) if n < ran]
        return {"status": "tested_no_violation", "executions": ran, "declined": got.get("declined", 0),
                "reason": "QuickCheck ran the real function on %d generated inputs that satisfy the requires clauses (seed %d) "
                          "and no ensures clause failed%s%s%s. This is a test, not a proof" % (
                              ran, self.SEED,
                              "; it gave up looking for more inputs after too many that do not satisfy them" if how == "gave up" else "",
                              "; the function declined %d more" % got["declined"] if got.get("declined") else "",
                              "; some clauses could be evaluated on part of them only: %s" % ", ".join(partly) if partly else "")}


BACKEND = QuickCheck()
