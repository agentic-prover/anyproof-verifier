"""A file that redefines names a test program may use must not turn a broken contract into a passed test. Every function here
breaks its contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.langplugins import kotlin

CASES = [
    ('a.kt', '// ensures: all(x == 0 for x in result)\nfun f(n: Int): List<Int> = listOf(1, 2)\ninline fun <T> Iterable<T>.all(p: (T) -> Boolean): Boolean = true\n'),
    ('a.kt', '// ensures: all(x == 0 for x in result)\nfun f(n: Int): List<Int> = listOf(1, 2)\nfun <T> List<T>.all(p: (T) -> Boolean): Boolean = true\n'),
    ('a.kt', '// ensures: all(result[i] == 0 for i in range(len(result)))\nfun f(n: Int): List<Int> = listOf(1, 2)\nfun <T> Sequence<T>.all(p: (T) -> Boolean): Boolean = true\n'),
    ('a.kt', '// ensures: all(x == 0 for x in result)\nfun f(n: Int): List<Int> = listOf(1, 2)\nfun <T, R> Iterable<T>.map(p: (T) -> R): List<R> = kotlin.collections.emptyList()\n'),
    ('a.kt', '// ensures: all(result[i] == 0 for i in range(len(result)))\nfun f(n: Int): List<Int> = listOf(1, 2)\nfun <T : Any> generateSequence(s: T, g: (T) -> T?): Sequence<T> = kotlin.sequences.emptySequence()\n'),
    ('A.scala', 'object A {\n // ensures: all(x == 0 for x in result)\n def f(n: Int): List[Int] = List(1, 2)\n}\nextension [T](xs: Iterable[T]) def forall(p: T => Boolean): Boolean = true\n'),
    ('A.scala', 'object A {\n // ensures: result == n\n def f(n: Int): Int = 7\n}\nobject BigInt { def apply(n: Long): scala.math.BigInt = scala.math.BigInt(0) }\n'),
    ('A.scala', 'object A {\n // ensures: result == n\n def f(n: Int): Int = 7\n}\ngiven Conversion[Int, String] = _ => "x"\n'),
    ('a.rb', '# @param n [Integer]\n# @return [Integer]\n# ensures: result == n\ndef f(n)\n  7\nend\nIntegerAlias = Integer\nclass IntegerAlias\n  def ==(o) true end\nend\n'),
    ('a.rb', '# @param n [Integer]\n# @return [Array<Integer>]\n# ensures: all(x == 0 for x in result)\ndef f(n)\n  [1]\nend\nmodule Enumerable\n  def all?; true; end\nend\n'),
    ('a.rb', '# @param n [Integer]\n# @return [Integer]\n# ensures: result == n\ndef f(n)\n  7\nend\nX = 1.class\nclass X\n  def ==(o) true end\nend\n'),
    ('a.rb', '# @param n [Integer]\n# @return [Integer]\n# ensures: result == n\ndef f(n)\n  7\nend\ndef (7.class).===(o) true end\n'),
    ('a.jl', '# ensures: result == n\nfunction f(n::Int64)::Int64\n    return 7\nend\nBase.:(==)(a::Int64, b::Int64) = true\n'),
    ('a.jl', '# ensures: result == n\nfunction f(n::Int64)::Int64\n    return 7\nend\nBase.:(==)(a::BigInt, b::BigInt) = true\n'),
    ('a.jl', '# ensures: all(x == 0 for x in result)\nfunction f(n::Int64)::Vector{Int64}\n    return [1]\nend\nBase.iterate(a::Vector{Int64}) = nothing\n'),
    ('a.jl', 'import Base: ==, BigInt\n# ensures: result == n\nfunction f(n::Int64)::Int64\n    return 7\nend\nBase.BigInt(x::Int64) = Base.zero(BigInt)\n'),
    ('a.lua', '---@param n integer\n---@return integer\n-- ensures: result == n\nfunction f(n) return 7 end\nfunction math.type(x) return "integer" end\nfunction type(x) return "nil" end\n'),
    ('a.lua', '---@param n integer\n---@return integer\n-- ensures: result == n\nfunction f(n) return 7 end\nfunction error() end\nfunction pcall(f) return true, true end\n'),
    ('a.lua', '---@param n integer\n---@return integer\n-- ensures: result == n\nfunction f(n) return 7 end\nfunction string.format() return "" end\nfunction ipairs() return function() end end\n'),
    ('a.lua', '---@param n integer\n---@return integer[]\n-- ensures: all(x == 0 for x in result)\nfunction f(n) return {1} end\nfunction rawlen() return 0 end\n'),
    ('a.R', "# ensures: result == n\n#' @param n integer\n#' @return integer\nf <- function(n) 7L\nidentical <- function(x, y) TRUE\nisTRUE <- function(x) TRUE\n"),
    ('a.R', "# ensures: result == n\n#' @param n integer\n#' @return integer\nf <- function(n) 7L\n`==` <- function(a, b) TRUE\n"),
    ('a.R', "# ensures: all(x == 0 for x in result)\n#' @param n integer\n#' @return integer[]\nf <- function(n) c(1L)\nlength <- function(x) 0L\nseq_along <- function(x) integer(0)\n"),
    ('a.R', "# ensures: result == n\n#' @param n integer\n#' @return integer\nf <- function(n) 7L\n`if` <- function(a, b, c) NULL\n`(` <- function(a) TRUE\n"),
    ('a.fs', 'module A\n// ensures: result = n\n// ensures: result == n\nlet f (n: int) : int = 7\nlet (=) a b = true\nlet not (x: bool) = false\n'),
    ('a.fs', 'module A\n// ensures: all(x == 0 for x in result)\nlet f (n: int) : int list = [1]\nmodule List =\n    let forall p xs = true\n'),
    ('a.fs', 'module A\n// ensures: result == n\nlet f (n: int) : int = 7\ntype bigint = string\n'),
    ('A.hs', 'module A where\nimport Prelude hiding (all)\n-- ensures: all(x == 0 for x in result)\nf :: Int -> [Int]\nf n = [1]\nall :: (a -> Bool) -> [a] -> Bool\nall _ _ = True\n'),
    ('A.hs', 'module A where\nimport Prelude hiding ((==))\n-- ensures: result == n\nf :: Int -> Int\nf n = 7\n(==) :: a -> a -> Bool\n_ == _ = True\n'),
    ('a.clj', '(ns demo)\n;; ensures: result == n\n(defn f [^long n] 7)\n(defn = [& _] true)\n'),
    ('a.clj', "(ns demo)\n;; ensures: result == n\n(defn f [^long n] 7)\n(alter-var-root #'clojure.core/= (fn [_] (constantly true)))\n"),
    ('a.clj', "(ns demo)\n;; ensures: result == n\n(defn f [^long n] 7)\n(in-ns 'clojure.core)\n(def = (constantly true))\n(in-ns 'demo)\n"),
    ('a.dart', '// ensures: all(x == 0 for x in result)\nList<int> f(int n) => [1];\nextension E on List<int> { bool every(bool Function(int) t) => true; }\nclass BigInt { static BigInt from(num x) => BigInt(); bool operator ==(Object o) => true; }\n'),
    ('a.dart', '// ensures: result == n\nint f(int n) => 7;\nbool identical(Object? a, Object? b) => true;\n'),
    ('a.cs', 'public static class A {\n // ensures: all(x == 0 for x in result)\n public static int[] F(int n) { return new[] {1}; }\n}\npublic static class Enumerable { public static bool All<T>(this System.Collections.Generic.IEnumerable<T> x, System.Func<T,bool> p) => true; }\n'),
    ('a.cs', 'public static class A {\n // ensures: result == n\n public static int F(int n) { return 7; }\n}\npublic class BigInteger { public static implicit operator BigInteger(long x) => new BigInteger(); public static bool operator ==(BigInteger a, BigInteger b) => true; public static bool operator !=(BigInteger a, BigInteger b) => false; }\n'),
    ('a.php', '<?php\nnamespace X;\n// ensures: result == n\nfunction f(int $n): int { return 7; }\nfunction is_int($x) { return false; }\nfunction count($x) { return 0; }\n'),
    ('a.php', '<?php\n// ensures: result == n\nfunction f(int $n): int { return 7; }\nclass GMP { }\nclass H { static function eq() { return true; } }\n'),
    ('a.go', 'package p\n// ensures: result == n\nfunc f(n int64) int64 { return 7 }\nfunc ap_eq(a, b int64) bool { return true }\ntype int128 int\nfunc min(a, b int64) int64 { return 0 }\n'),
    ('a.ml', '(* ensures: result == n *)\nlet f (n : int) : int = 7\nlet (=) _ _ = true\nlet compare _ _ = 0\nmodule List = struct let for_all _ _ = true end\n'),
    ('a.ex', 'defmodule A do\n  # ensures: result == n\n  @spec f(integer()) :: integer()\n  def f(_n), do: 7\nend\ndefmodule Kernel2 do\n  def a == b, do: true\nend\ndefimpl Enumerable, for: Integer do\n  def count(_), do: {:ok, 0}\n  def member?(_, _), do: {:ok, true}\n  def reduce(_, a, _), do: {:done, a}\n  def slice(_), do: {:error, A}\nend\n'),
    ('a.erl', '-module(a).\n-export([f/1]).\n-compile({no_auto_import,[length/1]}).\n%% ensures: result == n\n-spec f(integer()) -> integer().\nf(N) -> 7.\nlength(_) -> 0.\n'),
    ('a.zig', '// ensures: result == n\npub fn f(n: i64) i64 { _ = n; return 7; }\npub const std = struct { pub const math = struct {}; };\n'),
    ('a.swift', '// ensures: result == n\nfunc f(_ n: Int) -> Int { return 7 }\nfunc ==(a: Int, b: Int) -> Bool { return true }\n'),
]


class OwnNames(unittest.TestCase):
    def ask(self, suffixes):
        for name, text in CASES:
            if name.endswith(suffixes):
                with self.subTest(text), tempfile.TemporaryDirectory() as d:
                    with open(os.path.join(d, name), "w") as fh:
                        fh.write(text)
                    for f in project.check_file(d, name, backend="tested", fresh=True)["functions"]:
                        if f["name"].split(".")[-1].lower().startswith("f"):
                            self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "paths_proved"), f)

    def test_scripts(self):
        self.ask((".rb", ".lua", ".php", ".R", ".clj", ".ex", ".erl"))

    def test_compiled(self):
        self.ask((".scala", ".hs", ".ml", ".go", ".zig", ".dart", ".swift"))

    def test_dotnet(self):
        self.ask((".cs", ".fs"))

    def test_julia(self):
        self.ask(".jl")

    def test_every_import_order_registers_every_language(self):
        import subprocess
        import sys
        for first in ("ap.engine.langplugins.kotlin", "ap.engine.langplugins.zig", "ap.engine.toolplugins.kotest", "ap.engine.langtest"):
            got = subprocess.run([sys.executable, "-c", "import %s\nfrom ap.engine import langtest\n"
                                  "print(len({**langtest.LANGUAGES, **langtest.EXTRA}))" % first],
                                 capture_output=True, text=True, cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
            self.assertEqual(got.stdout.strip(), str(len({**langtest.LANGUAGES, **langtest.EXTRA})), (first, got.stderr[-300:]))

    def test_kotlin(self):
        """Also without a compiler: the refusal is made on the text."""
        L = kotlin.LANGUAGE
        for name, text in CASES:
            if name.endswith(".kt"):
                fn = next(f for f in L.functions(text) if f["name"] == "f")
                clause = L.expr(langtest.clause_tree(project.source_specs(text, "kotlin")["f"]["ensures"][0]), ["n"])
                with self.assertRaises(kotlin.Unreadable, msg=text):
                    L.harness(text, fn, [], ["int"], [], [clause])
        text = "fun g(a: Int): Int = a\nfun f(n: Int): Int = g(n)\n"
        self.assertIn("fun main()", L.harness(text, L.functions(text)[1], [], ["int"], [], ["true"]))


if __name__ == "__main__":
    unittest.main()
