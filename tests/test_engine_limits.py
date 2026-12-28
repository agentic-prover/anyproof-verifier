"""64-bit integers that wrap at the limit of their type are found by testing, without an input given."""
import unittest

from ap.engine import langtest, project
from ap.engine.backends import find_tool

ADD = {
    "go": "package p\n\n// ensures: result == a + b\nfunc add(a int64, b int64) int64 {\n\treturn a + b\n}\n",
    "kotlin": "// ensures: result == a + b\nfun add(a: Long, b: Long): Long = a + b\n",
    "swift": "// ensures: result == a + b\nfunc add(_ a: Int, _ b: Int) -> Int { return a + b }\n",
    "scala": "// ensures: result == a + b\ndef add(a: Long, b: Long): Long = a + b\n",
    "csharp": "public static class C {\n    // ensures: result == a + b\n    public static long Add(long a, long b) { return a + b; }\n}\n",
    "dart": "// ensures: result == a + b\nint add(int a, int b) => a + b;\n",
    "php": "<?php\n// ensures: result == a + b\nfunction add(int $a, int $b): int { return $a + $b; }\n",
    "julia": "# ensures: result == a + b\nfunction add(a::Int64, b::Int64)::Int64\n    return a + b\nend\n",
    "haskell": "module M where\n\n-- ensures: result == a + b\nadd :: Int -> Int -> Int\nadd a b = a + b\n",
    "lua": "-- ensures: result == a + b\n--- @param a integer\n--- @param b integer\n--- @return integer\n"
           "function add(a, b)\n  return a + b\nend\n",
    "java": "public class A {\n    // ensures: result == a + b\n    public static long add(long a, long b) { return a + b; }\n}\n",
    "rust": "// ensures: result == a + b\npub fn add(a: i64, b: i64) -> i64 { a.wrapping_add(b) }\n",
    "ocaml": "(* ensures: result == a + b *)\nlet add (a : int) (b : int) : int = a + b\n",
    "zig": "// ensures: result == a + b\npub fn add(a: i64, b: i64) i64 {\n    return a +% b;\n}\n",
    "fsharp": "module M\n// ensures: result == a + b\nlet add (a: int64) (b: int64) : int64 = a + b\n",
    "clojure": ";; ensures: result == a + b\n(defn add [^long a ^long b] (unchecked-add a b))\n",
}


def run(lang, text):
    plug = langtest.LANGUAGES.get(lang) or langtest.EXTRA.get(lang)
    if any(not find_tool(p) for p in plug.needs):
        raise unittest.SkipTest("%s is not installed" % lang)
    name = next(f["name"] for f in plug.functions(text) if f["name"].lower().endswith("add"))
    return langtest.test(plug, text, name, project.source_specs(text, lang)[name])


def case(lang):
    def test(self):
        got = run(lang, ADD[lang])
        f = got.get("failure")
        self.assertTrue(f, got)
        self.assertGreater(max(abs(v) for v in f["inputs"].values()), 2 ** 60)
        guarded = ADD[lang].replace("ensures: result == a + b", "ensures: result == a + b or a + b > 4000000000000000000 "
                                    "or a + b < 0 - 4000000000000000000")
        if lang == "php":           # there the sum becomes a float, which `: int` refuses with a TypeError
            self.assertIn("TypeError", f["outcome"])
            return
        if lang == "swift":         # there the sum traps
            self.assertIn("trapped", f["outcome"])
            return
        got = run(lang, guarded)
        self.assertFalse(got.get("failure"), got)
        self.assertTrue(got.get("ran"), got)
    return test


class WideIntegers(unittest.TestCase):
    pass


for _lang in ADD:
    setattr(WideIntegers, "test_%s" % _lang, case(_lang))


class Smallest(unittest.TestCase):
    def test_the_smallest_value_is_among_the_cases(self):
        for lang, text in sorted(ADD.items()):
            with self.subTest(lang):
                plug = langtest.LANGUAGES.get(lang) or langtest.EXTRA[lang]
                fn = plug.functions(text)[0]
                bits = langtest.WIDE[lang]["".join(fn["params"][0][1].split())]
                cases = langtest.at_the_limits(plug, text, fn, ["int", "int"], 20261228)
                self.assertTrue(any(-2 ** bits in c for c in cases), cases)


class Loops(unittest.TestCase):
    def test_a_function_that_counts_is_not_run_at_the_limits(self):
        plug = langtest.LANGUAGES["haskell"]
        for body, runs in (("f n = if n > 0 then 1 + f (n - 1) else 0", False), ("f n = n + 1", True)):
            text = "module M where\n\nf :: Int -> Int\n%s\n" % body
            got = langtest.at_the_limits(plug, text, plug.functions(text)[0], ["int"], 1)
            self.assertEqual(bool(got), runs, body)


if __name__ == "__main__":
    unittest.main()
