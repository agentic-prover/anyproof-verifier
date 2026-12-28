"""PHP is tested against its contracts, not proved. Each tested function is one run of `php`
(about a twentieth of a second), so the file below holds the runnable functions and is checked
once."""
import unittest

PHP_FILE = r'''<?php
declare(strict_types=1);

namespace Demo;

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
function clamp(int $x, int $lo, int $hi): int
{
    return $x < $lo ? $lo : ($x > $hi ? $hi : $x);
}

/**
 * The greatest element.
 *
 * @param int[] $xs
 * requires: len(xs) > 0
 * ensures: forall(k, 0, len(xs), xs[k] <= result)
 * ensures: exists(k, 0, len(xs), xs[k] == result)
 */
function maxOf(array $xs): int
{
    return max($xs);
}

/**
 * Wrong only when every element is negative.
 * @param int[] $xs
 */
// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
function maxWrong(array $xs): int
{
    $m = 0;
    foreach ($xs as $v) {
        if ($v > $m) {
            $m = $v;
        }
    }
    return $m;
}

/** @param int[] $xs */
// requires: i >= 0 && i <= len(xs)
// ensures: result == xs[i]
function pick(array $xs, int $i)
{
    return $xs[$i];
}

// PHP's int becomes a float without a word at 64 bits; `: int` then refuses the float.
// ensures: result == a * a * a
function cube(int $a): int
{
    return $a * $a * $a;
}

// The same without a declared result: the rounded float is returned.
// ensures: result == a * a * a
function cubeLoose(int $a)
{
    return $a * $a * $a;
}

// ensures: result == a + b
function add(int $a, int $b)
{
    return $a + $b;
}

/**
 * Sorts in place: the clause compares the list afterwards with the list at entry.
 * @param int[] $xs
 */
// ensures: len(xs) == len(old(xs))
// ensures: forall(k, 1, len(xs), xs[k - 1] <= xs[k])
// ensures: forall(k, 0, len(xs), exists(j, 0, len(xs), old(xs)[j] == xs[k]))
function sortIt(array &$xs): void
{
    sort($xs);
}

/**
 * The clause reads outside the list on every input: it has no value, which is not "false".
 * @param string[] $xs
 */
// ensures: result == xs[len(xs)]
function countOf(array $xs): int
{
    return count($xs);
}

// Declines negative numbers itself.
// ensures: result >= 0
// ensures: result * result <= x
function root(int $x): int
{
    if ($x < 0) {
        throw new \InvalidArgumentException("negative");
    }
    return (int) floor(sqrt($x));
}

// Declines with an Error class of its own making: still its own decision.
// ensures: result == x
function nonNegative(int $x): int
{
    if ($x < 0) {
        throw new \ValueError("negative");
    }
    return $x;
}

// ensures: result == tdiv(a, b)
function quotient(int $a, int $b): int
{
    return intdiv($a, $b);
}

/**
 * The library refuses a length below one.
 * @param int[] $xs
 */
// requires: n <= 3
// ensures: len(result) <= len(xs)
function chunks(array $xs, int $n): array
{
    return array_chunk($xs, $n);
}

// requires: n >= 0 && n <= 4
// ensures: len(result) == len(s) * n
function repeat(string $s, int $n): string
{
    return str_repeat($s, $n);
}

// ensures: result * 2.0 == x
function half(float $x): float
{
    return $x / 2;
}

// requires: n >= 0
// ensures: result >= 0
function depth(int $n): int
{
    return $n === 0 ? 0 : 1 + depth($n + 1);
}

final class MathX
{
    // requires: a > 0 && b > 0
    // ensures: result > 0 && a % result == 0 && b % result == 0
    public static function gcd(int $a, int $b): int
    {
        while ($b !== 0) {
            [$a, $b] = [$b, $a % $b];
        }
        return $a;
    }

    // ensures: result > 0
    public function instance(int $x): int
    {
        return 1;
    }

    // ensures: result > 0
    private static function hidden(int $x): int
    {
        return 1;
    }
}

// ensures: result > 0
function dflt(int $x, int $y = 3): int
{
    return 1;
}

// ensures: result > 0
function rest(int ...$xs): int
{
    return 1;
}

// ensures: result > 0
function maybe(?int $x): int
{
    return 1;
}

// ensures: result > 0
function bare(array $xs): int
{
    return 1;
}
'''

PHP_OUTSIDE = '''<?php
// ensures: result >= 0
function size(string $path): int
{
    return strlen(file_get_contents($path));
}
'''

PHP_STATE = '''<?php
// ensures: result > 0
function nextId(int $x): int
{
    static $seen = 0;
    $seen++;
    return $seen;
}
'''

PHP_GLOBAL = '''<?php
// ensures: result >= 0
function total(int $x): int
{
    global $sum;
    return $sum + $x;
}
'''

PHP_TOP = '''<?php
// ensures: result == x + 1
function inc(int $x): int
{
    return $x + 1;
}

echo inc(1), "\\n";
'''

PHP_CLOCK = '''<?php
// ensures: result >= x
function later(int $x): int
{
    return $x + time();
}
'''


def found():
    from ap.engine import backends
    return bool(backends.find_tool("php"))


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "php", project.source_specs(text, "php"), 4000)
    return {f["name"]: f for f in report["functions"]}


class Reading(unittest.TestCase):
    """The signature reader and the contract comments need no PHP."""

    def test_contracts_are_found_at_the_readers_lines(self):
        from ap.engine import project
        from ap.engine.langplugins.php import LANGUAGE
        rows = PHP_FILE.split("\n")
        read = {f["name"]: f for f in LANGUAGE.functions(PHP_FILE)}
        self.assertEqual(len(read), 23)
        for name, f in read.items():
            self.assertIn("function %s(" % name, rows[f["line"] - 1])
        specs = project.source_specs(PHP_FILE, "php")
        self.assertEqual(set(specs), set(read))
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        # written inside the doc comment, and written under it
        wanted = {"requires": ["len(xs) > 0"], "ensures": [
            "forall(k, 0, len(xs), xs[k] <= result)", "exists(k, 0, len(xs), xs[k] == result)"]}
        self.assertEqual(specs["maxOf"], wanted)
        self.assertEqual(specs["maxWrong"], wanted)
        self.assertEqual(specs["gcd"]["requires"], ["a > 0 && b > 0"])

    def test_kinds(self):
        from ap.engine.langplugins.php import LANGUAGE as L
        self.assertEqual([L.kind(t) for t in ("int", "bool", "string", "float")], ["int", "bool", "str", "float"])
        self.assertEqual([L.kind(t) for t in ("int[]", "string[]", "list<float>", "array<int, bool>", "int[][]", "list<list<int>>")],
                         ["list:int", "list:str", "list:float", "list:bool", "list:list:int", "list:list:int"])
        self.assertEqual([L.kind(t) for t in ("array", "mixed", "array<string, int>", "Foo[]", "callable", "")], [None] * 6)

    def test_parameter_types_come_from_the_declaration_and_the_doc_comment(self):
        from ap.engine.langplugins.php import LANGUAGE as L
        read = {f["name"]: f for f in L.functions(PHP_FILE)}
        kinds = lambda name: [L.kind(t) if t else None for _, t in read[name]["params"]]
        self.assertEqual(read["pick"]["params"], [("xs", "int[]"), ("i", "int")])
        self.assertEqual(kinds("sortIt"), ["list:int"])               # taken by reference
        self.assertEqual(kinds("countOf"), ["list:str"])
        self.assertEqual(kinds("half"), ["float"])
        self.assertEqual(read["clamp"]["php"]["call"], "\\Demo\\clamp")
        self.assertEqual(read["gcd"]["php"]["call"], "\\Demo\\MathX::gcd")
        self.assertEqual(read["dflt"]["params"], [("x", "int"), ("y", None)])
        self.assertEqual(read["rest"]["params"], [("xs", None)])
        self.assertEqual(kinds("maybe"), [None])                      # ?int: null is not generated
        self.assertEqual(kinds("bare"), [None])                       # an array of what?
        self.assertIn("instance method", read["instance"]["params"][0][0])
        self.assertIsNone(read["instance"]["params"][0][1])
        self.assertIn("not public", read["hidden"]["params"][0][0])
        # a class that is merely named like a scalar is not that scalar
        other = {f["name"]: f for f in L.functions("<?php\nfunction f(Integer $x, $y, self $z): int { return 1; }\n")}
        self.assertEqual([L.kind(t) if t else None for _, t in other["f"]["params"]], [None, None, None])

    def test_what_is_in_a_string_or_a_comment_is_not_code(self):
        from ap.engine.langplugins.php import LANGUAGE as L
        text = ('<?php\nconst GREETING = "function fake(int $x) { {$y["k"]} ";\n'
                "/* function ghost(int $x) { */\n"
                "$doc = <<<EOT\nfunction heredoc(int $x) {\nEOT;\n"
                "function real(string $s): int { $f = function (int $q) { return 1; }; return strlen('}'); }\n"
                "interface Shape { public static function make(int $n): int; }\n"
                "trait T { public static function viaTrait(int $n): int { return $n; } }\n")
        functions, refused = L.read(text)
        self.assertEqual([f["name"] for f in functions], ["real", "viaTrait"])
        self.assertEqual(functions[0]["line"], 7)
        self.assertIn("a method of a trait", functions[1]["params"][0][0])
        self.assertIn("code outside functions (line 4", refused)              # the assignment of $doc

    def test_code_that_runs_at_load_is_seen(self):
        from ap.engine.langplugins.php import LANGUAGE as L
        ok = "<?php\ndeclare(strict_types=1);\nnamespace A\\B;\nuse C\\{D, E};\nconst K = 3;\n#[Pure]\nfunction f(int $x): int { return $x; }\n?>\n"
        self.assertEqual(L.read(ok)[1], None)
        self.assertEqual(L.read(ok)[0][0]["php"]["call"], "\\A\\B\\f")
        for text, word in (("<?php\nfunction f(int $x): int { return $x; }\n$total = f(1);\n", "line 3"),
                           ("<?php\nif (!function_exists('f')) {\n    function f(int $x): int { return $x; }\n}\n", "line 2"),
                           ("<?php\nfunction f(int $x): int { return $x; }\n?>\n<p>page</p>\n", "outside <?php"),
                           ("<?php\nfunction f(string $x): string { return `ls $x`; }\n", "backticks"),
                           ("<html><?php function f(int $x): int { return $x; }\n", "no <?php")):
            self.assertIn(word, L.read(text)[1] or "")

    def test_values_are_written_with_their_declared_type(self):
        from ap.engine.langplugins.php import value
        from ap.engine.langtest import Unreadable
        self.assertEqual(value(-(2 ** 63), "int"), "(-9223372036854775807 - 1)")       # the plain literal is a float in PHP
        self.assertEqual(value([1, -2], "list:int"), "[1, (-2)]")
        self.assertEqual(value("a'b$c", "str"), '"a\'b\\$c"')
        self.assertEqual(value("plain $x", "str"), "'plain $x'")
        self.assertRaises(Unreadable, value, 2 ** 63, "int")                           # would arrive as a float


@unittest.skipUnless(found(), "php is not installed")
class Php(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(PHP_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation", "sortIt": "tested_no_violation",
            "root": "tested_no_violation", "nonNegative": "tested_no_violation", "repeat": "tested_no_violation",
            "half": "tested_no_violation", "gcd": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "pick": "counterexample_confirmed",
            "cube": "counterexample_confirmed", "cubeLoose": "counterexample_confirmed",
            "quotient": "counterexample_confirmed", "chunks": "counterexample_confirmed",
            "depth": "counterexample_confirmed", "add": "counterexample_confirmed",
            "countOf": "unsupported", "instance": "unsupported", "hidden": "unsupported", "dflt": "unsupported",
            "rest": "unsupported", "maybe": "unsupported", "bare": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxOf", "sortIt", "root", "nonNegative", "repeat", "half", "gcd"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [], name)       # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.got["maxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))          # only an all-negative list breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")

    def test_undefined_array_key_is_a_failure(self):
        fail = self.got["pick"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))    # allowed by requires, outside the list
        self.assertIsNone(fail["clause"])
        self.assertIn("warning: Undefined array key %d" % fail["inputs"]["i"], fail["outcome"])

    def test_int_that_became_a_float_is_a_type_error_where_int_is_declared(self):
        fail = self.got["cube"]["universal"]["failures"][0]
        self.assertGreaterEqual(abs(fail["inputs"]["a"]) ** 3, 2 ** 63)     # the cube is not a PHP int
        self.assertIsNone(fail["clause"])
        self.assertIn("TypeError", fail["outcome"])
        self.assertIn("Return value must be of type int, float returned", fail["outcome"])

    def test_int_that_became_a_float_breaks_a_clause_about_integers(self):
        fail = self.got["cubeLoose"]["universal"]["failures"][0]
        a = fail["inputs"]["a"]
        self.assertGreaterEqual(abs(a) ** 3, 2 ** 63)
        self.assertEqual(fail["clause"], "result == a * a * a")
        self.assertTrue(fail["outcome"].startswith("returns "))
        returned = float(fail["outcome"][len("returns "):])
        self.assertEqual(returned, float(a) * float(a) * float(a))          # what PHP computed
        self.assertNotEqual(int(returned), a ** 3)                          # and it is not the cube

    def test_overflow_on_a_given_input(self):
        from ap.engine import langtest, project
        spec = project.source_specs(PHP_FILE, "php")["add"]
        lang = langtest.LANGUAGES["php"]
        big = 2 ** 63 - 1
        got = langtest.test(lang, PHP_FILE, "add", spec, given=[[big, 2]])
        self.assertEqual(got["failure"], {"inputs": {"a": big, "b": 2}, "outcome": "returns 9.223372036854776e+18",
                                          "clause": "result == a + b"})
        self.assertNotEqual(int(9.223372036854776e+18), big + 2)
        got = langtest.test(lang, PHP_FILE, "add", spec, given=[[big - 1, 1]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))
        got = langtest.test(lang, PHP_FILE, "add", spec, given=[[-(2 ** 63), 0]])      # the least int, written without a float
        self.assertEqual((got["ran"], got["failure"]), (1, None))
        # a value that is no PHP int is not handed to the function as something else
        got = langtest.test(lang, PHP_FILE, "add", spec, given=[[2 ** 63, 0]])
        self.assertIn("not a PHP int", got["skipped"])

    def test_engine_and_library_errors_fail(self):
        fail = self.got["quotient"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertIsNone(fail["clause"])
        self.assertIn("DivisionByZeroError", fail["outcome"])
        fail = self.got["chunks"]["universal"]["failures"][0]
        self.assertLess(fail["inputs"]["n"], 1)
        self.assertIsNone(fail["clause"])
        self.assertIn("ValueError: array_chunk()", fail["outcome"])

    def test_own_exceptions_decline(self):
        # negative inputs were declined, not failed and not counted
        self.assertGreater(self.got["root"]["universal"]["tested"]["ran"], 0)
        self.assertGreater(self.got["nonNegative"]["universal"]["tested"]["ran"], 0)
        from ap.engine import langtest, project
        lang = langtest.LANGUAGES["php"]
        for name in ("root", "nonNegative"):
            got = langtest.test(lang, PHP_FILE, name, project.source_specs(PHP_FILE, "php")[name], given=[[-5]])
            self.assertIn("on every input", got["skipped"])

    def test_recursion_without_end_is_a_failure(self):
        fail = self.got["depth"]["universal"]["failures"][0]
        self.assertGreater(fail["inputs"]["n"], 0)
        self.assertIsNone(fail["clause"])
        self.assertIn("Allowed memory size", fail["outcome"])

    def test_clause_that_cannot_be_evaluated_is_not_false_and_not_held(self):
        f = self.got["countOf"]
        self.assertNotIn("failures", f["universal"])
        self.assertIn("could not be evaluated", f["reason"])
        self.assertIn("the contract was not tested", f["reason"])

    def test_uncallable_functions_are_not_run(self):
        self.assertIn("Not tested either", self.got["instance"]["reason"])
        self.assertIn("instance method", self.got["instance"]["reason"])
        self.assertIn("not public", self.got["hidden"]["reason"])
        self.assertIn("no values can be made for the type of y", self.got["dflt"]["reason"])
        for name, param in (("rest", "xs"), ("maybe", "x"), ("bare", "xs")):
            self.assertIn("no values can be made for the type of %s" % param, self.got[name]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        for text, name, word in ((PHP_OUTSIDE, "size", "file_get_contents"), (PHP_STATE, "nextId", "static $"),
                                 (PHP_GLOBAL, "total", "global $"), (PHP_CLOCK, "later", "time("),
                                 (PHP_TOP, "inc", "code outside functions (line 8: echo")):
            got = functions(text)
            self.assertEqual(got[name]["status"], "unsupported", name)
            self.assertIn("not run on generated inputs", got[name]["reason"], name)
            self.assertIn(word, got[name]["reason"], name)

    def test_warning_is_recorded_without_changing_the_run(self):
        # with a handler that throws, the function's own `catch` would hide the fault and the run
        # would not be the real one; here the function goes on as it does in production
        text = ("<?php\n/** @param int[] $xs */\n// ensures: result >= 0\n"
                "function first(array $xs): ?int\n{\n    try {\n        return $xs[0] ?? $xs[1];\n"
                "    } catch (\\Exception $e) {\n        return 0;\n    }\n}\n")
        from ap.engine import langtest, project
        got = langtest.test(langtest.LANGUAGES["php"], text, "first", project.source_specs(text, "php")["first"], given=[[[]]])
        self.assertEqual(got["failure"]["inputs"], {"xs": []})
        self.assertIsNone(got["failure"]["clause"])
        self.assertIn("warning: Undefined array key 1 (line 7)", got["failure"]["outcome"])

    def test_a_file_that_does_not_load_is_not_tested(self):
        text = "<?php\n// ensures: result == x\nfunction same(int $x): int { return $x }\n"
        got = functions(text)
        self.assertEqual(got["same"]["status"], "unsupported")
        self.assertIn("could not be loaded", got["same"]["reason"])


if __name__ == "__main__":
    unittest.main()
