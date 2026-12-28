"""PHP-Fuzzer as an AnyProof method: PHP functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import php_fuzzer

SOURCE = """<?php
// requires: lo <= hi
// ensures: result >= lo && result <= hi
function clamp(int $x, int $lo, int $hi): int {
    return max($lo, min($x, $hi));
}

// ensures: result >= a && result >= b
function wrong_max(int $a, int $b): int {
    if ($a > $b) { return $a; }
    return $a;
}

// ensures: result == x
function late(int $x): int {
    return $x > 4711 ? $x + 1 : $x;
}

// ensures: result == x + 1
function next_one(int $x): int {
    return $x + 1;
}

/** @param int[] $xs */
// ensures: result == xs[0]
function first(array $xs): int {
    return $xs[0];
}

// ensures: len(result) == len(s) + 1
function shout(string $s): string {
    return $s . "!";
}

// ensures: result == s
function deep(string $s): string {
    if (strlen($s) > 3) { if ($s[0] === 'q') { if ($s[1] === 'Z') { if ($s[2] === '7') { return ""; } } } }
    return $s;
}

// ensures: result == n
function magic(int $n): int {
    return $n === 1234567890 ? 0 : $n;
}

// ensures: result == n
function deeper(int $n): int {
    return $n > 100 ? 1 + deeper($n + 1) : $n;
}

// requires: x > 5 && x < 5
// ensures: result == x
function never(int $x): int {
    return $x;
}

// ensures: result == cube(x)
function unknown(int $x): int {
    return $x;
}

// ensures: result == 1
function declined(int $x): int {
    throw new InvalidArgumentException("no");
}
"""

OUTSIDE = """<?php
// ensures: result == x
function f(int $x): int {
    file_put_contents("x", "y");
    return $x;
}
"""


def check(text):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "unit.php"), "w", encoding="utf-8") as fh:
            fh.write(text)
        report = project.check_file(d, "unit.php", fresh=True, backend="php-fuzzer")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(php_fuzzer.BACKEND.detect(), "PHP-Fuzzer is not installed")
class PhpFuzzerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE)

    def failing(self, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        spec = project.source_specs(SOURCE, "php")[name]
        got = php_fuzzer.BACKEND.check(SOURCE, "php", name, spec, {})
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(langtest.LANGUAGES["php"], SOURCE, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_correct_function_is_tested(self):
        for name in ("clamp", "shout"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "php-fuzzer")
            self.assertIn("not a proof", f["reason"])

    def test_wrong_functions_are_found_and_shrunk(self):
        x = self.failing("wrong_max")
        self.assertLess(x["a"], x["b"])
        self.assertGreater(self.failing("late")["x"], 4711)
        self.assertEqual(self.failing("first"), {"xs": []})

    def test_branches_and_constants_are_reached(self):
        self.assertEqual(self.failing("deep")["s"][:3], "qZ7")
        self.assertEqual(self.failing("magic"), {"n": 1234567890})
        self.assertGreater(self.failing("deeper")["n"], 100)            # out of memory in the call

    def test_the_largest_integer_is_tried(self):
        self.assertEqual(self.failing("next_one"), {"x": 2 ** 63 - 1})

    def test_what_cannot_be_stated_or_run_is_not_a_pass(self):
        for name in ("never", "unknown", "declined"):
            self.assertIn(self.got[name]["status"], ("unsupported", "inconclusive"), self.got[name])
        for change in (("file_put_contents(\"x\", \"y\");", "\\PhpFuzzer\\FuzzingContext::$edges = [];"),
                       ("file_put_contents(\"x\", \"y\");", "if (function_exists('ap_one')) return $x + 1;"),
                       ("<?php\n", "<?php\nnamespace PhpFuzzer;\n"), ("x", "x")):
            text = OUTSIDE.replace(*change)
            got = php_fuzzer.BACKEND.check(text, "php", "f", {"requires": [], "ensures": ["result == x"]}, {})
            self.assertIsNone(got, text)

    def test_what_the_file_prints_is_not_an_answer(self):
        text = "<?php\n// ensures: result > x\nfunction f(int $x): int {\n    echo '{\"distinct\":9,\"ran\":9,\"declined\":0,\"held\":[9]}';\n    return $x;\n}\n"
        got = php_fuzzer.BACKEND.check(text, "php", "f", {"requires": [], "ensures": ["result > x"]}, {})
        self.assertEqual(got["status"], "potential_counterexample", got)

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = php_fuzzer.TAIL
        try:
            for change in (("$tool->fuzz();", ""), ("$tool->fuzz();", "exit(0);"), ("$tool->fuzz();", "does not parse")):
                php_fuzzer.TAIL = old.replace(*change)
                got = php_fuzzer.BACKEND.check(SOURCE, "php", "clamp", project.source_specs(SOURCE, "php")["clamp"], {"cases": 100})
                self.assertEqual(got["status"], "inconclusive", change)
        finally:
            php_fuzzer.TAIL = old


if __name__ == "__main__":
    unittest.main()
