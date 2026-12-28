"""Eris as an AnyProof method: PHP functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import eris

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
        report = project.check_file(d, "unit.php", fresh=True, backend="eris")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(eris.BACKEND.detect(), "Eris is not installed")
class ErisTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE)

    def failing(self, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        spec = project.source_specs(SOURCE, "php")[name]
        got = eris.BACKEND.check(SOURCE, "php", name, spec, {})
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(langtest.LANGUAGES["php"], SOURCE, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_correct_function_is_tested(self):
        for name in ("clamp", "shout"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "eris")
            self.assertIn("not a proof", f["reason"])

    def test_wrong_functions_are_found_and_shrunk(self):
        x = self.failing("wrong_max")
        self.assertLess(x["a"], x["b"])
        self.assertGreater(self.failing("late")["x"], 4711)
        self.assertEqual(self.failing("first"), {"xs": []})

    def test_the_largest_integer_is_tried(self):
        self.assertEqual(self.failing("next_one"), {"x": 2 ** 63 - 1})

    def test_what_cannot_be_stated_or_run_is_not_a_pass(self):
        for name in ("never", "unknown", "declined"):
            self.assertIn(self.got[name]["status"], ("unsupported", "inconclusive"), self.got[name])
        f = check(OUTSIDE)["f"]
        self.assertIn(f["status"], ("unsupported", "inconclusive"), f)


if __name__ == "__main__":
    unittest.main()
