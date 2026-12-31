"""Generated inputs near the limits of the declared types and near what the requires clauses state (ap/engine/langtest.py), and number suffixes in clauses."""
import os
import shutil
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from ap.engine import langtest, project, testing, universal  # noqa: E402


class Suffixes(unittest.TestCase):
    def test_a_suffix_is_not_part_of_the_number(self):
        for a, b in (("x <= 4294967295U", "x <= 4294967295"), ("x < 1LL", "x < 1"), ("x == 0xFFuL", "x == 0xFF"), ("x == 0x1L", "x == 0x1"), ("x < 5u32", "x < 5"), ("x < 1_000i64", "x < 1_000"),
                     ("x < 18446744073709551615ull", "x < 18446744073709551615")):
            self.assertEqual(universal.c_ops(a), b)
            self.assertEqual(langtest.c_ops(a), b)

    def test_nothing_else_is_changed(self):
        for t in ("a1L == x", "s == '5L'", 's == "10U"', "x == 1.5f", "x == 0x1u8z", "x == 12Lu8"):
            self.assertEqual(universal.c_ops(t), t)
            self.assertEqual(langtest.c_ops(t), t)


class Ranges(unittest.TestCase):
    def test_what_the_clauses_state(self):
        spec = {"requires": ["0 <= x && x < 10", "y >= -3", "x + y < 5", "3 < y || y == 0", "5 >= y"]}
        self.assertEqual(langtest.stated(spec, "x", -100, 100), (0, 9))
        self.assertEqual(langtest.stated(spec, "y", -100, 100), (-3, 5))
        self.assertEqual(langtest.stated({}, "y", -100, 100), (-100, 100))

    def test_numbers_of_a_file(self):
        self.assertEqual(langtest.numbers("x < 1_048_576 && y == 0xFFu32 && a1 == 4294967295U"), [255, 1048576, 4294967295])


def run(lang, text):
    spec = project.source_specs(text, lang)
    name = next(iter(spec))
    return testing.RUNNERS[lang](text, name, spec[name])


@unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
class Rust(unittest.TestCase):
    def test_a_fault_at_the_end_of_an_unsigned_type(self):
        got = run("rust", "// ensures: result == (a == b)\npub fn f(a: u32, b: u32) -> bool { if a == u32::MAX { return false; } a == b }\n")
        self.assertEqual(got["failure"]["inputs"], {"a": 4294967295, "b": 4294967295})

    def test_a_fault_at_a_number_with_groups(self):
        self.assertEqual(run("rust", "// ensures: result == (n <= 1048576)\npub fn f(n: u64) -> bool { n < 1_048_576 }\n")["failure"]["inputs"], {"n": 1048576})

    def test_right_code_passes(self):
        got = run("rust", "// ensures: result == (a == b)\npub fn f(a: u64, b: u64) -> bool { a == b }\n")
        self.assertIsNone(got["failure"])
        self.assertTrue(got["ran"])

    def test_a_count_to_the_limit_does_not_take_long_or_change_the_answer(self):
        got = run("rust", "// ensures: result == 1\npub fn f(n: u64) -> u64 { let mut i: u64 = 0; let mut r: u64 = 1; while i < n { i += 1; r = r.rotate_left(64); } r }\n")
        self.assertIsNone(got.get("failure"))


@unittest.skipUnless(shutil.which("javac"), "javac is not installed")
class Java(unittest.TestCase):
    def test_inside_the_stated_range(self):
        got = run("java", "class A {\n  // requires: 0 <= cents && cents <= 21474836\n  // requires: 0 <= percent && percent <= 100\n  // ensures: result >= 0\n"
                          "  static int f(int cents, int percent) { return cents * percent + 50 < 0 ? -1 : 1; }\n}\n")
        self.assertEqual(got["failure"]["inputs"], {"cents": 21474836, "percent": 100})


if __name__ == "__main__":
    unittest.main()
