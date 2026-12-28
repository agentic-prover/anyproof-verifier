"""Ruby is tested against its contracts (there is no proof method for it), and says so."""
import shutil
import unittest

RUBY = r"""# @param x [Integer]
# @param lo [Integer]
# @param hi [Integer]
# requires: lo <= hi
# ensures: result >= lo && result <= hi
# ensures: (x >= lo && x <= hi) ==> result == x
def clamp(x, lo, hi)
  x < lo ? lo : (x > hi ? hi : x)
end

# @param xs [Array<Integer>]
# requires: len(xs) > 0
# ensures: all(xs[k] <= result for k in range(len(xs)))
# ensures: exists(k, 0, len(xs), xs[k] == result)
def max_of(xs)
  m = xs[0]
  xs.each { |x| m = x if x > m }
  m
end

# @param xs [Array<Integer>]
# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
def max_wrong(xs)
  m = 0
  xs.each { |x| m = x if x > m }
  m
end

# @param xs [Array<Integer>]
# @param i [Integer]
# requires: i >= 0
# ensures: result == xs[i] + 1
def bump(xs, i)
  xs[i] + 1
end

# @param a [Integer]
# @param b [Integer]
# requires: b != 0
# ensures: result == a // b
# ensures: a == b * tdiv(a, b) + rem(a, b)
# ensures: abs(rem(a, b)) < abs(b) && (rem(a, b) == 0 || (rem(a, b) < 0) == (a < 0))
def floor_div(a, b)
  a / b
end

# @param s [String]
# @param flag [Boolean]
# ensures: len(result) == len(s)
# ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
# ensures: old(s) == s
def backwards(s, flag)
  s.reverse
end

# ensures: result >= 0
def untyped(n)
  n * n
end

# @param n [Integer]
# @param step [Integer]
# ensures: result >= n
def with_default(n, step = 1)
  n + step
end

class Counter
  # @param n [Integer]
  # ensures: result == n
  def same(n)
    n
  end
end
"""

RUBY_OUTSIDE = r"""# @param n [Integer]
# ensures: result >= 0
def reads(n)
  File.read("/etc/passwd").length + n
end
"""

# Clauses that Ruby would answer silently (nil for an index out of range, a negative index
# counted from the end, 0 as a true value) are not evaluable, and a clause that was never
# evaluated is never reported as held.
RUBY_UNEVALUABLE = r"""# @param xs [Array<Integer>]
# ensures: xs[len(xs)] == xs[len(xs)]
def past_end(xs)
  0
end

# @param xs [Array<Integer>]
# requires: len(xs) > 0
# ensures: xs[0 - 1] == xs[len(xs) - 1]
def negative_index(xs)
  0
end

# @param n [Integer]
# ensures: result
def truthy(n)
  0
end

# @param n [Integer]
# requires: n > 0
# ensures: result > 0
def declines(n)
  raise ArgumentError, "no" if n > 3
  n
end

# @param n [Integer]
# ensures: result > 0
def always_declines(n)
  raise ArgumentError, "never"
end
"""

# A failure that appears only because of what earlier calls left behind is not a failure of
# the reported input, and is not reported as one.
RUBY_STATE = r"""CALLS = []

# @param n [Integer]
# ensures: result < 5
def counts(n)
  CALLS << n
  CALLS.length
end
"""


@unittest.skipUnless(shutil.which("ruby"), "ruby is not installed")
class RubyTested(unittest.TestCase):

    def run_file(self, text):
        from ap.engine import project
        report = project.traced_report(text, "ruby", project.source_specs(text, "ruby"), 4000)
        return {f["name"]: f for f in report["functions"]}

    @classmethod
    def setUpClass(cls):
        cls.got = cls.run_file(cls, RUBY)

    def test_contracts_are_found_above_the_functions(self):
        from ap.engine import project
        specs = project.source_specs(RUBY, "ruby")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(len(specs["max_of"]["ensures"]), 2)

    def test_only_top_level_functions_are_listed(self):
        self.assertNotIn("same", self.got)
        self.assertEqual(self.got["clamp"]["line"], 7)

    def test_correct_function_over_integers(self):
        f = self.got["clamp"]
        self.assertEqual(f["status"], "tested_no_violation")
        self.assertIn("not a proof", f["reason"])
        self.assertIn("no proof method", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 50)
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def test_correct_function_over_arrays_with_quantifiers(self):
        self.assertEqual(self.got["max_of"]["status"], "tested_no_violation")

    def test_division_follows_the_clause_language(self):
        self.assertEqual(self.got["floor_div"]["status"], "tested_no_violation")

    def test_strings_booleans_and_old(self):
        self.assertEqual(self.got["backwards"]["status"], "tested_no_violation")

    def test_wrong_function_is_caught_with_a_real_input(self):
        f = self.got["max_wrong"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(len(xs) > 0 and all(x < 0 for x in xs))     # only an all-negative list breaks it
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertNotIn(0, xs)
        self.assertIn("exists", fail["clause"])

    def test_nil_arithmetic_is_a_failure_of_the_function(self):
        f = self.got["bump"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))     # the index is out of range
        self.assertGreaterEqual(fail["inputs"]["i"], 0)                             # and requires allows it
        self.assertIn("NoMethodError", fail["outcome"])
        self.assertIsNone(fail["clause"])

    def test_types_must_be_declared(self):
        for name in ("untyped", "with_default"):
            f = self.got[name]
            self.assertEqual(f["status"], "unsupported")
            self.assertIn("no values can be made for the type of", f["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        f = self.run_file(RUBY_OUTSIDE)["reads"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs", f["reason"])

    def test_a_clause_that_is_never_evaluated_is_not_reported_as_held(self):
        got = self.run_file(RUBY_UNEVALUABLE)
        for name in ("past_end", "negative_index", "truthy"):
            self.assertEqual(got[name]["status"], "unsupported", name)
            self.assertIn("could not be evaluated on any input", got[name]["reason"], name)
        # declining some inputs is not a failure; the others are checked
        self.assertEqual(got["declines"]["status"], "tested_no_violation")
        self.assertEqual(got["always_declines"]["status"], "unsupported")
        self.assertIn("on every input", got["always_declines"]["reason"])

    def test_a_failure_that_depends_on_earlier_calls_is_not_reported(self):
        f = self.run_file(RUBY_STATE)["counts"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("keeps state between calls", f["reason"])


if __name__ == "__main__":
    unittest.main()
