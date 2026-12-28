"""StreamData as an AnyProof method: Elixir functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import streamdata

SOURCE = """defmodule Unit do
  # requires: lo <= hi
  # ensures: result >= lo and result <= hi
  @spec clamp(integer(), integer(), integer()) :: integer()
  def clamp(x, lo, hi), do: max(lo, min(x, hi))

  # ensures: result >= a and result >= b
  @spec wrong_max(integer(), integer()) :: integer()
  def wrong_max(a, b) when a > b, do: a
  def wrong_max(a, _b), do: a

  # ensures: result == x
  @spec late(integer()) :: integer()
  def late(x) when x > 4711, do: x + 1
  def late(x), do: x

  # ensures: result == x
  @spec big(integer()) :: integer()
  def big(x), do: trunc(x / 1)

  # ensures: len(result) == len(s)
  @spec shout(String.t()) :: String.t()
  def shout(s), do: s <> "!"

  # requires: n >= 0 and n < 60
  # ensures: result >= 1
  @spec fact(non_neg_integer()) :: pos_integer()
  def fact(0), do: 1
  def fact(n), do: n * fact(n - 1)

  # ensures: result == xs[0]
  @spec first([integer()]) :: integer()
  def first(xs), do: hd(xs)

  # ensures: result.x == x
  @spec pair(integer()) :: {integer(), integer()}
  def pair(x), do: {x, x}

  # ensures: result == x
  @spec declined(integer()) :: integer()
  def declined(x), do: raise(ArgumentError, "no #{x}")
end
"""

OUTSIDE = """defmodule Unit do
  # ensures: result == x
  @spec f(integer()) :: integer()
  def f(x) do
    File.write("x", "y")
    x
  end
end
"""

RETYPED = """defmodule Unit do
  @type byte() :: 1000..2000
  # ensures: result > 500
  @spec f(byte()) :: integer()
  def f(x), do: x
end
"""


def check(text):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "unit.ex"), "w", encoding="utf-8") as fh:
            fh.write(text)
        report = project.check_file(d, "unit.ex", fresh=True, backend="streamdata")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(streamdata.BACKEND.detect(), "StreamData is not installed")
class StreamDataTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE)

    def failing(self, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        spec = project.source_specs(SOURCE, "elixir")[name]
        got = streamdata.BACKEND.check(SOURCE, "elixir", name, spec, {})
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(streamdata.BACKEND.plug, SOURCE, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_correct_function_is_tested(self):
        for name in ("clamp", "fact"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "streamdata")
            self.assertIn("not a proof", f["reason"])

    def test_wrong_functions_are_found(self):
        x = self.failing("wrong_max")
        self.assertLess(x["a"], x["b"])
        self.assertGreater(self.failing("late")["x"], 4711)
        x = self.failing("big")["x"]
        self.assertNotEqual(int(float(x)), x)
        self.assertEqual(self.failing("shout"), {"s": ""})
        self.assertEqual(self.failing("first"), {"xs": []})

    def test_a_failure_only_the_tool_finds_is_confirmed(self):
        f = self.got["big"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("counterexample_confirmed", "streamdata"), f)

    def test_what_cannot_be_stated_or_run_is_not_a_pass(self):
        for name in ("pair", "declined"):
            self.assertIn(self.got[name]["status"], ("unsupported", "inconclusive"), self.got[name])
        for text in (OUTSIDE, RETYPED):
            f = check(text)["f"]
            self.assertIn(f["status"], ("unsupported", "inconclusive"), f)


if __name__ == "__main__":
    unittest.main()
