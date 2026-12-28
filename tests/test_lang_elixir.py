"""Elixir is tested against its contracts (there is no proof method for it), and says so."""
import re
import unittest

FILE = r'''defmodule Demo do
  @moduledoc """
  Text with a "quote", a # and the words do and end:
      @spec clamp(atom()) :: atom()
      def clamp(x), do: x
  """
  require Integer
  alias Demo.Missing
  @limit 3

  @doc "Keeps x between lo and hi."
  # requires: lo <= hi
  # ensures: result >= lo && result <= hi
  # ensures: (x >= lo && x <= hi) ==> result == x
  @spec clamp(integer(), integer(), integer()) :: integer()
  def clamp(x, lo, _) when x < lo, do: lo

  def clamp(x, _, hi) when x > hi do
    hi
  end

  def clamp(x, _lo, _hi), do: x

  # requires: len(xs) > 0
  # ensures: forall(k, 0, len(xs), xs[k] <= result)
  # ensures: exists(k, 0, len(xs), xs[k] == result)
  @spec max_of([integer]) :: integer
  def max_of([h | t] = xs) when is_list(xs), do: Enum.reduce(t, h, fn x, m -> if x > m, do: x, else: m end)

  # requires: len(xs) > 0
  # ensures: exists(k, 0, len(xs), xs[k] == result)
  @spec max_wrong(list(integer())) :: integer()
  def max_wrong(xs), do: xs |> Enum.reduce(0, &max/2)

  # ensures: forall(k, 0, len(xs), xs[k] <= result)
  @spec max_enum([integer()]) :: integer()
  def max_enum(xs), do: Enum.max(xs)

  # ensures: result == n * n * n * n * n * n * n * n
  @spec power(integer()) :: integer()
  def power(n), do: n * n * n * n * n * n * n * n

  # ensures: result == tdiv(a, b)
  @spec unguarded_div(integer(), integer()) :: integer()
  def unguarded_div(a, b), do: div(a, b)

  # ensures: result == n
  @spec declines(integer()) :: integer()
  def declines(n) when n > @limit, do: raise(ArgumentError, "too large: #{n}")
  def declines(n) when n < -50, do: throw(:small)
  def declines(n), do: n

  # ensures: result == n
  @spec only_positive(integer()) :: integer()
  def only_positive(n) when n > 0, do: n

  # ensures: result == 1
  @spec to_int(String.t()) :: integer()
  def to_int(s) do
    _ = String.to_integer(s)
    1
  end

  # ensures: result == 1
  @spec key(integer()) :: integer()
  def key(n) do
    m = %{one: n}
    if n > 3, do: m.two, else: 1
  end

  # ensures: result == a
  @spec fetch(integer(), integer()) :: integer()
  def fetch(a, b), do: Map.fetch!(%{b => a}, 1)

  # ensures: len(result) == len(s)
  # ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
  @spec backwards(String.t()) :: String.t()
  def backwards(s), do: String.reverse(s)

  # ensures: result == (n % 2 == 0)
  @spec even?(integer()) :: boolean()
  def even?(n), do: Integer.is_even(n)

  # requires: len(xs) > 0
  # ensures: exists(k, 0, len(xs), xs[k] <= result)
  @spec mean([float()]) :: float()
  def mean(xs) do
    IO.puts("mean of #{inspect(xs)}")
    xs |> IO.inspect() |> Enum.each(&IO.puts/1)
    Enum.sum(xs) / length(xs)
  end

  # ensures: result >= 1 && result <= 10
  @spec small(1..10, pos_integer()) :: pos_integer()
  def small(a, b), do: min(a, b)

  # ensures: result == a + b
  @spec long_spec(
          a :: integer(),
          b :: integer()
        ) :: integer()
  def long_spec(0, 0), do: 0
  def long_spec(a, b), do: a + b

  # ensures: result == n
  @spec half(integer()) :: integer()
  def half(n), do: n / 1

  # ensures: result >= 0
  @spec found([integer()]) :: integer() | nil
  def found(xs), do: Enum.find(xs, fn x -> x > 0 end)

  # ensures: result > 0
  @spec spin(integer()) :: integer()
  def spin(n), do: spin(n + 1)

  # ensures: result == n
  def untyped(n), do: n

  # ensures: result == n
  @spec defaults(integer(), integer()) :: integer()
  def defaults(n, m \\ 1), do: n * m

  # ensures: result == 1
  @spec tuples({integer(), integer()}) :: integer()
  def tuples({a, _}), do: a

  # ensures: result == n
  @spec hidden(integer()) :: integer()
  defp hidden(n), do: n

  # ensures: result == n
  @spec shown(integer()) :: integer()
  def shown(n), do: hidden(n)

  # ensures: result == len(xs)
  @spec count([integer()]) :: integer()
  def count(xs), do: count(xs, 0)

  # ensures: result == len(xs) + acc
  @spec count([integer()], integer()) :: integer()
  def count([], acc), do: acc
  def count([_ | t] = xs, acc) when is_list(xs), do: count(t, acc + 1)
end
'''

TWO = '''defmodule A do
  # ensures: result == n + 1
  @spec f(integer()) :: integer()
  def f(n), do: n + 1
end

defmodule B do
  defmodule Error do
    defexception message: "no"
  end

  # ensures: result == n + 2
  @spec f(integer()) :: integer()
  def f(n), do: A.f(n) + 1

  # ensures: result == n
  @spec g(integer()) :: integer()
  def g(n) when n > 0, do: n
  def g(_), do: raise(B.Error)
end
'''

HEAD = '''defmodule Outside do
  %s
  # ensures: result == n
  @spec f(integer()) :: integer()
  def f(n) do
    %s
    n
  end
end
'''
IN_BODY = {         # a line of the function: what the reason names
    'File.read("/etc/passwd")': "File.read",
    "IO.gets(\"\")": "IO.gets",
    ":os.getpid()": ":os.getpid",
    "m = if n > 0, do: :os, else: :file\n    m.module_info()": "known only when it runs",
    "m = if n > 0, do: :os, else: :file\n    m.getpid": "getpid",
    "apply(:os, :getpid, [])": "apply",
    "f = &:os.getpid/0\n    f.()": "os",
    "Enum.each([n], &send(self(), &1))": "send",
    "[n] |> Enum.shuffle()": "Enum.shuffle",
    "Process\n    .put(:n, n)": "Process",
    "alias File, as: F\n    F.cwd()": "File",
    "n |> Kernel.apply(:getpid, [])": "Kernel.apply/3",
    "Kernel.self()": "Kernel.self",
}
IN_MODULE = {       # a line of the module, which runs while it is compiled
    '@x File.read("/etc/passwd")': "File.read",
    "@x (fn m -> m.module_info() end).(:os)": "known only when it runs",
    "@x :\"Elixir.File\".cwd()": "File.cwd",
    "use Bitwise": "use",
    "defmacro m(x), do: x": "defmacro",
    "@on_load :f": "@on_load",
}


def specs(text):
    from ap.engine import project
    return project.source_specs(text, "elixir")


def run_file(text):
    from ap.engine import project
    report = project.traced_report(text, "elixir", specs(text), 4000)
    return {f["name"]: f for f in report["functions"]}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("erl") and find_tool("elixir"))


@unittest.skipUnless(installed(), "elixir is not installed")
class ElixirTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.got = run_file(FILE)

    def passes(self, name, got=None):
        f = (got or self.got)[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 50)
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def refused(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])

    def test_contracts_are_found(self):
        got = specs(FILE)
        self.assertEqual(got["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(got["long_spec"], {"ensures": ["result == a + b"]})        # above a @spec of several lines
        self.assertEqual(len([n for n in self.got if n.startswith("clamp")]), 1)    # not the one in the text

    def test_correct_functions(self):
        for name in ("clamp", "max_of", "power", "backwards", "even?", "mean", "small", "long_spec", "shown"):
            with self.subTest(name):
                self.passes(name)

    def test_wrong_function_is_caught_with_a_real_input(self):
        fail = self.fails("max_wrong")
        xs = fail["inputs"]["xs"]
        self.assertTrue(len(xs) > 0 and all(x < 0 for x in xs))     # only an all-negative list breaks it
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertIn("exists", fail["clause"])

    def test_runtime_errors_are_failures(self):
        fail = self.fails("max_enum")
        self.assertEqual(fail["inputs"]["xs"], [])
        self.assertIn("Enum.EmptyError", fail["outcome"])
        self.assertIsNone(fail["clause"])
        fail = self.fails("unguarded_div")
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertIn("ArithmeticError", fail["outcome"])
        fail = self.fails("only_positive")
        self.assertLessEqual(fail["inputs"]["n"], 0)
        self.assertIn("FunctionClauseError", fail["outcome"])
        fail = self.fails("to_int")
        self.assertIn("ArgumentError", fail["outcome"])             # of the library, not of the function
        self.assertFalse(re.match(r"^[+-]?\d+$", fail["inputs"]["s"]))
        fail = self.fails("key")
        self.assertGreater(fail["inputs"]["n"], 3)
        self.assertIn("KeyError", fail["outcome"])
        fail = self.fails("fetch")
        self.assertNotEqual(fail["inputs"]["b"], 1)
        self.assertIn("KeyError", fail["outcome"])

    def test_raise_and_throw_are_declining(self):
        self.passes("declines")

    def test_the_declared_result_type(self):
        self.assertIn("not of the declared type integer()", self.fails("half")["outcome"])

    def test_nil_has_no_order(self):
        self.passes("found")

    def test_an_endless_loop_is_not_a_failure(self):
        self.refused("spin", "5 seconds")

    def test_two_arities_are_two_functions(self):
        self.passes("count/1")
        self.passes("count/2")

    def test_functions_that_cannot_be_called(self):
        self.refused("untyped", "no type specification")
        self.refused("defaults", "default argument")
        self.refused("tuples", "{integer(), integer()}")
        self.refused("hidden", "private")

    def test_several_modules(self):
        got = run_file(TWO)
        self.passes("A.f", got)
        self.passes("B.f", got)
        self.passes("B.g", got)                                     # an exception of its own

    def test_nothing_that_reaches_outside_is_run(self):
        for lines, form in ((IN_BODY, HEAD % ("", "%s")), (IN_MODULE, HEAD % ("%s", ":ok"))):
            for line, why in lines.items():
                f = run_file(form.replace("%s", line))["f"]
                self.assertEqual(f["status"], "unsupported", line)
                self.assertIn("not run on generated inputs", f["reason"], line)
                self.assertIn(why, f["reason"], line)
        f = run_file(FILE.split("  @doc")[0] + "\n  @spec f(integer()) :: integer()\n  def f(n), do: n\nend\nIO.puts(1)\n")["f"]
        self.assertIn("code outside a module", f["reason"])

    def test_what_is_not_in_the_file(self):
        f = run_file(HEAD % ("", "Other.g(n)"))["f"]
        self.assertIn("a module that is not in the file", f["reason"])
        f = run_file((HEAD % ("", ":ok")).replace("Outside", "Enum"))["f"]
        self.assertIn("library module", f["reason"])

class ElixirReader(unittest.TestCase):
    """The signature reader needs no Elixir."""

    def test_literals_hide_nothing_and_everything(self):
        from ap.engine import langtest
        text = '''defmodule R do
  @a ~s(def no(x), do: "x" #{Enum.map([1], fn x -> "}" end)})
  @b ~S"""
  def no(x) do
  """
  @c [?", ?\\s, ?#, "a": 'end']
  @spec yes?(%s) :: boolean()
  def yes?(x) when x != "end" do
    if(x == nil, do: false, else: case x do _ -> true end)
  end
  def last(<<a, b>>, {c, d} = p, [e: _]), do: {a, b, c, d, p}
end
'''
        lang = langtest.LANGUAGES["elixir"]
        for t, kind in (("String.t()", "str"), ("String.t", "str"), ("[0..9]", "list:int"), ("list(boolean)", "list:bool"),
                        ("charlist()", "str"), ("number", "float")):
            got = lang.functions(text % t)
            self.assertEqual([(f["name"], f["line"], len(f["params"])) for f in got], [("yes?", 8, 1), ("last", 11, 1)])
            self.assertEqual(got[0]["params"], [("x", t)])
            self.assertEqual(lang.kind(t), kind)
        for t in ("integer() | nil", "any()", "[a: integer()]", "%{}", "[integer()] | []", "atom"):
            self.assertIsNone(lang.kind(t), t)


if __name__ == "__main__":
    unittest.main()
