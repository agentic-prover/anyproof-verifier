"""Supposition.jl as a chosen method for Julia: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import supposition as tool

SOURCE = '''# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
# ensures: forall(k, 0, len(xs), xs[k] <= result)
biggest(xs::Vector{Int}) = maximum(xs)

# ensures: result >= 0
size32(n::Int32) = abs(n)

# ensures: len(result) == len(xs)
cap(xs::Vector{Int}) = xs[1:min(end, 7)]

# ensures: result == a + b
add(a::Int, b::Int) = a + b

# ensures: forall(k, 0, len(xs), xs[k] == 0)
# ensures: len(xs) == len(old(xs))
clear!(xs::Vector{Int}) = (fill!(xs, 0); nothing)

# ensures: result == 0
function spoil!(rows::Vector{Vector{Int}})
    foreach(r -> fill!(r, 0), rows)
    return length(rows) > 1 ? 1 : 0
end

# ensures: result >= 0
root(n::Int) = n < 0 ? throw(ArgumentError("negative")) : n

# ensures: result == n
same(n::Int) = n

# ensures: result == n
noisy(n::Int) = (println("{\\"tried\\": 1}"); n)

# ensures: result
mixed(s::String, b::Bool, x::Float64, ys::Vector{String}) = s == "" || b || x == x || isempty(ys)
'''


def ask(name, requires=(), ensures=(), source=SOURCE, **options):
    return tool.BACKEND.check(source, "julia", name, {"requires": list(requires), "ensures": list(ensures)}, options)


@unittest.skipUnless(tool.BACKEND.detect(), "Supposition.jl is not installed")
class TestSupposition(unittest.TestCase):
    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]["inputs"]

    def through_the_project(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\n%s(" % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "unit.jl").write_text(part + "\n", encoding="utf-8")
            return project.check_file(d, "unit.jl", fresh=True, backend="supposition")["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "supposition"), f)
        self.assertEqual(f["backend"]["examples"], 1000)
        self.assertIn("1000 distinct generated inputs", f["reason"])
        self.assertIn("not a proof", f["reason"].lower())

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("size32")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"n": -2 ** 31})

    def test_failures_are_shrunk(self):
        self.assertEqual(len(self.failure("cap", [], ["len(result) == len(xs)"])["xs"]), 8)

    def test_a_wraparound_is_found(self):
        i = self.failure("add", [], ["result == a + b"])
        self.assertFalse(-2 ** 63 <= i["a"] + i["b"] < 2 ** 63)

    def test_a_changed_argument(self):
        got = ask("clear!", [], ["forall(k, 0, len(xs), xs[k] == 0)", "len(xs) == len(old(xs))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertEqual(len(self.failure("spoil!", [], ["result == 0"])["rows"]), 2)

    def test_declined_inputs_are_not_counted(self):
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("same", ["n > 5 && n < 3"], ["result == 12345"]), "none was both accepted"),
                            (("same", [], ["result == n // 0"]), "had no value")):
            got = ask(*args)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(words, got["reason"])

    def test_every_type_and_what_is_printed(self):
        for name, ensures in (("mixed", "result"), ("noisy", "result == n")):
            got = ask(name, [], [ensures])
            self.assertEqual((got["status"], got.get("examples", 0) > 900), ("tested_no_violation", True), got["reason"])

    def test_names_with_another_meaning(self):
        got = ask("f", [], ["result == a"], source="const Int = String\nf(a::Int) = a\n")
        self.assertIn(got and got["status"], (None, "inconclusive"))
        # the real function uses the file's own `length`; the clause means what it always means
        self.assertTrue(self.failure("f", [], ["result == len(xs)"], source="length(x) = 0\nf(xs::Vector{Int}) = length(xs)\n")["xs"])

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(ask("same", [], ["result == zz"]))
        self.assertIsNone(ask("same"))
        self.assertIsNone(ask("f", [], ["result >= 0"], source="using Supposition\nf(n::Int) = n\n"))
        got = ask("f", [], ["result >= 0"], source="const K = Int[]\nf(n::Int) = (push!(K, n); length(K))\n")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("state", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = tool.DRIVE
        try:
            for change in (("ap_suppose(AP_FN,", "exit(0)\nap_suppose(AP_FN,"), ("        return true\n    end\n    st.held", "        return false\n    end\n    st.held"),
                           ("    st.tried += 1\n", "    st.tried += 1\n    error(\"broken\")\n")):
                tool.DRIVE = old.replace(*change)
                self.assertNotEqual(old, tool.DRIVE)
                self.assertEqual(ask("size32", [], ["result >= 0"])["status"], "inconclusive", change)
        finally:
            tool.DRIVE = old


if __name__ == "__main__":
    unittest.main()
