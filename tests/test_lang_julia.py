"""Julia is tested against its contracts, not proved. Each tested function is one `julia` process
(about 1.5 to 3 seconds: start, load, compile, run), so the main file below is checked once and its
results are shared by the tests."""
import unittest

from ap.engine import langtest
from ap.engine.backends import find_tool

JL_FILE = r'''# requires: lo <= hi
# ensures: result >= lo && result <= hi
# ensures: (x >= lo && x <= hi) ==> result == x
function clamp(x::Int, lo::Int, hi::Int)::Int
    return x < lo ? lo : (x > hi ? hi : x)
end

"""
    maxof(xs)

The largest element. A line of this text looks like code:
function fake(x::Int)
"""
# requires: len(xs) > 0
# ensures: forall(k, 0, len(xs), xs[k] <= result)
# ensures: exists(k, 0, len(xs), xs[k] == result)
function maxof(xs::Vector{Int})::Int
    best = xs[1]
    for v in xs
        best = max(best, v)
    end
    return best
end

# Wrong only when every element is negative.
# requires: len(xs) > 0
# ensures: forall(k, 0, len(xs), xs[k] <= result)
# ensures: exists(k, 0, len(xs), xs[k] == result)
function maxwrong(xs::Vector{Int})::Int
    m = 0
    for v in xs
        if v > m
            m = v
        end
    end
    return m
end

# The clause counts from 0, Julia from 1: `xs[i]` of the clause is `xs[i + 1]` here.
# requires: i >= 0 && i <= len(xs)
# ensures: result == xs[i]
pick(xs::Vector{Int}, i::Int)::Int = xs[i + 1]

# `Int32` arithmetic wraps silently; the clause is about integers.
# ensures: result == a + b
add(a::Int32, b::Int32)::Int32 = a + b

# `Int` is 64 bits: only an input near its limit makes it wrap.
# ensures: result == a + b
add64(a::Int, b::Int)::Int = a + b

# Changes its argument: the clause compares the vector afterwards with the vector at entry.
# requires: len(xs) > 0 && xs[0] < 1000
# ensures: len(xs) == len(old(xs))
# ensures: xs[0] == old(xs[0]) + 1
# ensures: result == old(xs[0])
function bump!(xs::Vector{Int})::Int
    was = xs[1]
    xs[1] = was + 1
    return was
end

# Declines negative numbers itself.
# ensures: result >= 0
# ensures: result * result <= x
function root(x::Int)::Int
    x < 0 && throw(ArgumentError("negative"))
    return isqrt(x)
end

# The library throws ArgumentError for an empty collection: that is a failure, not a decision.
# requires: len(xs) >= 0
# ensures: forall(k, 0, len(xs), xs[k] <= result)
biggest(xs::Vector{Int})::Int = maximum(xs)

# requires: a >= 0 && b >= 0
# ensures: result * b <= a
quotient(a::Int, b::Int)::Int = div(a, b)

# requires: n >= -3
# ensures: result == n
deep(n::Int)::Int = n == 0 ? 0 : 1 + deep(n - 1)

# The clause reads outside the vector on every input: it has no value, which is not "false".
# ensures: result == xs[len(xs)]
howmany(xs::Vector{String})::Int = length(xs)

# Exact for a float: halving loses nothing.
# ensures: result * 2 == x
half(x::Float64)::Float64 = x / 2

# Not exact: the clause is evaluated in exact arithmetic, so the rounding shows.
# ensures: result * 3 == x
third(x::Float64)::Float64 = x / 3

# ensures: len(result) == len(s)
# ensures: b ==> result == s
shout(s::String, b::Bool)::String = b ? s : uppercase(s)

# ensures: result >= 0
# ensures: len(xss) == 0 ==> result == 0
function total(xss::Vector{Vector{Int32}})::Int
    n = 0
    for xs in xss
        n += length(xs)
    end
    return n
end

module Geometry

const SIDES = 4

# requires: w >= 0 && h >= 0
# ensures: result == w * h
# ensures: result >= 0
area(w::Int, h::Int)::Int = w * h

end

# ensures: result > 0
untyped(x) = 1

# ensures: result > 0
generic(x::T) where {T} = 1

# ensures: result > 0
dflt(x::Int, y::Int = 3) = 1

# ensures: result > 0
function kw(x::Int; k::Int = 1)
    return 1
end

# ensures: result > 0
va(xs::Int...) = 1

# ensures: result > 0
twice(x::Int) = 2

# ensures: result > 0
twice(x::String) = 2
'''

JL_OUTSIDE = '''# ensures: result >= 0
function size_of(path::String)::Int
    return open(path) do io
        length(read(io, String))
    end
end
'''

JL_GLOBAL = '''counter = 0

# ensures: result > 0
function next(k::Int)::Int
    global counter += 1
    return counter
end
'''

JL_MEMO = '''const SEEN = Dict{Int, Int}()

# ensures: result >= 0
function visits(k::Int)::Int
    SEEN[k] = get(SEEN, k, 0) + 1
    return SEEN[k]
end
'''

JL_TABLE = '''const SQUARES = [0, 1, 4, 9, 16]

# requires: 0 <= k && k < 5
# ensures: result == k * k
square(k::Int)::Int = SQUARES[k + 1]
'''

JL_OTHER = {
    "a backtick command": "# ensures: result >= 0\nlisting(k::Int)::Int = length(`ls`.exec)\n",
    "LinearAlgebra": "using LinearAlgebra\n\n# ensures: result >= 0\nnrm(k::Int)::Int = k * k\n",
    "@generated": "# ensures: result >= 0\n@generated function g(k::Int)\n    return :(k * k)\nend\n",
    "the file uses macro": "macro twice(e)\n    return e\nend\n\n# ensures: result >= 0\nsq(k::Int)::Int = k * k\n",
    "methods could be added": "import Base: +\n\n# ensures: result >= 0\nsq(k::Int)::Int = k * k\n",
    "not a definition": "println(1)\n\n# ensures: result >= 0\nsq(k::Int)::Int = k * k\n",
    "the type of k is": "const Int = Int8\n\n# ensures: result >= 0\nsq(k::Int)::Int = k * k\n",
}


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "julia", project.source_specs(text, "julia"), 4000)
    return {f["name"]: f for f in report["functions"]}


def by_name(text):
    out = {}
    for f in langtest.LANGUAGES["julia"].functions(text):
        out.setdefault(f["name"], f)
    return out


class JuliaReader(unittest.TestCase):
    """The signature reader and the contract comments need no Julia."""

    def test_contract_comments_are_found_at_the_reported_lines(self):
        from ap.engine import project
        rows = JL_FILE.split("\n")
        read = by_name(JL_FILE)
        for name, f in read.items():
            self.assertRegex(rows[f["line"] - 1], r"^(function )?%s\(" % name.replace("!", "\\!"))
        self.assertNotIn("fake", read)                  # text inside a docstring is not a function
        specs = project.source_specs(JL_FILE, "julia")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(specs["maxof"]["requires"], ["len(xs) > 0"])
        self.assertEqual(len(specs["bump!"]["ensures"]), 3)
        self.assertEqual(specs["add"], {"ensures": ["result == a + b"]})
        self.assertEqual(specs["area"]["requires"], ["w >= 0 && h >= 0"])       # a function of a top-level module

    def test_kinds(self):
        L = langtest.LANGUAGES["julia"]
        self.assertEqual([L.kind(t) for t in ("Int", "Int64", "Int32", "Bool", "String", "Float64")],
                         ["int", "int", "int", "bool", "str", "float"])
        self.assertEqual([L.kind(t) for t in ("Vector{Int}", "Vector{String}", "Array{Float64, 1}", "Vector{Vector{Int32}}")],
                         ["list:int", "list:str", "list:float", "list:list:int"])
        self.assertEqual([L.kind(t) for t in ("T", "Integer", "Int8", "UInt", "Union{Int, Nothing}", "Dict{Int, Int}",
                                              "Matrix{Int}", "AbstractVector{Int}", "Char", "Any")], [None] * 10)

    def test_signatures(self):
        L = langtest.LANGUAGES["julia"]
        read = by_name(JL_FILE)
        kinds = lambda n: [L.kind(t) if t else None for _, t in read[n]["params"]]
        self.assertEqual(read["pick"]["params"], [("xs", "Vector{Int}"), ("i", "Int")])
        self.assertEqual(kinds("total"), ["list:list:int"])
        self.assertEqual(kinds("shout"), ["str", "bool"])
        self.assertEqual((read["area"]["path"], read["area"]["call"]), (["Geometry"], "Geometry.area"))
        self.assertEqual(read["clamp"]["path"], [])
        self.assertEqual(read["untyped"]["params"], [("x (no type annotation)", None)])
        self.assertIn("where", read["generic"]["params"][0][0])
        self.assertIsNone(read["generic"]["params"][0][1])
        self.assertEqual(read["dflt"]["params"], [("x", "Int"), ("y (a default value)", None)])
        self.assertEqual(read["kw"]["params"], [("x", "Int"), ("k (a keyword argument)", None)])
        self.assertEqual(read["va"]["params"], [("xs (a variable number of arguments)", None)])
        self.assertIn("several methods", read["twice"]["params"][0][0])

    def test_only_top_level_functions_are_listed(self):
        text = ('function outer(x::Int)::Int\n    inner(y::Int) = y + 1\n    function other(z::Int)\n        return z\n    end\n'
                '    v = [k for k in 1:x if k > 1]\n    return inner(x) + other(v[end])\nend\n\n'
                'struct P\n    x::Int\n    P(x::Int) = new(x)\nend\n\n'
                'Base.show(io::IO, p::P) = print(io, p.x)\n\n'
                's = "function instring(x::Int) end"\n#= function incomment(x::Int)\nend =#\n'
                'function last_one(c::Char, s::String)::Bool\n    return c == \'"\' || s == "a\\"b"\nend\n')
        read = {f["name"]: f for f in langtest.LANGUAGES["julia"].functions(text)}
        self.assertEqual(set(read), {"outer", "show", "last_one"})
        self.assertIn("another module", read["show"]["params"][0][0])
        self.assertEqual(read["last_one"]["params"], [("c", "Char"), ("s", "String")])
        self.assertEqual(read["last_one"]["line"], text.split("\n").index("function last_one(c::Char, s::String)::Bool") + 1)

    def test_clauses_are_printed_over_the_exact_view(self):
        L = langtest.LANGUAGES["julia"]
        show = lambda t: L.expr(langtest.clause_tree(t), ["a", "xs"])
        self.assertEqual(show("result == a + 1"), "(ap_eq(ap_res, ap_add(ap_v[1], big(1))))")
        self.assertEqual(show("xs[0] == old(xs[0])"), "(ap_eq(ap_idx(ap_v[2], big(0)), ap_idx(ap_o[2], big(0))))")
        self.assertIn("ap_range(big(0), ap_len(ap_v[2]), ap_q_k -> ap_b(", show("forall(k, 0, len(xs), xs[k] >= a)"))
        with self.assertRaises(langtest.Unreadable):
            show("unknown > 0")


@unittest.skipUnless(find_tool("julia"), "julia is not installed")
class Julia(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(JL_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxof": "tested_no_violation", "add64": "counterexample_confirmed",
            "bump!": "tested_no_violation", "root": "tested_no_violation", "half": "tested_no_violation",
            "shout": "tested_no_violation", "total": "tested_no_violation", "area": "counterexample_confirmed",
            "maxwrong": "counterexample_confirmed", "pick": "counterexample_confirmed", "add": "counterexample_confirmed",
            "biggest": "counterexample_confirmed", "quotient": "counterexample_confirmed", "deep": "counterexample_confirmed",
            "third": "counterexample_confirmed",
            "howmany": "unsupported", "untyped": "unsupported", "generic": "unsupported", "dflt": "unsupported",
            "kw": "unsupported", "va": "unsupported", "twice": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxof", "bump!", "root", "half", "shout", "total"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [], name)      # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.got["maxwrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative vector breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertTrue(fail["outcome"].startswith("returns 0 "))
        self.assertIn("xs[k+1]", fail["outcome"])           # the 0-based clause index is said to be Julia's k+1

    def test_index_out_of_range_is_a_failure(self):
        fail = self.got["pick"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))    # allowed by requires, outside the vector
        self.assertIsNone(fail["clause"])
        self.assertIn("BoundsError", fail["outcome"])
        self.assertIn("1-based", fail["outcome"])

    def test_wraparound_breaks_a_clause_about_integers(self):
        fail = self.got["add"]["universal"]["failures"][0]
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= a + b < 2 ** 31)       # the sum is not an Int32
        self.assertEqual(fail["clause"], "result == a + b")
        wrapped = (a + b + 2 ** 31) % 2 ** 32 - 2 ** 31
        self.assertEqual(fail["outcome"], "returns %d" % wrapped)

    def test_wraparound_at_64_bits_on_a_given_input(self):
        from ap.engine import project
        spec = project.source_specs(JL_FILE, "julia")["add64"]
        lang = langtest.LANGUAGES["julia"]
        got = langtest.test(lang, JL_FILE, "add64", spec, given=[[2 ** 63 - 1, 1]])
        self.assertEqual(got["failure"], {"inputs": {"a": 2 ** 63 - 1, "b": 1}, "outcome": "returns %d" % -2 ** 63,
                                          "clause": "result == a + b"})
        got = langtest.test(lang, JL_FILE, "add64", spec, given=[[2 ** 63 - 2, 1]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))
        got = langtest.test(lang, JL_FILE, "add64", spec, given=[[2 ** 63, 1]])        # not an Int: nothing is run
        self.assertIn("does not fit the parameter types", got["skipped"])

    def test_old_holds_the_entry_values_of_a_vector(self):
        # the function changes xs[1] in place: `xs[0] == old(xs[0]) + 1` holds only if old() is the entry value
        f = self.got["bump!"]
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_library_exception_fails_and_own_argument_error_declines(self):
        fail = self.got["biggest"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["xs"], [])          # allowed by requires; `maximum` of nothing throws
        self.assertIsNone(fail["clause"])
        self.assertIn("ArgumentError", fail["outcome"])
        self.assertIn("thrown by library code", fail["outcome"])
        self.assertGreater(self.got["root"]["universal"]["tested"]["ran"], 0)       # negative inputs were declined, not failed

    def test_division_by_zero_and_stack_overflow_are_failures(self):
        fail = self.got["quotient"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertIsNone(fail["clause"])
        self.assertIn("DivideError", fail["outcome"])
        fail = self.got["deep"]["universal"]["failures"][0]
        self.assertLess(fail["inputs"]["n"], 0)             # counts down from a negative number for ever
        self.assertIn("StackOverflowError", fail["outcome"])

    def test_float_clauses_are_exact(self):
        fail = self.got["third"]["universal"]["failures"][0]
        x = fail["inputs"]["x"]
        from fractions import Fraction
        self.assertNotEqual(Fraction(x / 3) * 3, Fraction(x))       # the rounded quotient times 3 is not x
        self.assertEqual(fail["clause"], "result * 3 == x")

    def test_clause_that_cannot_be_evaluated_is_not_false_and_not_held(self):
        f = self.got["howmany"]
        self.assertNotIn("failures", f["universal"])
        self.assertIn("could not be evaluated", f["reason"])
        self.assertIn("the contract was not tested", f["reason"])

    def test_what_cannot_be_called_soundly_is_not_run(self):
        for name, why in (("untyped", "no type annotation"), ("generic", "`where` clause"), ("dflt", "a default value"),
                          ("kw", "a keyword argument"), ("va", "a variable number of arguments"), ("twice", "several methods")):
            self.assertIn("Not tested either", self.got[name]["reason"])
            self.assertIn(why, self.got[name]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(JL_OUTSIDE)
        self.assertEqual(got["size_of"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["size_of"]["reason"])
        self.assertIn("open", got["size_of"]["reason"])

    def test_the_audit_of_the_syntax_tree_refuses_before_anything_runs(self):
        for why, text in JL_OTHER.items():
            got = list(functions(text).values())[0]
            self.assertEqual(got["status"], "unsupported", why)
            self.assertIn(why, got["reason"])
            if why != "the type of k is":
                self.assertIn("not run on generated inputs", got["reason"], why)

    def test_state_between_calls_is_not_run(self):
        got = functions(JL_GLOBAL)["next"]
        self.assertEqual(got["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["reason"])
        self.assertIn("state kept between calls", got["reason"])
        got = functions(JL_MEMO)["visits"]                  # a const container that the function changes
        self.assertEqual(got["status"], "unsupported")
        self.assertIn("keeps state between calls", got["reason"])
        got = functions(JL_TABLE)["square"]                 # a const table that is only read
        self.assertEqual(got["status"], "tested_no_violation")

    def test_a_listed_name_used_as_a_local_variable_is_not_a_use(self):
        text = ("# requires: time < 1000\n# ensures: result == time + 1\nfunction later(time::Int)::Int\n    rand = 1\n    return time + rand\nend\n")
        got = functions(text)["later"]
        self.assertEqual(got["status"], "tested_no_violation")


if __name__ == "__main__":
    unittest.main()
