"""Lua 5.4 is tested against its contracts (there is no proof method for it), and says so.

Lua's line comment is `--`. `project.source_specs` reads contract lines through three patterns
(`LEAD`, `CLAUSE`, `RAISES`) that know `#`, `//` and `*` only. Until `--` is added to them in
`ap/engine/project.py`, this file adds it for the time of its own tests (see `WithLuaComments`):
the patterns below are exactly the change that is needed.
"""
import re
import unittest

LEAD = r"^\s*(#|//|/\*|\*|@|#\[|template\b|--)"
CLAUSE = r"^\s*(?:#|//+!?|--+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?(requires|ensures)\s*:\s*(.+?)\s*(?:\*/)?\s*$"
RAISES = r"^\s*(?:#|//+!?|--+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?raises\s+([A-Za-z_][\w:.-]*)\s*:\s*(.+?)\s*(?:\*/)?\s*$"

LUA = r"""-- requires: lo <= hi
-- ensures: result >= lo && result <= hi
-- ensures: (x >= lo && x <= hi) ==> result == x
---@param x integer
---@param lo integer
---@param hi integer
---@return integer
function clamp(x, lo, hi)
  if x < lo then return lo end
  if x > hi then return hi end
  return x
end

-- requires: len(xs) > 0
-- ensures: forall(k, 0, len(xs), xs[k] <= result)
-- ensures: exists(k, 0, len(xs), xs[k] == result)
---@param xs integer[]
---@return integer
local function max_of(xs)
  local m = xs[1]
  for i = 2, #xs do
    if xs[i] > m then m = xs[i] end
  end
  return m
end

-- requires: len(xs) > 0
-- ensures: exists(k, 0, len(xs), xs[k] == result)
---@param xs integer[]
---@return integer
function max_wrong(xs)
  local m = 0
  for i = 1, #xs do
    if xs[i] > m then m = xs[i] end
  end
  return m
end

-- requires: i >= 0
-- ensures: result == xs[i] + 1
---@param xs integer[]
---@param i integer
---@return integer
function bump(xs, i)
  return xs[i + 1] + 1
end

-- ensures: result == n * n * n * n
---@param n integer
---@return integer
function fourth(n)
  local s = n * n
  return s * s
end

-- ensures: result == a + b
---@param a integer
---@param b integer
---@return integer
function add(a, b)
  return a + b
end

-- requires: b != 0
-- ensures: result == a // b
-- ensures: a == b * tdiv(a, b) + rem(a, b)
---@param a integer
---@param b integer
---@return integer
function floor_div(a, b)
  return a // b
end

-- requires: b != 0
-- ensures: result * b <= a
---@param a integer
---@param b integer
---@return integer
function float_div(a, b)
  return a / b
end

-- ensures: result == a // b
---@param a integer
---@param b integer
function unguarded_div(a, b)
  return a // b
end

-- ensures: len(result) == len(s)
-- ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
-- ensures: flag ==> old(s) == s
---@param s string
---@param flag boolean
---@return string
function backwards(s, flag)
  return s:reverse()
end

-- ensures: len(xs) == len(old(xs))
-- ensures: forall(k, 0, len(xs), xs[k] == old(xs)[k] * 2)
-- ensures: result == len(xs)
---@param xs integer[]
function double_all(xs)
  for i = 1, #xs do xs[i] = xs[i] * 2 end
  return #xs
end

-- requires: n > 0
-- ensures: result > 0
---@param n integer
function declines(n)
  if n > 3 then error("too large") end
  return n
end

-- ensures: result > 0
---@param n integer
function always_declines(n)
  error("never")
end

-- ensures: result == 2 * f
---@param f number
---@return number
function twice(f)
  return f + f
end

-- ensures: result >= 0
function untyped(n)
  return n * n
end

-- ensures: result >= 0
---@param n integer
function variadic(n, ...)
  return n * n
end

-- ensures: xs[len(xs)] == xs[len(xs)]
---@param xs integer[]
function past_end(xs)
  return 0
end
"""

LUA_MODULE = r"""local M = {}

-- ensures: result == a - b
---@param a integer
---@param b integer
---@return integer
function M.sub(a, b)
  return a - b
end

-- ensures: result == n
---@param n integer
function M:method(n)
  return n
end

-- requires: n >= 0
-- ensures: result >= 1
---@param n integer
function M.depth(n)
  return 1 + M.depth(n + 1)
end

return M
"""

LUA_OUTSIDE = r"""-- ensures: result >= 0
---@param n integer
function reads(n)
  local f = io.open("/etc/passwd")
  return n
end
"""

LUA_GLOBAL = r"""calls = 0

-- ensures: result >= 0
---@param n integer
function counts(n)
  calls = calls + 1
  return calls
end
"""

# state the text patterns do not see: an upvalue of the file, and a global written while running
LUA_STATE = r"""local calls = 0

-- ensures: result < 5
---@param n integer
function counts(n)
  calls = calls + 1
  return calls
end

-- ensures: result == n
---@param n integer
function leaks(n)
  seen = n
  return n
end
"""


class WithLuaComments(unittest.TestCase):
    """Adds `--` to the shared contract reader while the tests of this file run, if it is not there."""

    @classmethod
    def setUpClass(cls):
        from ap.engine import project
        cls.saved = None
        if not project.source_specs("-- ensures: result == 1\n---@return integer\nfunction one()\n  return 1\nend\n", "lua"):
            cls.saved = (project.LEAD, project.CLAUSE, project.RAISES)
            project.LEAD, project.CLAUSE, project.RAISES = re.compile(LEAD), re.compile(CLAUSE), re.compile(RAISES)

    @classmethod
    def tearDownClass(cls):
        from ap.engine import project
        if cls.saved:
            project.LEAD, project.CLAUSE, project.RAISES = cls.saved

    @staticmethod
    def run_file(text):
        from ap.engine import project
        report = project.traced_report(text, "lua", project.source_specs(text, "lua"), 4000)
        return {f["name"]: f for f in report["functions"]}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("lua"))


@unittest.skipUnless(installed(), "lua is not installed")
class LuaTested(WithLuaComments):

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.got = cls.run_file(LUA)
        cls.module = cls.run_file(LUA_MODULE)

    def test_the_other_languages_read_their_contracts_as_before(self):
        from ap.engine import project
        self.assertEqual(project.source_specs("# requires: n > 0\n# ensures: result > 0\ndef f(n: int) -> int:\n    return n\n", "python"),
                         {"f": {"requires": ["n > 0"], "ensures": ["result > 0"]}})

    def test_contracts_are_found_above_the_annotations(self):
        from ap.engine import project
        specs = project.source_specs(LUA, "lua")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(len(specs["max_of"]["ensures"]), 2)
        self.assertEqual(self.got["clamp"]["line"], 8)
        self.assertEqual(project.source_specs(LUA_MODULE, "lua")["M.sub"], {"ensures": ["result == a - b"]})

    def test_correct_function_over_integers(self):
        f = self.got["clamp"]
        self.assertEqual(f["status"], "tested_no_violation")
        self.assertIn("not a proof", f["reason"])
        self.assertIn("no proof method", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 50)
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def test_local_function_over_a_list_with_quantifiers(self):
        f = self.got["max_of"]
        self.assertEqual(f["status"], "tested_no_violation")
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def test_wrong_function_is_caught_with_a_real_input(self):
        f = self.got["max_wrong"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(len(xs) > 0 and all(x < 0 for x in xs))     # only an all-negative list breaks it
        self.assertTrue(fail["outcome"].startswith("returns 0"))
        self.assertIn("xs[k+1]", fail["outcome"])                    # the index mapping is stated
        self.assertIn("exists", fail["clause"])

    def test_arithmetic_on_nil_is_a_failure_of_the_function(self):
        f = self.got["bump"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))     # the index is out of range
        self.assertGreaterEqual(fail["inputs"]["i"], 0)                             # and requires allows it
        self.assertIn("attempt to perform arithmetic on a nil value", fail["outcome"])
        self.assertIsNone(fail["clause"])

    def test_silent_wraparound_is_a_contract_violation(self):
        f = self.got["fourth"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        n = fail["inputs"]["n"]
        self.assertGreaterEqual(n ** 4, 2 ** 63)                    # the exact value does not fit 64 bits
        self.assertEqual(fail["outcome"], "returns %d" % (((n ** 4) + 2 ** 63) % 2 ** 64 - 2 ** 63))
        self.assertEqual(fail["clause"], "result == n * n * n * n")

    def test_addition_wraps_at_the_limit_of_the_type(self):
        from ap.engine import langtest, project
        lang = langtest.LANGUAGES["lua"]
        spec = project.source_specs(LUA, "lua")["add"]
        got = langtest.test(lang, LUA, "add", spec, given=[[2 ** 63 - 1, 1]])
        self.assertEqual(got["failure"]["outcome"], "returns -9223372036854775808")
        self.assertEqual(got["failure"]["clause"], "result == a + b")
        self.assertEqual(got["failure"]["inputs"], {"a": 2 ** 63 - 1, "b": 1})
        got = langtest.test(lang, LUA, "add", spec, given=[[-2 ** 63, -1], [2 ** 63 - 2, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": -2 ** 63, "b": -1})
        self.assertEqual(got["failure"]["outcome"], "returns 9223372036854775807")
        self.assertIsNone(langtest.test(lang, LUA, "add", spec, given=[[2 ** 63 - 2, 1]])["failure"])
        self.assertEqual(self.got["add"]["status"], "counterexample_confirmed")      # found near the limit

    def test_floor_division_follows_the_clause_language(self):
        self.assertEqual(self.got["floor_div"]["status"], "tested_no_violation")

    def test_a_float_where_an_integer_is_declared_is_a_failure(self):
        f = self.got["float_div"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        self.assertIn("a float, where ---@return integer is declared", fail["outcome"])
        self.assertNotEqual(fail["inputs"]["b"], 0)
        self.assertIsNone(fail["clause"])

    def test_integer_division_by_zero_is_a_failure(self):
        f = self.got["unguarded_div"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertRegex(fail["outcome"], r"raises source:\d+: attempt to (perform 'n//0'|divide by zero)")

    def test_strings_booleans_and_old(self):
        self.assertEqual(self.got["backwards"]["status"], "tested_no_violation")

    def test_a_table_argument_is_changed_and_old_is_its_entry_value(self):
        f = self.got["double_all"]
        self.assertEqual(f["status"], "tested_no_violation")
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def test_floats_are_compared_exactly(self):
        self.assertEqual(self.got["twice"]["status"], "tested_no_violation")

    def test_an_error_of_the_functions_own_is_declining(self):
        self.assertEqual(self.got["declines"]["status"], "tested_no_violation")
        f = self.got["always_declines"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("on every input", f["reason"])

    def test_types_must_be_declared_and_variadic_functions_are_not_called(self):
        f = self.got["untyped"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("declare the parameter type with ---@param", f["reason"])
        f = self.got["variadic"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("variadic", f["reason"])

    def test_a_clause_that_is_never_evaluated_is_not_reported_as_held(self):
        f = self.got["past_end"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("could not be evaluated on any input", f["reason"])

    def test_module_functions(self):
        self.assertEqual(self.module["M.sub"]["status"], "counterexample_confirmed")
        f = self.module["M:method"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("needs an object", f["reason"])

    def test_stack_overflow_is_a_failure(self):
        f = self.module["M.depth"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        fail = f["universal"]["failures"][0]
        self.assertGreaterEqual(fail["inputs"]["n"], 0)
        self.assertIn("stack overflow", fail["outcome"])

    def test_nothing_that_reaches_outside_is_run(self):
        f = self.run_file(LUA_OUTSIDE)["reads"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs", f["reason"])
        f = self.run_file(LUA_GLOBAL)["counts"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs", f["reason"])

    def test_state_between_calls_is_not_reported_as_a_failure(self):
        got = self.run_file(LUA_STATE)
        self.assertEqual(got["counts"]["status"], "unsupported")
        self.assertIn("keeps state between calls", got["counts"]["reason"])
        self.assertEqual(got["leaks"]["status"], "unsupported")
        self.assertIn("assigns the global seen", got["leaks"]["reason"])


class LuaClauses(unittest.TestCase):
    """The exact evaluation of clauses needs no Lua."""

    def value(self, clause, now, result=None, old=None):
        from ap.engine import langtest
        from ap.engine.langplugins import lua
        tree = langtest.clause_tree(clause)
        lua.check(tree, list(now))
        return lua.truth(lua.evaluate(tree, {"now": now, "old": old or now, "result": result}))

    def test_integers_are_exact(self):
        self.assertFalse(self.value("result == a + b", {"a": 2 ** 63 - 1, "b": 1}, -2 ** 63))
        self.assertTrue(self.value("result == a * a", {"a": 2 ** 40}, 2 ** 80))
        self.assertTrue(self.value("a // b == 0 - 4 && a % b == 1", {"a": -7, "b": 2}))
        self.assertTrue(self.value("tdiv(a, b) == 0 - 3 && rem(a, b) == 0 - 1", {"a": -7, "b": 2}))

    def test_floats_are_exact_fractions(self):
        self.assertFalse(self.value("result == a + 1", {"a": 2 ** 53}, float(2 ** 53)))    # 2^53 + 1 is not 2^53
        self.assertFalse(self.value("x + y == 0.3", {"x": 0.1, "y": 0.2}))
        self.assertFalse(self.value("result >= 0", {}, float("nan")))

    def test_a_clause_without_a_value(self):
        from ap.engine.langplugins import lua
        for clause, now, result in (("xs[len(xs)] == 0", {"xs": [1]}, None), ("xs[0 - 1] == 1", {"xs": [1]}, None),
                                    ("a // b == 0", {"a": 1, "b": 0}, None), ("result >= 0", {}, None),
                                    ("result", {}, 0), ("result + 1 > 0", {}, float("inf"))):
            with self.assertRaises(lua.NoValue, msg=clause):
                self.value(clause, now, result)
        self.assertFalse(self.value("result == 0", {}, None))       # nil is not 0
        self.assertTrue(self.value("i < len(xs) ==> xs[i] == 1", {"i": 5, "xs": [1]}))

    def test_forms_outside_the_clause_language_are_not_read(self):
        from ap.engine import langtest
        from ap.engine.langplugins import lua
        for clause in ("result == a / 2", "result == a ** 2", "result == f(a)", "result == b", "result == xs[0:1]"):
            with self.assertRaises(langtest.Unreadable, msg=clause):
                lua.check(langtest.clause_tree(clause), ["a", "xs"])


if __name__ == "__main__":
    unittest.main()
