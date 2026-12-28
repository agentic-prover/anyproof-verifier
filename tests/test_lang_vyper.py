"""Vyper is tested against its contracts in an EVM (there is no proof method for it), and says so."""
import unittest

VYPER = '''# pragma version ^0.4.0
MOST: constant(uint256) = 8
total: uint256
FIXED: immutable(uint256)

@deploy
def __init__():
    FIXED = 3

# requires: a <= 1000000 && b <= 1000000
# ensures: result == a + b
@external
@pure
def add(a: uint256, b: uint256) -> uint256:
    return a + b

# ensures: result == a + b
@external
@pure
def add_open(a: uint256, b: uint256) -> uint256:
    return a + b

# ensures: result == a + b
@internal
@pure
def _wrap(a: uint8, b: uint8) -> uint8:
    return unsafe_add(a, b)

# requires: len(xs) > 0
# ensures: forall(k, 0, len(xs), xs[k] <= result)
# ensures: exists(k, 0, len(xs), xs[k] == result)
@external
@pure
def biggest(xs: DynArray[uint256, MOST]) -> uint256:
    m: uint256 = 0
    for x: uint256 in xs:
        if x > m:
            m = x
    return m

# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
@external
@pure
def biggest_wrong(xs: DynArray[int128, MOST]) -> int128:
    m: int128 = 0
    for x: int128 in xs:
        if x > m:
            m = x
    return m

# ensures: result == xs[i]
@external
@pure
def item(xs: DynArray[uint256, MOST], i: uint256) -> uint256:
    if i > 100:
        raise
    return xs[i]

# ensures: a > 3 ==> result == a // b
@external
@pure
def divide(a: uint256, b: uint256) -> uint256:
    assert a > 3, "small"
    return a // b

# requires: x < 5
# ensures: result == x && x != 4 && x != 3 && x != 2
@external
@pure
def picky(x: uint256) -> uint256:
    if x == 3:
        raise
    assert x != 4
    assert x != 2, "two"
    return self._same(x)

@internal
@pure
def _same(x: uint256) -> uint256:
    return x

# ensures: result >= 0
@external
@pure
def never(x: uint256) -> uint256:
    raise "no"

# ensures: result == a
@external
@pure
def mixed(a: uint256, b: uint256) -> uint256:
    assert (a if b > 5 else a + b) >= 0
    return a

# requires: a < 100
# ensures: result >= a
@external
@pure
def unreachable(a: uint256) -> uint256:
    if a == 77:
        raise UNREACHABLE
    return a * a

# ensures: result == 2 * x
@external
@pure
def double(x: decimal) -> decimal:
    return x * 2.0

# requires: len(s) <= 10
# ensures: result == len(s)
@external
@view
def size(s: String[20]) -> uint256:
    return len(s)

# ensures: result // 0 == 1
@external
@pure
def no_value(a: uint256) -> uint256:
    return a

# requires: a > 3 && a < 2
# ensures: result == 0
@external
@pure
def contradiction(a: uint256) -> uint256:
    return a

# ensures: result == i
@external
@view
def stored(i: uint256) -> uint256:
    return i + self.total

# ensures: result == i
@external
@view
def fixed(i: uint256) -> uint256:
    return i + FIXED

# ensures: result == i
@external
@view
def clock(i: uint256) -> uint256:
    return i * 0 + block.timestamp

# ensures: x == 1
@external
def writes(x: uint256):
    self.total = x

# ensures: result == x
@external
@pure
def usual(x: uint256 = 3) -> uint256:
    return x

# ensures: result == 1
@external
@pure
def account(who: address) -> uint256:
    return 1
'''

IMPORTS = '''import helper

# ensures: result == x
@external
@pure
def f(x: uint256) -> uint256:
    return x
'''


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("vyper"))


@unittest.skipUnless(installed(), "vyper is not installed")
class VyperTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.got = cls.run_file(VYPER)

    @staticmethod
    def run_file(text):
        from ap.engine import project
        report = project.traced_report(text, "vyper", project.source_specs(text, "vyper"), 4000)
        return {f["name"]: f for f in report["functions"]}

    def passes(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        return f

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def refused(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])

    def test_contracts_are_found_above_the_decorators(self):
        from ap.engine import project
        found = project.source_specs(VYPER, "vyper")
        self.assertEqual(found["add"], {"requires": ["a <= 1000000 && b <= 1000000"], "ensures": ["result == a + b"]})
        self.assertEqual(self.got["add"]["line"], 14)
        self.assertNotIn("__init__", self.got)

    def test_correct_functions(self):
        self.assertEqual(self.passes("add")["universal"]["tested"]["ran"], 200)
        self.passes("double")
        self.passes("size")

    def test_a_list_with_quantifiers(self):
        self.passes("biggest")

    def test_a_wrong_function_is_caught(self):
        xs = self.fails("biggest_wrong")["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)

    def test_checked_overflow_is_a_failure(self):
        fail = self.fails("add_open")
        self.assertGreaterEqual(fail["inputs"]["a"] + fail["inputs"]["b"], 2 ** 256)
        self.assertIn("safeadd", fail["outcome"])
        self.assertIsNone(fail["clause"])

    def test_silent_wraparound_in_an_internal_function(self):
        fail = self.fails("_wrap")
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertGreater(a + b, 255)
        self.assertEqual(fail["outcome"], "returns %d" % (a + b - 256))

    def test_index_and_division_are_failures_next_to_reverts_of_the_function(self):
        fail = self.fails("item")
        self.assertTrue(len(fail["inputs"]["xs"]) <= fail["inputs"]["i"] <= 100)
        self.assertIn("bounds check", fail["outcome"])
        fail = self.fails("divide")
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertGreater(fail["inputs"]["a"], 3)
        self.assertIn("division", fail["outcome"])

    def test_assert_and_raise_decline(self):
        self.passes("picky")            # its ensures clause is false exactly where it reverts
        self.refused("never", "declined")

    def test_an_overflow_inside_an_assert_is_not_the_assert(self):
        fail = self.fails("mixed")
        self.assertLessEqual(fail["inputs"]["b"], 5)
        self.assertGreaterEqual(fail["inputs"]["a"] + fail["inputs"]["b"], 2 ** 256)

    def test_unreachable_is_a_failure(self):
        fail = self.fails("unreachable")
        self.assertEqual(fail["inputs"]["a"], 77)
        self.assertIn("UNREACHABLE", fail["outcome"])

    def test_nothing_is_claimed_without_a_value_or_an_input(self):
        self.refused("no_value", "could not be evaluated on any input")
        self.refused("contradiction", "no input")

    def test_state_is_not_an_argument(self):
        self.refused("stored", "not run on generated inputs: the function uses contract storage")
        self.refused("fixed", "not run on generated inputs: the function uses an immutable")
        self.refused("clock", "not run on generated inputs: the function uses block.timestamp")

    def test_functions_that_cannot_be_called(self):
        self.refused("writes", "@pure or @view")
        self.refused("usual", "default value")
        self.refused("account", "who")
        f = self.run_file(IMPORTS)["f"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("imports another module", f["reason"])

    def test_given_inputs_are_not_changed(self):
        from ap.engine import langtest, project
        lang, spec = langtest.LANGUAGES["vyper"], project.source_specs(VYPER, "vyper")
        got = langtest.test(lang, VYPER, "add_open", spec["add_open"], given=[[2 ** 256 - 1, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": 2 ** 256 - 1, "b": 1})
        self.assertIsNone(langtest.test(lang, VYPER, "add_open", spec["add_open"], given=[[2 ** 256 - 2, 1]])["failure"])
        self.assertIn("skipped", langtest.test(lang, VYPER, "add_open", spec["add_open"], given=[[-1, 1]]))


if __name__ == "__main__":
    unittest.main()
