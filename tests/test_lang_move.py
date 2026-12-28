"""Move functions are run in the Move VM on generated inputs; the proof is toolplugins/move_prover.py."""
import concurrent.futures
import unittest

MOVE = '''module shop::m {
    use std::vector;
    struct Counter has key { v: u64 }

    /// requires: a <= 1000 && b <= 1000
    /// ensures: result == a + b
    public fun add(a: u64, b: u64): u64 { a + b }

    // ensures: result == a + b
    #[view]
    public fun add_open(a: u64, b: u64): u64 { a + b }

    // ensures: result == a + b
    fun wrap(a: u8, b: u8): u8 { ((((a as u16) + (b as u16)) % 256) as u8) }

    // ensures: result > 3 && result <= 90
    fun picky(x: u64): u64 { assert!(x > 3, 7); if (x > 90) abort 3; x }

    // ensures: result == 0
    fun never(x: u64): u64 { abort x }

    // requires: len(xs) > 0
    // ensures: forall(k, 0, len(xs), xs[k] <= result)
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public fun biggest(xs: &vector<u64>): u64 {
        let m = 0; let i = 0;
        while (i < vector::length(xs)) { let x = *vector::borrow(xs, i); if (x > m) m = x; i = i + 1; };
        m
    }

    // ensures: result == xs[i]
    public fun item(xs: vector<i64>, i: u64): i64 { xs[i] }

    // ensures: len(v) == len(old(v)) + 1
    // ensures: v[len(v) - 1] == x
    // ensures: forall(k, 0, len(old(v)), old(v)[k] == v[k])
    public fun push(v: &mut vector<u8>, x: u8) { vector::push_back(v, x) }

    // requires: b != 0
    // ensures: result == a // b
    public fun divide(a: i32, b: i32): i32 { a / b }

    // ensures: result
    public fun third(v: vector<u64>): bool { vector::remove(&mut v, 2); true }

    // ensures: result == n
    fun deep(n: u64): u64 { 1 + deep(n) }

    // ensures: result // 0 == 1
    fun no_value(v: i256): i256 { v }

    // requires: a > 3 && a < 2
    // ensures: result == 0
    fun contradiction(a: u64): u64 { a }

    // ensures: result == 0
    public fun stored(): u64 { helper() }
    fun helper(): u64 acquires Counter { borrow_global<Counter>(@0x42).v }

    // ensures: result == y
    public fun generic<T: drop>(x: T, y: u64): u64 { y }
    // ensures: result == 1
    public fun who(s: &signer): u64 { 1 }

    // ensures: result == x
    fun guarded(x: u64): u64 { assert!(x > 3, 7); x }
    spec guarded { requires x > 3; }

    #[test] fun a_test() { }
    spec fun logical(x: u64): u64 { x }
}
'''

OUTSIDE = '''module 0x42::m {
    use aptos_framework::timestamp;
    // ensures: result >= x
    fun now(x: u64): u64 { timestamp::now_seconds() }
}
'''


def installed():
    from ap.engine.backends import find_tool
    from ap.engine.langplugins import move
    return bool(find_tool("aptos") and move.LANGUAGE.framework())


@unittest.skipUnless(installed(), "the aptos command line tool or the Move standard library is not installed")
class MoveTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        from ap.engine import project, testing
        from ap.engine.langtest import LANGUAGES
        cls.specs = project.source_specs(MOVE, "move")
        cls.found = LANGUAGES["move"].functions(MOVE)
        open_ = {"status": "unsupported", "reason": "there is no proof method for move in this version"}
        # what project.traced_report does for each function, four at a time
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            cls.got = dict(pool.map(lambda f: (f["name"], testing.add(dict(open_), MOVE, "move", f["name"],
                                                                      cls.specs.get(f["name"]))), cls.found))

    def passes(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["tested"]["unread"], [])
        return f["tested"]["ran"]

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["failures"][0]

    def refused(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])

    def test_reading(self):
        self.assertEqual(self.specs["add"], {"requires": ["a <= 1000 && b <= 1000"], "ensures": ["result == a + b"]})
        self.assertEqual(self.specs["add_open"], {"ensures": ["result == a + b"]})
        names = [f["name"] for f in self.found]
        self.assertNotIn("a_test", names)
        self.assertNotIn("logical", names)

    def test_through_the_project(self):
        from ap.engine import project
        text = "module 0x42::m {\n// ensures: result == x\nfun same(x: bool): bool { x }\n/* } */ }\n// the end"
        f = project.traced_report(text, "move", project.source_specs(text, "move"), 4000)["functions"][0]
        self.assertEqual((f["name"], f["line"], f["status"]), ("same", 3, "tested_no_violation"))
        self.assertIn("not a proof", f["reason"])
        f = project.traced_report(OUTSIDE, "move", project.source_specs(OUTSIDE, "move"), 4000)["functions"][0]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs", f["reason"])

    def test_correct_functions(self):
        self.assertEqual(self.passes("add"), 200)
        self.passes("biggest")
        self.passes("push")

    def test_overflow_is_a_failure(self):
        fail = self.fails("add_open")
        self.assertGreaterEqual(fail["inputs"]["a"] + fail["inputs"]["b"], 2 ** 64)
        self.assertIn("overflow", fail["outcome"])

    def test_wrong_results(self):
        fail = self.fails("wrap")
        self.assertGreater(fail["inputs"]["a"] + fail["inputs"]["b"], 255)
        fail = self.fails("divide")         # Move rounds toward zero, `//` is the floor
        self.assertNotEqual(fail["inputs"]["a"] % fail["inputs"]["b"], 0)
        self.assertLess(fail["inputs"]["a"] * fail["inputs"]["b"], 0)

    def test_an_index_out_of_range_is_a_failure(self):
        fail = self.fails("item")
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
        self.assertIsNone(fail["clause"])
        fail = self.fails("third")          # an abort code, but of the library
        self.assertLessEqual(len(fail["inputs"]["v"]), 2)
        self.assertIn("library module vector", fail["outcome"])

    def test_stack_overflow_is_a_failure(self):
        self.assertIn("STACK_OVERFLOW", self.fails("deep")["outcome"])

    def test_an_abort_of_the_author_declines(self):
        self.passes("picky")
        self.refused("never", "declined")

    def test_nothing_is_claimed_without_a_value_or_an_input(self):
        self.refused("no_value", "could not be evaluated on any input")
        self.refused("contradiction", "no input")

    def test_not_run(self):
        self.refused("stored", "not run on generated inputs: the function reaches global storage")
        self.refused("generic", "generic")
        self.refused("who", "s")
        self.refused("guarded", "own spec block")


if __name__ == "__main__":
    unittest.main()
