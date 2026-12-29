"""A loop head is not the same state each time: false proofs of 0.9.2, found 29 December 2026.

What was impossible after one start of the loop body was taken as impossible after every start, though a parameter was still
the argument on the first visit and any value later, or a local was a number in one run and a text in another."""
import unittest

from ap.engine import project, universal

CHANGED = '''
# requires: x >= 0
# ensures: result >= 0
def behind_a_branch(n: int, x: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        if x >= 0:
            x -= 1
        else:
            return -1
        i += 1
    return i
# requires: x >= 0
# ensures: result >= 0
def nested(n: int, x: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i += 1
        j = 0
        # invariant: j >= 0 and i >= 0
        while j < 2:
            j += 1
            if x < 0:
                return -1
        x -= 1
    return i
# requires: x >= 0
# ensures: result >= 0
def counted(n: int, x: int) -> int:
    # invariant: n == n
    for i in range(n):
        if x < 0:
            return -1
        x = x - 1
    return 0
# requires: n < 4 and x < 5
# ensures: result < 100
def found_at_random(n: int, x: int) -> int:
    t = 0
    i = 0
    # invariant: i >= 0
    while i < 3:
        i += 1
        if 2 < ((i - t) + (n + x)):
            if n > t:
                x = (x * x)
    return x
'''
KINDS = '''
# ensures: result >= 0
def two_kinds(flag: bool, n: int, s: str, t: str) -> int:
    if %sflag:
        x, y = 1, 2
    else:
        x, y = s, t
    i = 0
    # invariant: i >= 0
    while i < n:
        if x + y == y + x:
            i += 1
        else:
            return -1
    return i
'''
STILL = '''
# requires: n >= 0
# ensures: result == 0
def countdown(n: int) -> int:
    # invariant: n >= 0
    while n > 0:
        n -= 1
    return n
# requires: n >= 0 and x >= 0
# ensures: result >= 0
def kept(n: int, x: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        if x < 0:
            return -1
        i += 1
    return i
'''

FOR_ONLY = '''
# ensures: result >= 0
def count(xs: list[int]) -> int:
    c = 0
    # invariant: c >= 0
    for v in xs:
        if v > 0:
            c += 1
    return c
# ensures: result >= 0
def last(xs: list[int], v: int) -> int:
    c = 0
    # invariant: c >= 0
    for w in xs:
        if v < 0 or c < 0:
            return -1
        v = w
        c += 1
    return c
# requires: len(xs) > 0
# ensures: result >= 0
def after(xs: list[int]) -> int:
    c = 0
    # invariant: c >= 0
    for v in xs:
        c += 1
    return v
# ensures: result >= 0
def twice(xs: list[int], n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i += 1
        if i == 3 and len(xs) > 0 and v < 0:
            return -1
        # invariant: i >= 0
        for v in xs:
            pass
    return i
# ensures: result >= 0
def inner(xs: list[int], n: int) -> int:
    c = 0
    # invariant: c >= 0
    for v in xs:
        j = 0
        # invariant: c >= 0 and j >= 0
        while j < 2:
            j += 1
            if v == 77:
                return -1
    return c
'''


class LoopHeads(unittest.TestCase):
    def test_a_parameter_that_the_loop_changes(self):
        for name, spec in project.source_specs(CHANGED, "python").items():
            got = universal.check(CHANGED, "python", name, spec)
            if name == "found_at_random":       # the written invariant is too weak: no answer, and above all no proof
                self.assertIn(got["status"], ("inconclusive", "counterexample_confirmed"), got)
                continue
            self.assertEqual(got["status"], "counterexample_confirmed", (name, got.get("reason")))

    def test_a_local_that_is_a_number_or_a_text(self):
        for text in (KINDS % "", KINDS % "not "):       # whichever of the two is met first
            got = universal.check(text, "python", "two_kinds", project.source_specs(text, "python")["two_kinds"])
            self.assertEqual(got["status"], "counterexample_confirmed", got.get("reason"))

    def test_true_contracts_are_still_proved(self):
        for name, spec in project.source_specs(STILL, "python").items():
            got = universal.check(STILL, "python", name, spec)
            self.assertEqual(got["status"], "paths_proved", (name, got.get("reason")))

    def test_the_variable_of_a_for_loop(self):
        """It is left out of the comparison of loop heads only where nothing can read it."""
        for name, spec in project.source_specs(FOR_ONLY, "python").items():
            got = universal.check(FOR_ONLY, "python", name, spec)
            self.assertEqual(got["status"], "paths_proved" if name == "count" else "counterexample_confirmed", (name, got.get("reason")))


if __name__ == "__main__":
    unittest.main()
