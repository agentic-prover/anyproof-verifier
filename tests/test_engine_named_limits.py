"""Bounded proofs of AnyProof's own method: only inside the named limits, and never for a false contract."""
import os
import unittest
from unittest import mock

from ap.engine import limits, project, universal


def run(text, name="f", sizes=(2, 3), **env):
    from ap.engine.project import source_specs
    spec = source_specs(text, "python", set()).get(name)
    res = {"function": name, "status": "bounded_no_violation", "reason": "more paths remain"}
    with mock.patch.dict(os.environ, env):
        return limits.bounded(res, text, "python", name, spec, sizes=sizes)


LOOP = """# ensures: result == len(xs)
def f(xs: list[int]) -> int:
    n = 0
    for x in xs:
        n += 1
    return n
"""


class Limits(unittest.TestCase):
    def test_a_loop_is_proved_up_to_a_named_length(self):
        got = run(LOOP)
        self.assertEqual(got["status"], "bounded_proof")
        self.assertEqual(got["within"], "xs with at most 3 elements or characters")
        self.assertIn("Nothing is claimed beyond them", got["reason"])
        self.assertNotIn("for every input", got["reason"])

    def test_a_contract_false_inside_the_limits_fails(self):
        got = run(LOOP.replace("result == len(xs)", "result != 3"))
        self.assertEqual(got["status"], "counterexample_confirmed")

    def test_a_contract_false_beyond_the_limits_names_them(self):
        got = run(LOOP.replace("result == len(xs)", "result < 4"))
        self.assertEqual((got["status"], got["within"]), ("bounded_proof", "xs with at most 3 elements or characters"))

    def test_none_is_inside_the_limits(self):
        text = LOOP.replace("list[int]", "list[int] | None").replace("    n = 0\n", "    if xs is None:\n        return -1\n    n = 0\n")
        self.assertNotIn(run(text.replace("result == len(xs)", "result >= 0"))["status"], ("bounded_proof", "paths_proved"))

    def test_whole_numbers_are_limited_only_when_needed(self):
        text = "# ensures: result >= 0\ndef f(n: int) -> int:\n    t = 0\n    for i in range(n):\n        t += i\n    return t\n"
        got = run(text)
        self.assertEqual((got["status"], got["within"]), ("bounded_proof", "n from -9 to 9"))

    def test_an_unmet_contract_is_no_proof(self):
        text = LOOP.replace("# ensures", "# requires: len(xs) >= 50\n# ensures")
        self.assertEqual(run(text)["status"], "bounded_no_violation")

    def test_not_attempted(self):
        for change in ({"unchecked_clauses": ["ensures: x"]}, {"loops_with_invariants": [3]}, {"feedback": [1]}, {"status": "unsupported"}):
            res = dict({"function": "f", "status": "bounded_no_violation", "reason": ""}, **change)
            self.assertIs(limits.bounded(res, LOOP, "python", "f", None), res)
        self.assertEqual(run(LOOP, ANYPROOF_QUICK="1")["status"], "bounded_no_violation")
        self.assertEqual(run(LOOP, ANYPROOF_BOUNDED_SECONDS="0")["status"], "bounded_no_violation")
        nested = LOOP.replace("list[int]", "list[list[int]]")
        self.assertEqual(run(nested)["status"], "bounded_no_violation")

    def test_the_answer_shows_whose_limits_they_are(self):
        own = {"status": "bounded_proof", "universal": {"status": "bounded_proof", "within": "A"}, "backend": {"within": "B"}}
        self.assertIn("only for: A", project.headline(own))
        self.assertIn("only for: B", project.headline(dict(own, engine_status="bounded_proof")))


class Contracts(unittest.TestCase):
    def test_inputs_use_the_characters_and_lengths_of_the_contract(self):
        """Found on camel-ai/camel: an ID may hold '_', the pattern left it out, and no generated input had one."""
        from ap.engine import testing
        text = """import re
def f(user: str) -> str:
    m = re.search(r'user=([A-Za-z0-9-]+)', 'https://example.org/?user=' + user + '&hl=en')
    return m.group(1) if m else ''
"""
        letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-"
        spec = {"requires": ["len(user) == 12", 'all(c in "%s" for c in user)' % letters], "ensures": ["result == user"]}
        got = testing.python(text, "f", spec)
        self.assertIn("_", got["failure"]["inputs"]["user"])
        self.assertEqual(len(got["failure"]["inputs"]["user"]), 12)
        fixed = testing.python(text.replace("0-9-]", "0-9_-]"), "f", spec)
        self.assertEqual((fixed["failure"], fixed["ran"] >= 200), (None, True))


if __name__ == "__main__":
    unittest.main()
