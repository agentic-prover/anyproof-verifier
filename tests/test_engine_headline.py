"""A proof that leaves termination open says so in its headline, not only in its reason."""
import unittest

from ap.engine import langtest, project, testing

OPEN = "for calls that return"
SOURCE = """# requires: n >= 0
# ensures: result == n
def count(n: int) -> int:
    i = 0
    # invariant: 0 <= i and i <= n
    while i < n:
        i = i + 1
    return i

# ensures: result >= 0
def plain(n: int) -> int:
    return n if n > 0 else 0
"""


class Headlines(unittest.TestCase):
    def test_a_tool_must_claim_termination(self):
        self.assertIn(OPEN, project.headline({"status": "tool_proved", "backend": {"tool": "x"}}))
        self.assertIn(OPEN, project.headline({"status": "tool_proved"}))
        self.assertNotIn(OPEN, project.headline({"status": "tool_proved", "backend": {"terminates": True}}))

    def test_traced_execution(self):
        report = project.traced_report(SOURCE, "python", project.source_specs(SOURCE, "python"), 4000)
        said = {f["name"]: (f["status"], OPEN in project.headline(f)) for f in report["functions"]}
        self.assertEqual(said, {"count": ("paths_proved", True), "plain": ("paths_proved", False)})

    def test_other_statuses_are_unchanged(self):
        self.assertEqual(project.headline({"status": "inconclusive"}), project.WORDS["inconclusive"])


class Clauses(unittest.TestCase):
    def test_a_clause_may_start_with_not(self):
        langtest.clause_tree("!(a > b) && result == 0")

    def test_the_reading_of_numbers_is_told(self):
        got = testing.add({"status": "unsupported", "reason": "r"}, "(module)", "wasm", "f", {"ensures": ["result == 0"]})
        if "wasm" in testing.RUNNERS:
            self.assertIn("read as a signed number", got["reason"])


if __name__ == "__main__":
    unittest.main()
