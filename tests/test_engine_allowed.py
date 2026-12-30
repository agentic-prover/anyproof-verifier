"""A failure needs an input that the contract allows (0.9.11 reported failures on inputs that an unread requires clause excludes), and an error
that the function raises on purpose is no failure, with or without a simple version in the contract."""
import os
import tempfile
import unittest

from ap.engine import project, testing


def check(text):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "a.py")
        with open(path, "w") as fh:
            fh.write(text)
        return {f["name"]: f for f in project.check_file(d, "a.py", fresh=True)["functions"]}


OK = "def ok(x: int) -> bool:\n    return x > 10\n\n\n"


class Allowed(unittest.TestCase):
    def test_a_clause_that_calls_a_function_of_the_file(self):
        got = check(OK + "# requires: ok(x)\n# ensures: result > 0\ndef f(x: int) -> int:\n    return x - 10\n\n\n"
                    "# requires: ok(x)\n# ensures: result > 1\ndef g(x: int) -> int:\n    return x - 10\n")
        self.assertNotIn("counterexample", got["f"]["status"], got["f"])
        self.assertEqual(got["g"]["status"], "counterexample_confirmed", got["g"])
        self.assertEqual(got["g"]["universal"]["failures"][0]["inputs"], {"x": 11})

    def test_a_clause_that_cannot_be_evaluated(self):
        for clause in ("mystery(x)", "x.__class__ is int and x > 10"):
            for body in ("return x - 10", "return 1 // 0 if x < 5 else 1"):
                got = check("# requires: %s\n# ensures: result > 0\ndef f(x: int) -> int:\n    %s\n" % (clause, body))["f"]
                self.assertNotIn("counterexample", got["status"], got)

    def test_a_clause_that_changes_its_argument(self):
        text = "def ok(xs: list[int]) -> bool:\n    xs.append(1)\n    return True\n\n\n# requires: ok(xs)\n# ensures: result == 0\ndef f(xs: list[int]) -> int:\n    return 0 if len(xs) < 1 else 0\n"
        self.assertNotIn("counterexample", check(text)["f"]["status"])
        got = testing.python("def ok(xs: list[int]) -> bool:\n    xs.append(1)\n    return True\n\n\ndef f(xs: list[int]) -> int:\n    return len(xs)\n", "f", {"requires": ["ok(xs)"], "ensures": ["result == len(xs)", "result == 0"]}, given=[[[]]])
        self.assertIsNone(got["failure"], got)

    def test_errors_on_purpose(self):
        two = "def twice(x: int) -> int:\n    return 2 * x\n\n\n"
        got = check(two + "# ensures: twice(result) == x or x % 2 == 1\ndef f(x: int) -> int:\n    if x < 0:\n        raise ValueError\n    return x // 2\n\n\n"
                    "# ensures: twice(result) == x or x % 2 == 1\ndef g(x: int) -> int:\n    if x < 0:\n        raise ValueError\n    return x // 3\n\n\n"
                    "# ensures: twice(result) == x or x % 2 == 1\n# raises KeyError: x == 5\ndef h(x: int) -> int:\n    if x < 0:\n        raise ValueError\n    return x // 2\n\n\n"
                    "# ensures: twice(result) == x or x % 2 == 1\ndef k(x: int) -> int:\n    if x < 0:\n        raise ZeroDivisionError\n    return x // 2 if x != 7 else x // 0\n")
        self.assertEqual(got["f"]["status"], "paths_proved", got["f"])
        self.assertIn("raises on purpose are its stated behaviour, not failures: ValueError", got["f"]["reason"])
        for name in ("g", "h", "k"):
            self.assertEqual(got[name]["status"], "counterexample_confirmed", got[name])


if __name__ == "__main__":
    unittest.main()
