from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import composition, contracts, examples, finite_certificate as checker
from ap.core import Project
from ap.frontends import adapters


class KeywordReplay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.base = self.root/"base.py"
        self.base.write_text("def scale(x: int, /, factor: int = 3, *, shift: int = -2):\n"
                             "    return x * factor + shift\n")
        contracts.refresh(self.db, self.base)
        contracts.specify(self.db, self.base, "scale", ensures=["scaled and shifted"])
        self.entry = self.root/"entry.py"

    def caller(self, expression, requires=(), claim="result == n * 3 - 2"):
        self.entry.write_text("from base import scale as apply\n"
                              "def convert(n: int): return " + expression + "\n")
        contracts.refresh(self.db, self.entry)
        contracts.specify(self.db, self.entry, "convert", requires=requires, ensures=[claim])
        return contracts.refresh(self.db, self.entry)[0]["units"]["convert"]

    def test_omitted_and_reordered(self):
        for expression in ["apply(n)", "apply(n, shift=-2)", "apply(n, shift=-2, factor=3)",
                           "apply(n, 3, shift=-2)"]:
            u = self.caller(expression)
            self.assertEqual(contracts.state(u), "checked")
            ev = u["clauses"][0]["evidence"]
            self.assertEqual(ev["certificate"]["coefficients"], [3, -2])
            checker.verify(self.root, "entry.py", "convert", [], "result == n * 3 - 2", ev["certificate"])

    def test_finite_helper_checks_default(self):
        contracts.specify(self.db, self.base, "scale", requires=["shift < 0", "0 <= x < 6"])
        u = self.caller("apply(n, factor=3)", ["0 <= n < 6"])
        ev = u["clauses"][-1]["evidence"]
        self.assertEqual(ev["certificate"]["calls"]["base.py:scale"]["count"], 6)
        failure = self.caller("apply(n, shift=1)", ["0 <= n < 6"])
        self.assertEqual(contracts.state(failure), "refuted")
        self.assertRegex(failure["boundaries"][0]["note"], r"calls scale\(\d+, factor=3, shift=1\)")

    def test_wrong_binding_cannot_prove(self):
        original = composition.bind_call
        def damaged(*args):
            values = original(*args)
            values["shift"] += 1
            return values
        with patch.object(composition, "bind_call", damaged):
            u = self.caller("apply(n)", claim="result == n * 3 - 1")
            self.assertEqual(contracts.state(u), "review")
            self.assertIn("Proof withheld", u["translation_issue"])

    def test_illegal_calls_cannot_replay(self):
        for expression in ["apply(x=n)", "apply(n, 3, -2)", "apply(n, 3, factor=3)",
                           "apply(n, **opts)", "apply(n, missing=1)", "apply()"]:
            u = self.caller(expression)
            self.assertNotEqual(contracts.state(u), "checked")
            sources = checker.read_sources(self.root, ["base.py", "entry.py"])
            with self.assertRaises(checker.Unsupported):
                checker.reconstruct(sources, "entry.py", "convert", (), "result == n * 3 - 2",
                                    checker.read_requirements(self.root, sources))

    def test_infer_named_and_default_examples(self):
        self.entry.write_text('''def adjust(value: int, /, *, delta: int = -2):
    """
    >>> adjust(0)
    -2
    >>> adjust(1)
    -1
    >>> adjust(2, delta=4)
    6
    >>> adjust(10, delta=-3)
    7
    """
    return value + delta
''')
        u = contracts.refresh(self.db, self.entry)[0]["units"]["adjust"]
        self.assertEqual(contracts.state(u), "checked")
        self.assertEqual(u["clauses"][0]["evidence"]["certificate"]["coefficients"], [1, 1, 0])

    def test_pytest_alias_and_invalid_examples(self):
        self.entry.write_text("def adjust(value: int, *, delta: int = -2): return value + delta\n")
        path = self.root/"test_entry.py"
        path.write_text("from entry import adjust as a\ndef test_values():\n"
                        "    assert a(value=0) == -2\n    assert a(1) == -1\n"
                        "    assert a(delta=4, value=2) == 6\n    assert a(10, delta=-3) == 7\n"
                        "    assert a(10, -3) == 99\n    assert a(1, value=1) == 99\n"
                        "    assert a(**options) == 99\n")
        self.assertEqual(len(examples.collect(self.db, "entry.py")["adjust"]), 4)
        u = contracts.refresh(self.db, self.entry)[0]["units"]["adjust"]
        self.assertEqual(contracts.state(u), "checked")
        path.write_text(path.read_text().replace("== 6", "== 8"))
        u = contracts.refresh(self.db, self.entry)[0]["units"]["adjust"]
        self.assertIn("test_entry.py:5", u["example_conflict"])
        self.assertIn("adjust(2, delta=4)", u["example_conflict"])

    def test_effect_lists_require_a_complete_match(self):
        self.entry.write_text("def adjust(value: int, *, delta: int = -2): return value + delta\n")
        contracts.refresh(self.db, self.entry)
        claim = "does not modify its arguments, perform I/O or change any state"
        bad = [claim + " except logging", "does not modify arguments, calls audit",
               "does not perform I/O or", "does not modify arguments or return a negative value"]
        result = contracts.specify(self.db, self.entry, "adjust", effects=[claim, *bad])
        clauses = result["contract"]["clauses"]
        self.assertEqual(clauses[0]["evidence"], "proved by integer-body")
        self.assertTrue(all(c["evidence"] == "unchecked" for c in clauses[1:]))
        from ap import planner
        self.assertEqual(planner.plan(self.db, "entry.py", "adjust", claim)["order"], ["integer-body"])
        self.entry.write_text("def adjust(value: int, *, delta: int = -2): return audit(value + delta)\n")
        self.assertIsNone(planner.inferred_plan(self.db, "entry.py", "adjust", claim))
