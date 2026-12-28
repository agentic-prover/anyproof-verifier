import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, daily, ranges, planner
from ap.core import Project
from ap.frontends import adapters

PYTHON = """def clamp(value, lower, upper):
    if lower > upper:
        raise ValueError("range")
    return min(max(value, lower), upper)
"""
TS = """export function parseActionLimit(input: unknown, fallback: number): number {
  if (typeof input !== "number" || !Number.isFinite(input)) {
    return fallback;
  }
  return Math.max(1, Math.floor(input));
}
"""


class RangeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())

    def inspect(self, text):
        (self.root / "clip.py").write_text(text)
        return daily.inspect_units(self.db, "clip.py", {})[0]

    def test_range(self):
        for expr in ["min(max(value, lower), upper)", "max(min(value, upper), lower)"]:
            row = self.inspect(PYTHON.replace("min(max(value, lower), upper)", expr))
            self.assertEqual(row["state"], "inferred")
            self.assertEqual(row["clauses"][0]["evidence"], "proved by z3-range")
        for bad in [PYTHON.replace(">", ">="), PYTHON.replace("value, lower)", "value, upper)")]:
            row = self.inspect(bad)
            self.assertEqual(row["state"], "refuted")
            self.assertIn("expected", row["clauses"][0]["note"])

    def test_unsupported(self):
        for bad in ["@deco\n" + PYTHON, PYTHON.replace("min(", "custom("),
                    PYTHON.replace("return min", "yield min"),
                    PYTHON.replace("lower >", "lower + 1 >"), PYTHON + PYTHON]:
            self.assertNotIn("z3-range", str(self.inspect(bad)))
        with patch.object(ranges.z3.Solver, "check", return_value=ranges.z3.unknown):
            self.assertNotIn("z3-range", str(self.inspect(PYTHON)))

    def test_refresh(self):
        self.inspect(PYTHON)
        contracts.refresh(self.db, "clip.py")
        daily.confirm(self.db, "clip.py", "clamp", ranges.RULE)
        self.assertEqual(self.inspect(PYTHON)["state"], "checked")
        self.assertEqual(self.inspect(PYTHON.replace("min(", "custom("))["state"], "stale")
        self.assertEqual(self.inspect(PYTHON.replace(">", ">="))["state"], "refuted")

    def test_plan(self):
        self.inspect(PYTHON)
        plan = planner.plan(self.db, "clip.py", "clamp")
        self.assertEqual(plan["order"], ["z3-range"])
        report = planner.run(self.db, "clip.py", "clamp")
        self.assertEqual(report["status"], "proved")
        automatic.record(self.db, report)
        evidence = contracts.load(self.db, "clip.py")["units"]["clamp"]["clauses"][0]["evidence"]
        self.assertEqual(evidence["module_digest"], plan["sha256"])
        self.inspect(PYTHON.replace(">", ">="))
        with self.assertRaisesRegex(ValueError, "source changed"):
            planner.run(self.db, "clip.py", "clamp", expected_sha256=plan["sha256"])
        self.assertEqual(planner.run(self.db, "clip.py", "clamp")["status"], "refuted")
        other = planner.plan(self.db, "clip.py", "clamp", "ValueError when x is NaN")
        self.assertFalse(other["order"])
        (self.root/"test_clip.py").write_text("def test_clip(): pass")
        self.assertFalse(planner.plan(self.db, "test_clip.py", "test_clip")["order"])

    def test_affixes(self):
        code = ("def removeprefix(text, prefix):\n"
                "    if text.startswith(prefix):\n"
                "        return text[len(prefix):]\n    return text\n")
        self.assertEqual(self.inspect(code)["state"], "inferred")
        bad = code.replace("prefix", "suffix").replace("startswith", "endswith").replace("[len(suffix):]", "[:-len(suffix)]")
        self.assertEqual(self.inspect(bad)["state"], "refuted")
        self.assertEqual(self.inspect(bad.replace("if text", "if suffix and text"))["state"], "inferred")
        self.assertEqual(self.inspect(code.replace("prefix):]", "prefix) + 1:]"))["state"], "refuted")
        self.assertNotIn("z3-affix", str(self.inspect(code.replace("startswith", "endswith"))))

    def test_inconclusive(self):
        rows = contracts.verdicts("AP-CLAUSE c1 pass Not confirmed.\n"
                                  "AP-CLAUSE c1 pass Confirmed over all paths.\n"
                                  "AP-CLAUSE c2 fail counterexample\nAP-CLAUSE c2 review Not confirmed.")
        self.assertEqual(rows["c1"][0], "review")
        self.assertEqual(rows["c2"][0], "fail")

    def test_guard(self):
        path = self.root / "limit.ts"
        path.write_text(TS)
        row = automatic.inspect_change(self.db, path.name, time.monotonic()+10)
        self.assertEqual(row["evidence"]["guard:parseActionLimit"]["status"], "proved")
        self.assertEqual(row["evidence"]["limit:parseActionLimit"]["status"], "proved")
        path.write_text(TS.replace("return fallback", "return 0"))
        row = daily.inspect_units(self.db, path.name, {})[0]
        self.assertEqual(row["state"], "refuted")
        self.assertIn("expected 2, got 0", str(row))
        path.write_text(TS.replace("return fallback", "return\nfallback"))
        self.assertEqual(daily.inspect_units(self.db, path.name, {})[0]["state"], "stale")
