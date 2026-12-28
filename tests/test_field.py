"""Local regression tests for inference and deterministic native cases."""
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, contracts, daily, gate, limits, planner
from ap.core import Project
from ap.frontends import adapters

SOURCE = """export function parsePositiveLimit(n: number): number {
  if (!Number.isFinite(n) || n <= 0) {
    return 1;
  }
  return Math.floor(n);
}
"""
FIXED = SOURCE.replace("<= 0", "< 1")


class FieldTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.src = self.root / "size.ts"

    def test_limit(self):
        self.src.write_text(SOURCE)
        row = automatic.inspect_change(self.db, "size.ts", time.monotonic()+15)
        self.assertIn("x=0.5 expected 1, got 0", " ".join(row["details"]))
        self.assertEqual(row["evidence"]["limit:parsePositiveLimit"]["status"], "refuted")
        self.src.write_text(FIXED)
        c, _ = contracts.refresh(self.db, "size.ts")
        self.assertEqual(contracts.state(c["units"]["parsePositiveLimit"]), "checked")
        self.assertEqual(daily.inspect_units(self.db, "size.ts", {})[0]["state"], "inferred")
        daily.confirm(self.db, "size.ts", "parsePositiveLimit", limits.RULE)
        self.assertEqual(daily.inspect_units(self.db, "size.ts", {})[0]["state"], "checked")
        self.src.write_text(FIXED.replace("Math.floor(n)", "n + 2"))
        self.assertEqual(daily.inspect_units(self.db, "size.ts", {})[0]["state"], "stale")

    def test_read_only(self):
        self.src.write_text('''function readActionLimit(n: unknown, alt: number): number {
  if (typeof n !== "number" || !Number.isFinite(n)) { return alt; }
  return Math.max(1, Math.floor(n));
}
''')
        entry = daily.inspect_units(self.db, "size.ts", {})[0]
        self.assertEqual(entry["state"], "inferred")
        self.assertIsNone(contracts.load(self.db, "size.ts"))
        daily.confirm(self.db, "size.ts", "readActionLimit", limits.RULE)
        self.assertEqual(daily.inspect_units(self.db, "size.ts", {})[0]["state"], "checked")

    def test_rejected(self):
        for bad in [FIXED.replace("return ", "return\n"), FIXED.replace("n)", "m)"),
                    FIXED.replace("Math.floor", "Math.ceil"), FIXED.replace("return 1", "return 2"),
                    FIXED.replace("n: number", "Math: number"), FIXED.replace("n < 1", "n < 7")]:
            self.assertIsNone(limits.model("parsePositiveLimit", bad))
        self.src.write_text(FIXED)
        with patch.object(limits.z3.Solver, "check", return_value=limits.z3.unknown):
            self.assertEqual(daily.inspect_units(self.db, "size.ts", {})[0]["state"], "unchecked")

    def test_native(self):
        (self.root/"draw.mjs").write_text(
            "const saved=Math.random; export function draw(x){return x ? Math.random()*Infinity : saved===Math.random}")
        case = dict(args=[True], expect=10, random=0)
        item = dict(file="draw.mjs", symbol="draw", rule=dict(
            id="sample", description="Draw", version=1, cases=[case,dict(args=[False],expect=True)]))
        self.assertEqual(gate.execute(self.root,item), ("failing","case 1 (random=0): expected 10, got NaN for [true]"))
        case.update(args=[False],expect=False)
        self.assertEqual(gate.execute(self.root,item)[0], "tests_passed")
        for draw in [-1, 1, True, "0", float("nan")]:
            case["random"] = draw
            with self.assertRaises(ValueError):
                gate.rule(item["rule"])
        case["random"] = 0
        item["file"] = "draw.py"
        with self.assertRaisesRegex(ValueError, "JavaScript"):
            gate.validate(dict(version=1, checks=[item]))

    def test_prose(self):
        (self.root / "rounding.py").write_text("def nearest(x): return x")
        claim = "ValueError when x is NaN (x != x)"
        plan = planner.plan(self.db, "rounding.py", "nearest", claim)
        self.assertEqual(plan["order"], [])
        self.assertIn("No verification has run", plan["notes"][0])
        self.assertEqual(plan["recipe_template"]["claim"], claim)
        with self.assertRaisesRegex(ValueError, ".+"):
            planner.plan(self.db, "rounding.py", "nearest", "something invalid")

    def test_diff(self):
        self.assertEqual(list(gate.differences({"a":[True]}, {"a":[1]})),
                         ["result.a[0] expected true, got 1"])
