import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import discovery, native, planner
from ap.core import Project
from ap.frontends import adapters


class Planner(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.root = Path(t.name).resolve()
        self.db = Project(self.root, adapters())
        self.path = self.root / "max.py"
        self.path.write_bytes((ROOT / "examples/maximum.py").read_bytes())

    def test_native_preview(self):
        for name, src, tool, prefix in [
            (
                "Max.java",
                "public class Max {\n public static int maximum(int x, int y) { return x > y ? x : y; }\n}",
                "openjml",
                "//@ ensures",
            ),
            (
                "mx.c",
                "int maximum(int x,int y) { if(x>y) return x; return y; }",
                "frama-c",
                "/*@ ensures",
            ),
        ]:
            (self.root / name).write_text(src)
            with patch.object(native, "find", return_value=None):
                plan = planner.plan(self.db, name)
                self.assertEqual(plan["order"], [])
                self.assertEqual(plan["steps"][0]["tool"], tool)
                code = plan["steps"][0]["harness"]
                self.assertIn(prefix, code)
                self.assertIn(r"\result >= x", code)
                self.assertIn(r"\result == y", code)
                self.assertEqual(planner.run(self.db, name)["status"], "unavailable")
            with (
                patch.object(native, "find", return_value=tool),
                patch.object(native, "execute") as call,
            ):

                def check(temp, t, file):
                    self.assertEqual(t, tool)
                    self.assertEqual((temp.root / file).read_text(), code)
                    self.assertNotEqual(temp.root, self.root)
                    return dict(path=file, status="review_required", sha256="example")

                call.side_effect = check
                self.assertEqual(
                    planner.run(self.db, name)["status"], "review_required"
                )
            self.assertEqual((self.root / name).read_text(), src)

    def test_crosshair_branch(self):
        if not native.find("crosshair"):
            self.skipTest("optional CrossHair")
        src = (ROOT / "examples/branch.py").read_text()
        for code, status in [
            (src, "finding"),
            (src.replace("a < b", "a > b"), "no_counterexample_reported"),
        ]:
            self.path.write_text(code)
            r = planner.run(self.db, self.path)
            self.assertEqual(r["plan"]["order"], ["crosshair"])
            self.assertEqual(r["status"], status, r)
            self.assertEqual(self.path.read_text(), code)

    def test_priority_and_custom(self):
        self.path.write_text("def twice(x): return x+x")
        with self.assertRaises(ValueError):
            planner.plan(self.db, self.path)
        for claim, status in [
            ("result == arg0 + arg0", "proved"),
            ("result == arg0", "refuted"),
        ]:
            r = planner.run(self.db, self.path, claim=claim)
            self.assertEqual(r["status"], status)
            self.assertEqual([x["tool"] for x in r["attempts"]], ["z3"])

    def test_claim_filter(self):
        for claim in (
            "result == result",
            "result == arg2",
            "result != result",
            "arg0 > arg1",
            "result == foo(1)",
            "result == 0 or result != 0",
        ):
            with self.assertRaises(ValueError):
                planner.plan(self.db, self.path, claim=claim)

    def test_stale(self):
        p = planner.plan(self.db, self.path)
        self.path.write_text("def maximum(a,b): return a")
        with self.assertRaisesRegex(ValueError, "changed"):
            planner.run(self.db, self.path, expected_sha256=p["sha256"])

    def test_overflow(self):
        p = ROOT / "examples/overflow.c"
        r = planner.run(Project(ROOT, adapters()), p)
        self.assertEqual(r["status"], "refuted")
        self.assertEqual(r["attempts"][0]["obligation"], "no signed overflow")

    def test_reject_execution(self):
        self.path.write_text("def maximum(a,b): return unknown(a,b)")
        with patch.object(native, "execute") as run:
            self.assertEqual(planner.run(self.db, self.path)["status"], "unavailable")
            run.assert_not_called()

    def test_discovery(self):
        (self.root / "Cargo.toml").touch()
        (self.root / "lib.rs").touch()
        r = discovery.discover(self.db, "lib.rs")
        self.assertIn("Cargo.toml", r["project_files"])
        self.assertIn("verus", r["commands_detected"])
        self.assertFalse(r["automatic_harness"])

    def test_fallback(self):
        with (
            patch.object(native, "find", return_value="mock"),
            patch.object(
                planner,
                "attempt",
                side_effect=[{"status": "unknown"}, {"status": "finding"}],
            ) as mock,
        ):
            r = planner.run(self.db, self.path)
            self.assertEqual(r["status"], "finding")
            self.assertEqual(
                [call.args[2]["tool"] for call in mock.call_args_list],
                ["z3", "crosshair"],
            )
            self.assertEqual(
                len({call.args[1]["claim"] for call in mock.call_args_list}), 1
            )

    def test_cli(self):
        cli = [sys.executable, "-I", str(ROOT / "anyproof.py"), "auto", "max.py"]
        proc = subprocess.run(cli, cwd=self.root, text=True, capture_output=True)
        self.assertEqual(proc.returncode, 4, proc.stderr)
        self.assertEqual(json.loads(proc.stdout)["status"], "model_proved")
