import asyncio
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import z3
from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import native
from ap.core import Project
from ap.frontends import adapters


class Test(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="anyproof test ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        for p in (ROOT / "examples").glob("*.*"):
            (self.root / p.name).write_bytes(p.read_bytes())

    def lifecycle(self, name):
        p = self.root / name
        original = p.read_text()
        self.db.pin(name, {"maximum": "result >= arg0 and result >= arg1"})
        file = self.db.record(name)
        old = file.read_bytes()
        for c in json.loads(old)["functions"]["maximum"]["checks"].values():
            solver = z3.Solver()
            solver.from_string(c["smt2"])
            self.assertEqual(solver.check(), z3.unsat)
        p.write_text(original.replace(" > ", " < "))
        r = self.db.check(name)
        self.assertEqual(r["status"], "regression")
        w = next(i["witness"] for i in r["regressions"] if i["claim"] == "maximum")
        self.assertNotEqual(w["a"], w["b"])
        with self.assertRaises(ValueError):
            self.db.pin(name)
        p.write_text(original.replace(" > ", " >= "))
        self.assertEqual(self.db.check(name)["status"], "checked")
        self.assertEqual(old, file.read_bytes())
        p.unlink()
        self.assertEqual(self.db.check(name)["status"], "incomplete")

    def test_python(self):
        self.lifecycle("maximum.py")

    def test_c(self):
        self.lifecycle("maximum.c")

    def test_semantics(self):
        r = self.db.check("overflow.c")
        self.assertEqual(
            r["functions"]["increment"]["checks"]["no signed overflow"]["witness"],
            {"a": 2147483647},
        )
        (self.root / "inc.py").write_text("def inc(x): return x+1")
        self.assertEqual(
            self.db.check("inc.py")["functions"]["inc"]["checks"]["increment"][
                "status"
            ],
            "proved",
        )
        (self.root / "inc.c").write_text(
            "int inc(int x){return x<2147483647 ? x+1 : x;}"
        )
        self.assertEqual(self.db.check("inc.c")["status"], "checked")

    def test_decline(self):
        for src in [
            "def f(a): return a*a",
            "def f(x): return x()",
            "import os",
            "def f(x): return True",
            "def f(:",
            "def f(x): return x>0",
        ]:
            (self.root / "f.py").write_text(src)
            self.assertEqual(self.db.check("f.py")["status"], "incomplete")
        with self.assertRaises(ValueError):
            self.db.pin("maximum.py", {"maximum": "result == 1"})
        self.assertEqual(
            self.db.check("maximum.py", {"maximum": 'eval("1")'})["status"],
            "incomplete",
        )
        self.assertEqual(self.db.check("x.rs")["status"], "incomplete")
        with self.assertRaises(ValueError):
            self.db.check("../foo.c")

    def test_hook(self):
        config = json.loads((ROOT / "hooks/hooks.json").read_text())["hooks"]

        def fire(event):
            args = dict(
                cwd=str(self.root),
                hook_event_name=event,
                tool_input=dict(file_path="maximum.py"),
            )
            cmd = config[event][0]["hooks"][0]["command"]
            return subprocess.check_output(
                cmd,
                shell=True,
                cwd=self.root,
                env=dict(
                    os.environ,
                    CLAUDE_PLUGIN_ROOT=str(ROOT),
                    CLAUDE_PROJECT_DIR=str(self.root),
                ),
                text=True,
                input=json.dumps(args),
            )

        contract = "# ensures: result >= a and result >= b\ndef maximum(a: int, b: int) -> int:\n    return "
        (self.root / "maximum.py").write_text(contract + "a if a > b else b\n")
        said = json.loads(fire("PostToolUse"))["hookSpecificOutput"]["additionalContext"]
        self.assertIn("1 proved on every path", said)
        self.assertNotIn("FAILS", said)
        (self.root / "maximum.py").write_text(contract + "a\n")
        said = json.loads(fire("PostToolUse"))["hookSpecificOutput"]["additionalContext"]
        self.assertIn("changed: maximum FAILS (input reproduced)", said)
        self.assertIn("breaks 'result >= b'", said)
        self.assertLessEqual(said.count("maximum.py: method"), 1)

    def test_mcp(self):
        config = json.loads((ROOT / ".mcp.json").read_text())["mcpServers"]["contracts"]
        launch = StdioServerParameters(
            **json.loads(
                json.dumps(config).replace("${CLAUDE_PLUGIN_ROOT}", str(ROOT))
            ),
            cwd=str(self.root),
            env={"CLAUDE_PROJECT_DIR": str(self.root)},
        )

        async def run():
            async with stdio_client(launch) as (read, write):
                async with ClientSession(read, write) as session:
                    await session.initialize()
                    tools = {t.name for t in (await session.list_tools()).tools}
                    self.assertTrue(
                        {
                            "verify_claim",
                            "discover_verifiers",
                            "plan_verification",
                            "run_verification",
                        }
                        <= tools
                    )

                    async def call(name, **args):
                        r = await session.call_tool(name, args)
                        self.assertFalse(r.isError, r.content)
                        return r.structuredContent

                    (self.root / "order.smt2").write_bytes(
                        (ROOT / "examples/polyglot/order.smt2").read_bytes()
                    )
                    p = await call(
                        "plan_verification",
                        path="order.smt2",
                        symbol="order",
                        claim="max is an upper bound",
                    )
                    self.assertEqual(p["recipe_template"]["source"], "order.smt2")
                    directory = self.root / ".anyproof/recipes"
                    directory.mkdir(parents=True)
                    (directory / "order.json").write_bytes(
                        (
                            ROOT / "examples/polyglot/.anyproof/recipes/order.json"
                        ).read_bytes()
                    )
                    p = await call("plan_verification", path="order.smt2")
                    self.assertEqual(p["order"], ["recipe:order"])
                    result = await call(
                        "run_verification",
                        path=p["path"],
                        symbol=p["symbol"],
                        claim=p["claim"],
                        expected_sha256=p["sha256"],
                    )
                    self.assertEqual(result["status"], "use_cli")
                    self.assertEqual(result["cli_args"][-1], p["plan_id"])
                    facts = await call("discover_verifiers", path="maximum.py")
                    self.assertTrue(facts["z3_adapter"])
                    p = await call("plan_verification", path="maximum.py")
                    self.assertEqual(p["order"][0], "z3")
                    params = dict(
                        path=p["path"],
                        symbol=p["symbol"],
                        claim=p["claim"],
                        expected_sha256=p["sha256"],
                    )
                    result = await call("run_verification", **params)
                    self.assertEqual(result["status"], "model_proved")
                    (self.root / "maximum.py").write_text("def maximum(a,b): return b")
                    stale = await session.call_tool("run_verification", params)
                    self.assertTrue(stale.isError)
                    (self.root / "maximum.py").write_bytes(
                        (ROOT / "examples/maximum.py").read_bytes()
                    )
                    if native.find("crosshair"):
                        p = await call("plan_verification", path="branch.py")
                        self.assertIn("post:", p["steps"][0]["harness"])
                        result = await call(
                            "run_verification",
                            path=p["path"],
                            symbol=p["symbol"],
                            claim=p["claim"],
                            expected_sha256=p["sha256"],
                        )
                        self.assertEqual(result["status"], "finding")
                    for claim, expected in [
                        ("result >= arg0", "model_proved"),
                        ("result <= arg0", "refuted"),
                    ]:
                        res = await session.call_tool(
                            "verify_claim",
                            dict(path="maximum.py", symbol="maximum", claim=claim),
                        )
                        self.assertFalse(res.isError)
                        self.assertEqual(res.structuredContent["status"], expected)

        asyncio.run(run())

    def test_crosshair(self):
        if not native.find("crosshair"):
            self.skipTest("optional CrossHair missing")
        for name, expected in [
            ("bad_max.py", "finding"),
            ("good_max.py", "no_counterexample_reported"),
        ]:
            r = native.execute(
                Project(ROOT, adapters()), "auto", "examples/native/" + name
            )
            self.assertEqual(r["status"], expected, r)

    def test_pytest_history(self):
        from ap import automatic, daily
        name = "test_trial.py"
        source = self.root / name
        source.write_text("def test_trial(): assert True\n")
        helper = self.root / "helper.py"
        helper.write_text("n = 1\n")
        case, code, mutate = "", 0, False

        def runner(argv, **kwargs):
            self.assertEqual(argv[-2:], ["--", name])
            report = Path(next(a.split("=", 1)[1] for a in argv if a.startswith("--junitxml=")))
            report.write_text(
                f'<testsuites><testsuite tests="1" errors="0" failures="{int(case == "failure")}" '
                f'skipped="{int(case == "skipped")}"><testcase file="{name}" name="test_trial">'
                + (f"<{case}/>" if case else "") + "</testcase></testsuite></testsuites>")
            if mutate:
                helper.write_text("n = 3\n")
            return subprocess.CompletedProcess(argv, code, b"", b"")

        with patch.dict(os.environ, ANYPROOF_HOME=str(self.root / ".cache")), \
                patch.object(native.shutil, "which", return_value=sys.executable), \
                patch.object(native.subprocess, "run", side_effect=runner) as run:
            def check(expected):
                self.assertEqual(native.execute(self.db, "pytest", name)["status"], expected)
                self.assertEqual(native.pytest_history(self.db)[name]["status"], expected)
            check("tests_passed")
            rows = daily.review(self.db, [name])
            self.assertEqual(daily.verdict(rows), 2)
            self.assertEqual(rows[0]["pytest_run"]["counts"]["passed"], 1)
            automatic.work(self.db)
            self.assertEqual(run.call_count, 1)
            helper.write_text("n = 2\n")
            self.assertEqual(native.pytest_history(self.db)[name]["status"], "stale")
            case, code = "failure", 1
            check("tests_failed")
            self.assertEqual(daily.verdict(daily.review(self.db, [name])), 3)
            case, code = "skipped", 0
            check("incomplete")
            case, code = "", 5
            check("no_tests")
            code = 1
            check("error")
            self.assertNotIn("1 passed", native.pytest_history(self.db)[name]["message"])
            code, mutate = 0, True
            self.assertEqual(native.execute(self.db, "pytest", name)["status"], "source_changed")
            self.assertEqual(native.pytest_history(self.db)[name]["status"], "stale")
            run.side_effect = subprocess.TimeoutExpired("pytest", 60)
            check("timeout")

    def test_pytest_report_rejects_wrong_scope(self):
        report = self.root / "report.xml"
        for path, count in [("another.py", 1), ("test_trial.py", 2)]:
            report.write_text(f'<testsuites><testsuite tests="{count}" errors="0" failures="0" skipped="0">'
                              f'<testcase file="{path}" name="trial"/></testsuite></testsuites>')
            with self.assertRaises(ValueError):
                native.pytest_counts(report, "test_trial.py")

    def test_native_command_construction(self):
        for name, cmd in [
            ("Max.java", ["openjml", "--esc", "--progress"]),
            ("max.c", ["frama-c", "-wp", "-wp-rte"]),
        ]:
            with (
                patch.object(native, "find", return_value=cmd[0]),
                patch(
                    "subprocess.run",
                    return_value=subprocess.CompletedProcess([], 0, "", ""),
                ) as mock,
            ):
                r = native.execute(
                    Project(ROOT, adapters()), "auto", "examples/native/" + name
                )
                self.assertEqual(mock.call_args.args[0][:-1], cmd)
                self.assertEqual(r["status"], "review_required")

    def test_custom(self):
        r = native.execute(
            self.db,
            "custom",
            "maximum.py",
            [sys.executable, "-c", "import sys;print(sys.argv[1])", "{file}"],
        )
        self.assertEqual(r["status"], "review_required")
        self.assertIn("maximum.py", r["stdout"])

    def test_independent_backend(self):
        class Bit:
            model = "one-bit-constant"

            def analyze(self, source, proposals):
                return {
                    "bit": {
                        "signature": [],
                        "checks": {
                            "is one": {
                                "status": "proved" if source == b"1" else "refuted"
                            }
                        },
                    }
                }

        db = Project(self.root, {".bit": Bit()})
        p = self.root / "x.bit"
        p.write_bytes(b"1")
        db.pin("x.bit")
        p.write_bytes(b"0")
        self.assertEqual(db.check("x.bit")["status"], "regression")
