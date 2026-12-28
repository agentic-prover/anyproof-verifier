import asyncio
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from enable import stage
from ap import automatic, infrastructure, native
from ap.core import Project
from ap.frontends import adapters


class Automation(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory(prefix="anyproof agent ")
        self.addCleanup(t.cleanup)
        base = Path(t.name).resolve()
        self.root = base / "unfamiliar project"
        self.root.mkdir()
        self.cache = base / "cache"
        self.db = Project(self.root, adapters())
        ctx = patch.dict(
            os.environ,
            dict(
                ANYPROOF_HOME=str(self.cache),
                CLAUDE_PROJECT_DIR=str(self.root),
                CLAUDE_PLUGIN_ROOT=str(ROOT),
            ),
        )
        ctx.start()
        self.addCleanup(ctx.stop)
        self.fire("SessionStart")

    def fire(self, kind, tool="Edit", path="f.py", **kw):
        event = dict(
            cwd=str(self.root),
            session_id="fresh",
            hook_event_name=kind,
            tool_name=tool,
            tool_input=dict(file_path=path),
            **kw,
        )
        return automatic.handle(self.db, event)

    def test_direct(self):
        p = self.root / "f.py"
        p.write_text("def maximum(a,b): return a if a>b else b")
        self.assertIn("proved", str(self.fire("PostToolUse", "Write")))
        self.assertIsNone(self.fire("Stop"))
        p.write_text("def maximum(a,b): return a if a<b else b")
        self.assertIn("refuted", str(self.fire("PostToolUse")))
        self.assertEqual(self.fire("Stop")["decision"], "block")
        self.assertIsNone(self.fire("Stop", stop_hook_active=True))
        self.assertIsNone(self.fire("Stop"))
        self.fire("UserPromptSubmit")
        self.assertIsNone(self.fire("Stop"))

    def test_shell_batch(self):
        (self.root / "a.c").write_text("int increment(int a){return a+1;}")
        (self.root / "mystery").write_text("small program")
        (self.root / "x.bin").write_bytes(b"\x00\x01")
        msg = str(self.fire("PostToolUseFailure", "Bash"))
        self.assertIn("2147483647", msg)
        self.assertEqual(automatic.work(self.db)["total"], 2)
        self.assertIsNone(self.fire("PostToolUse", "Bash"))
        self.assertEqual(self.fire("Stop")["decision"], "block")

    def test_last_scan(self):
        (self.root / "x.fn").write_text("f")
        self.assertEqual(self.fire("Stop")["decision"], "block")
        self.assertIn("x.fn", str(automatic.work(self.db)))
        self.fire("SessionEnd")
        self.assertFalse(list(automatic.cache(self.db).glob("session-*")))

    def test_assets(self):
        (self.root / ".anyproof").mkdir()
        (self.root / ".anyproof/ignore").write_text("content")
        self.assertIsNone(self.fire("PostToolUse", "Write", ".anyproof/ignore"))
        self.assertIsNone(self.fire("PostToolUse", "Bash"))

    def test_crosshair(self):
        if not native.find("crosshair"):
            self.skipTest("optional CrossHair")
        shutil.copy(ROOT / "examples/branch.py", self.root / "f.py")
        msg = str(self.fire("PostToolUse"))
        self.assertIn("crosshair", msg)
        self.assertIn("finding", msg)

    def test_installer(self):
        folder = self.root / "plugin staging"
        for directory in (".claude-plugin", "hooks", "skills"):
            shutil.copytree(ROOT / directory, folder / directory)
        for name in ("anyproof.py", "ap", "ap.sh", ".venv"):
            (folder / name).symlink_to(ROOT / name)
        market = stage(folder)
        target = market / "plugins/anyproof"
        hooks = json.loads((target / "hooks/hooks.json").read_text())["hooks"]
        event = dict(
            hook_event_name="SessionStart", cwd=str(self.root), session_id="check"
        )
        result = subprocess.check_output(
            hooks["SessionStart"][0]["hooks"][0]["command"],
            shell=True,
            input=json.dumps(event),
            text=True,
            cwd=self.root,
        )
        self.assertIn("automatically after each edit", result)
        self.assertTrue((target / ".mcp.json").exists())
        self.assertTrue((market / ".claude-plugin/marketplace.json").exists())

    def test_create_protection(self):
        p = self.root / "arbitrary"
        p.write_text("input")
        for name in ("check", "../bad"):
            with self.assertRaises(ValueError):
                infrastructure.create(
                    self.db,
                    p,
                    "x",
                    "spec",
                    "bad",
                    name,
                    "py",
                    "pass",
                    ["python-plugin", "{harness}"],
                    "test",
                    "OK",
                )
        self.assertFalse(self.db.store.exists())

    def test_mcp_creation_reuse(self):
        p = self.root / "sample.newtype"
        p.write_text("blue,green,blue")
        self.fire("PostToolUse", "Write", p.name)
        harness = """import sys
from pathlib import Path
items=Path(sys.argv[1]).read_text().split(',')
if items[0]!=items[-1]: sys.exit(1)
print('checked endpoints')
"""
        env = dict(CLAUDE_PROJECT_DIR=str(self.root), ANYPROOF_HOME=str(self.cache))
        params = StdioServerParameters(
            command=sys.executable,
            args=["-I", str(ROOT / "anyproof.py"), "mcp"],
            cwd=str(self.root),
            env=env,
        )

        async def run():
            async with stdio_client(params) as (read, write):
                async with ClientSession(read, write) as client:
                    await client.initialize()

                    async def call(tool, **args):
                        r = await client.call_tool(tool, args)
                        self.assertFalse(r.isError, r.content)
                        return r.structuredContent

                    self.assertEqual((await call("verification_work"))["attention"], 1)
                    pl = await call("plan_verification", path=p.name)
                    spec = dict(
                        path=p.name,
                        symbol="row",
                        claim="first equals last",
                        expected_sha256=pl["sha256"],
                        name="ends",
                        extension="py",
                        harness=harness,
                        argv=["python-plugin", "-I", "{harness}", "{source}"],
                        pass_marker="checked endpoints",
                    )
                    created = await call("create_check", **spec)
                    self.assertTrue((self.root / created["harness"]).exists())
                    self.assertTrue(
                        (await client.call_tool("create_check", spec)).isError
                    )
                    for i, expected in enumerate(
                        ["tests_passed", "command_failed", "tests_passed"]
                    ):
                        if i:
                            p.write_text("a,b,c" if i == 1 else "c,b,c")
                            self.assertIn(
                                "recipe:ends",
                                str(self.fire("PostToolUse", "Edit", p.name)),
                            )
                        plan = await call("plan_verification", path=p.name)
                        r = await call(
                            "run_verification",
                            path=p.name,
                            symbol=plan["symbol"],
                            claim=plan["claim"],
                            expected_sha256=plan["sha256"],
                        )
                        self.assertEqual(r["status"], "use_cli")
                        proc = subprocess.run(
                            [
                                sys.executable,
                                "-I",
                                str(ROOT / "anyproof.py"),
                                *r["cli_args"],
                            ],
                            capture_output=True,
                            text=True,
                            cwd=self.root,
                        )
                        self.assertEqual(
                            json.loads(proc.stdout)["status"], expected, proc.stderr
                        )
                        self.assertEqual(
                            (await call("verification_work"))["attention"], int(i == 1)
                        )
                    self.assertIsNone(self.fire("Stop"))

        asyncio.run(run())
