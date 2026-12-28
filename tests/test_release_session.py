"""Exercise release changes against live MCP connections in disposable installations."""
import asyncio
import json
from pathlib import Path
import select
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import release_switch as release


class ReleaseSessions(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.base, self.other = self.root / "current", self.root / "candidate"
        for path in (self.base, self.other):
            (path / ".venv/bin").mkdir(parents=True, mode=0o700)
            # A bare symlink loses the test runner's virtual environment on exec.
            python = path / ".venv/bin/python"
            python.write_text(f'#!/bin/sh\nexec {shlex.quote(sys.executable)} "$@"\n')
            python.chmod(0o700)
            for name in ("ap", "hooks", "skills"):
                shutil.copytree(ROOT / name, path / name, ignore=shutil.ignore_patterns("__pycache__"))
            for name in ("anyproof.py", "codex_hook.py", "ap.sh", ".mcp.json"):
                shutil.copyfile(ROOT / name, path / name)
        health = patch.object(release, "health")
        self.health = health.start()
        self.addCleanup(health.stop)

    def test_release_inflight(self):
        with patch.object(release, "_SESSION", (self.base, None, release.fingerprint(self.base))):
            @release.guarded
            def save():
                with self.assertRaisesRegex(ValueError, "busy"):
                    release.select(self.base, self.other)
                self.health.assert_not_called()
                return "complete"

            self.assertEqual(save(), "complete")
            release.select(self.base, self.other)
            with self.assertRaisesRegex(RuntimeError, "Restart"):
                save()
            release.select(self.base)
            with self.assertRaisesRegex(RuntimeError, "Restart"):
                save()

    def test_release_session(self):
        asyncio.run(self.exercise())

    async def exercise(self):
        project = self.root / "project"
        project.mkdir()
        (project / "counter.py").write_text("def add(x: int) -> int:\n    return x+1\n")
        start = StdioServerParameters(command=sys.executable, cwd=str(project),
                                      args=["-I", str(self.base / "anyproof.py"), "mcp"])
        async with stdio_client(start) as streams:
            async with ClientSession(*streams) as session:
                await session.initialize()
                tools = await session.list_tools()
                names = {tool.name for tool in tools.tools}
                self.assertTrue({"contract", "save_contract_proof", "verification_work"} <= names)
                initial = await session.call_tool("contract", {"path": "counter.py"})
                self.assertFalse(initial.isError)
                claim = json.loads(initial.content[0].text)
                original = {p: p.read_bytes() for p in (project / ".anyproof/contracts").glob("*.json")}
                self.assertTrue(original)
                release.select(self.base, self.other)
                stale = await session.call_tool("specify_contract", {
                    "path": "counter.py", "symbol": "add", "expected_sha256": claim["sha256"],
                    "ensures": ["result == x + 1"]})
                self.assertTrue(stale.isError)
                self.assertIn("Restart", stale.content[0].text)
                release.select(self.base)
                stale = await session.call_tool("verification_work", {})
                self.assertTrue(stale.isError)
                self.assertIn("Restart", stale.content[0].text)
                self.assertEqual(original, {p: p.read_bytes() for p in (project / ".anyproof/contracts").glob("*.json")})
        async with stdio_client(start) as streams:
            async with ClientSession(*streams) as session:
                await session.initialize()
                self.assertFalse((await session.call_tool("verification_work", {})).isError)

                release.select(self.base, self.other)
                release.select(self.base)
                stale = await session.call_tool("verification_work", {})
                self.assertTrue(stale.isError)
                self.assertIn("Restart", stale.content[0].text)

        release.select(self.base, self.other)
        async with stdio_client(start) as streams:
            async with ClientSession(*streams) as session:
                await session.initialize()
                self.assertFalse((await session.call_tool("verification_work", {})).isError)
                release.select(self.base)
                stale = await session.call_tool("verification_work", {})
                self.assertTrue(stale.isError)
                self.assertIn("Restart", stale.content[0].text)

    def test_release_initial_drift(self):
        with patch.object(release, "_SESSION", (self.base, None, release.fingerprint(self.base))):
            calls = []
            save = release.guarded(lambda: calls.append(1))
            save()
            template = self.base / "ap/LoopCode.lean"
            template.write_bytes(template.read_bytes() + b"\n")
            with self.assertRaisesRegex(RuntimeError, "Restart"):
                save()
            self.assertEqual(calls, [1])

    def test_release_hook_lease(self):
        # A hook waits for input after loading the selected verifier. Its
        # directory lock must survive exec into a pre-protocol release.
        (self.other / "codex_hook.py").write_text("print('ready',flush=True)\ninput()\n")
        release.select(self.base, self.other)
        with subprocess.Popen([sys.executable, "-I", str(self.base / "codex_hook.py")],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
            try:
                self.assertTrue(select.select([proc.stdout], [], [], 15)[0])
                self.assertEqual(proc.stdout.readline().strip(), "ready")
                with self.assertRaisesRegex(ValueError, "busy"):
                    release.select(self.base)
            finally:
                proc.communicate("\n", timeout=10)
        release.select(self.base)
