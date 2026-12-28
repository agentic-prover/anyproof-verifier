"""Check installation alignment without changing real client settings."""
import contextlib
import io
import json
import os
from pathlib import Path
import shlex
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import setup
from enable import stage


class AlignmentTests(unittest.TestCase):
    def test_codex_hook_conflict(self):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp)
            old = home / "old anyproof"
            old.mkdir()
            script = old / "codex_hook.py"
            script.touch()
            python = str(ROOT / ".venv/bin/python")
            def config(file):
                command = shlex.join([python, "-I", str(file)])
                handler = dict(type="command", command=command)
                return json.dumps({"hooks": {"Stop": [{"hooks": [handler]}]}})
            path = home / "hooks.json"
            path.write_text(config(script))
            before = path.read_bytes()
            def call(*args):
                if args[0] == "sh":
                    return "fixture"
                if args[-1] == "--config":
                    return config(ROOT / "codex_hook.py")
                if args == ("codex", "mcp", "list", "--json"):
                    return "[]"
                self.fail("Unexpected registration or approval")
            with patch.dict(os.environ, CODEX_HOME=tmp), patch.object(setup, "call", side_effect=call), \
                    patch.object(setup.shutil, "which", side_effect=lambda n: n == "codex"), \
                    contextlib.redirect_stdout(io.StringIO()) as output:
                self.assertEqual(setup.setup(True), 2)
                self.assertIn("Different or duplicate", output.getvalue())
            self.assertEqual(path.read_bytes(), before)
            self.assertFalse((home / "hooks.before-anyproof.json").exists())

    def test_claude_plugin_alignment(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "team's build"
            for folder in (".claude-plugin", "hooks", "skills"):
                shutil.copytree(ROOT / folder, base / folder)
            root = stage(base) / "plugins/anyproof"
            items = [dict(id="anyproof@anyproof-local", installPath=str(root), enabled=True)]
            setup.check_claude(base, items)
            for bad in ([], items * 2, [dict(items[0], enabled=False)]):
                with self.assertRaises(ValueError):
                    setup.check_claude(base, bad)
            for name in (".mcp.json", "hooks/hooks.json"):
                path = root / name
                original = path.read_text()
                changed = original.replace("anyproof.py", "other.py")
                self.assertNotEqual(original, changed)
                path.write_text(changed)
                with self.assertRaises(ValueError):
                    setup.check_claude(base, items)
                self.assertEqual(path.read_text(), changed)
                path.write_text(original)
