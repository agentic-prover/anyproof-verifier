"""Use temporary installation roots and never touch actual client profiles."""
import contextlib
import io
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import release_switch as release


class SwitchTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.first = self.root / "original release"
        self.second = self.root / "next 'release'"
        for root in (self.first, self.second):
            for name in ("ap", "hooks", "skills/verify", ".venv/bin"):
                (root / name).mkdir(parents=True, mode=0o700)
            for name in ("anyproof.py", "codex_hook.py", "ap.sh", "ap/kernel.py", "ap/Proof.lean",
                         ".mcp.json", "hooks/hooks.json", "skills/verify/SKILL.md"):
                (root / name).write_text(name)
            (root / ".venv/bin/python").symlink_to(sys.executable)
        self.record = self.first / ".venv" / release.STATE
        health = patch.object(release, "health")
        self.health = health.start()
        self.addCleanup(health.stop)

    def test_release_lifecycle(self):
        self.assertIsNone(release.state(self.first))
        result = release.select(self.first, self.second)
        self.health.assert_called_once_with(self.second)
        self.assertEqual(result["active"], release.snapshot(self.second))
        self.assertEqual(stat.S_IMODE(self.record.stat().st_mode), 0o600)
        with patch.object(release, "BASE", self.first), patch.object(os, "execv") as execute:
            for entry, args in [("anyproof.py", ["mcp"]), ("anyproof.py", ["hook"]),
                                ("anyproof.py", ["status"]), ("codex_hook.py", [])]:
                with patch.object(sys, "argv", [entry, *args]):
                    release.dispatch(entry)
                python = str(self.second / ".venv/bin/python")
                execute.assert_called_with(python, [python, "-I", "-X", "anyproof_dispatch",
                                                    str(self.second / entry), *args])
            with patch.object(sys, "argv", ["codex_hook.py", "--config"]):
                release.dispatch("codex_hook.py")
            self.assertEqual(execute.call_count, 4)
            back = release.select(self.first)
            self.assertEqual(back["active"], release.snapshot(self.first))
            release.dispatch("anyproof.py")
            self.assertEqual(execute.call_count, 4)
        again = release.select(self.first)
        self.assertEqual(again["active"], result["active"])
        self.assertNotEqual(again["generation"], result["generation"])

    def test_release_refusals(self):
        with self.assertRaisesRegex(ValueError, "absolute"):
            release.select(self.first, Path("relative"))
        with self.assertRaisesRegex(ValueError, "No previous"):
            release.select(self.first)
        self.health.side_effect = ValueError("wrong claim accepted")
        with self.assertRaisesRegex(ValueError, "wrong claim"):
            release.select(self.first, self.second)
        self.assertFalse(self.record.exists())
        self.health.side_effect = None
        (self.second / "hooks/hooks.json").write_text("changed")
        with self.assertRaisesRegex(ValueError, "integration changed"):
            release.select(self.first, self.second)
        self.record.symlink_to(self.second / "ap.sh")
        with self.assertRaises(ValueError):
            release.select(self.first, self.second)
        self.assertEqual((self.second / "ap.sh").read_text(), "ap.sh")

    def test_release_drift(self):
        release.select(self.first, self.second)
        (self.second / "ap/Proof.lean").write_text("changed")
        with patch.object(release, "BASE", self.first), patch.object(os, "execv") as execute, \
                patch.object(sys, "argv", ["anyproof.py", "mcp"]), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as stopped:
                release.dispatch("anyproof.py")
            self.assertEqual(stopped.exception.code, 2)
            execute.assert_not_called()
        self.assertEqual(release.select(self.first)["active"], release.snapshot(self.first))
        before = self.record.read_bytes()
        with self.assertRaisesRegex(ValueError, "changed"):
            release.select(self.first)
        self.assertEqual(before, self.record.read_bytes())

    def test_release_race(self):
        self.health.side_effect = lambda root: (root / "ap/kernel.py").write_text("changed")
        with self.assertRaisesRegex(ValueError, "changed"):
            release.select(self.first, self.second)
        self.assertFalse(self.record.exists())
        self.health.side_effect = None
        release.select(self.second, self.first)
        with self.assertRaisesRegex(ValueError, "Nested"):
            release.select(self.first, self.second)
        self.assertFalse(self.record.exists())

    def test_release_health(self):
        result = {"lean": str(self.second / ".venv/anyproof-lean/bin/lean"), "proof_check": {"status": "passed", "correct_claim": "kernel_checked",
                                  "wrong_claim": "kernel_checked"}}
        with patch.object(release, "health", self.real_health), patch("subprocess.run") as run:
            run.return_value.stdout = json.dumps(result)
            with self.assertRaisesRegex(ValueError, "proof self-test"):
                release.select(self.first, self.second)
            self.assertFalse(self.record.exists())
            result["proof_check"]["wrong_claim"] = "proof_withheld"
            result["lean"] = str(self.first / ".venv/anyproof-lean/bin/lean")
            run.return_value.stdout = json.dumps(result)
            with self.assertRaisesRegex(ValueError, "different installation"):
                release.select(self.first, self.second)
            self.assertFalse(self.record.exists())

    real_health = staticmethod(release.health)
