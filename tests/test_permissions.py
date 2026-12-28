import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import permissions, commands


class PermissionsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        self.base = self.folder/"tool folder"
        self.toml = ('[mcp_servers.anyproof]\ncommand = ' + json.dumps(str(self.base/".venv/bin/python"))
                     + '\nargs = ' + json.dumps(["-I", str(self.base/"anyproof.py"), "mcp"])
                     + '\n[desktop]\ntheme="dark"\n')
        self.json = dict(enabledPlugins={"anyproof@anyproof-local":True},
                         permissions={"allow":["Read"],"deny":["Bash(rm *)"]})

    @unittest.skipIf(sys.version_info < (3,11), "TOML support")
    def test_scoped(self):
        for client, name, content in (("codex", "config.toml", self.toml),
                                      ("claude", "settings.json", json.dumps(self.json))):
            path = self.folder/name
            path.write_text(content)
            permissions.enable(client, self.base, self.folder)
            after = path.read_text()
            for key in ("contract_check","create_check","verification_work","discover_verifiers","installed_tools","certify_contract","save_contract_proof"):
                self.assertIn(key, after)
            for key in ("run_verification","waive_contract","auto_approve","pin_baseline"):
                self.assertNotIn(key, after)
            self.assertIn("theme" if client=="codex" else "Bash(rm *)", after)
            self.assertEqual((self.folder/(name+".before-anyproof-access")).read_text(),content)
            permissions.enable(client, self.base, self.folder)
            self.assertEqual(path.read_text(),after)

    def test_receipt_permissions(self):
        restricted = self.toml.replace("[desktop]", 'disabled_tools=["save_contract_proof"]\n[desktop]')
        self.assertNotIn("tools.save_contract_proof]", permissions.codex_settings(restricted, self.base))
        denied = self.toml + '[mcp_servers.anyproof.tools.save_contract_proof]\napproval_mode="prompt"\n'
        with self.assertRaises(ValueError):
            permissions.codex_settings(denied, self.base)
        self.json["permissions"]["deny"].append(permissions.PREFIX + "save_contract_proof")
        with self.assertRaises(ValueError):
            permissions.claude_settings(json.dumps(self.json))

    def test_conflicts(self):
        for txt in [self.toml.replace("python", "other"), self.toml +
                   '[mcp_servers.anyproof.tools.contract]\napproval_mode="prompt"\n']:
            with self.assertRaises(ValueError):
                permissions.codex_settings(txt,self.base)
        self.json["permissions"]["ask"] = ["mcp__plugin_anyproof_contracts__contract"]
        with self.assertRaises(ValueError):
            permissions.claude_settings(json.dumps(self.json))
        path = self.folder/"settings.json"
        path.symlink_to(self.folder/"elsewhere")
        with self.assertRaises(ValueError):
            permissions.enable("claude",self.base,self.folder)

    def test_opt_in(self):
        with patch("ap.setup.setup", return_value=0) as setup:
            commands.cli(["setup"])
            setup.assert_called_once_with(False)
            commands.cli(["setup", "--allow-local-checks"])
            setup.assert_called_with(True)
