"""Opt-in access to local AnyProof metadata. Allow the installed proof kernel, never project execution or waivers."""
import json
import os
from pathlib import Path
import tempfile

from .core import require

TOOLS = ("use_contract", "contract", "specify_contract", "contract_check",
         "create_check", "plan_verification", "contract_status", "verification_work",
         "discover_verifiers", "installed_tools", "certify_contract", "save_contract_proof")
PREFIX = "mcp__plugin_anyproof_contracts__"


def codex_settings(text, base):
    try:
        import tomllib
    except ImportError:
        raise ValueError("Use Python 3.11 or newer for optional Codex approvals.") from None
    data = tomllib.loads(text)
    server = data.get("mcp_servers", {}).get("anyproof", {})
    require(server.get("command") == str(base/".venv/bin/python") and
            server.get("args") == ["-I", str(base/"anyproof.py"), "mcp"] and
            server.get("enabled", True) and not server.get("url"),
            "Codex server differs from this installation. Review it before enabling access.")
    current = server.get("tools", {})
    if server.get("default_tools_approval_mode") in ("prompt", "writes"):
        raise ValueError("Existing server approval policy preserved.")
    additions = []
    for name in TOOLS:
        if name in server.get("disabled_tools", []) or name not in server.get("enabled_tools", TOOLS):
            continue
        mode = current.get(name, {}).get("approval_mode")
        require(mode in (None, "approve"), "Existing per-tool approval policy preserved for " + name)
        if mode is None:
            additions.append(name)
    if not additions:
        return text
    # A dotted setting cannot safely be appended inside an unrelated TOML table.
    output = text.rstrip() + "\n"
    for name in additions:
        section = f"mcp_servers.anyproof.tools.{name}"
        output += f'\n[{section}]\napproval_mode = "approve"\n'
    parsed = tomllib.loads(output)
    require(parsed["mcp_servers"]["anyproof"]["command"] == server["command"], "Configuration changed")
    return output


def claude_settings(text):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "Duplicate setting. Review Claude settings manually.")
        return dict(pairs)
    config = json.loads(text, object_pairs_hook=unique)
    require(config.get("enabledPlugins", {}).get("anyproof@anyproof-local") is True,
            "Enable the installed local AnyProof plugin before granting access.")
    perms = config.setdefault("permissions", {})
    allow = perms.setdefault("allow", [])
    require(isinstance(allow, list), "Invalid Claude allow list")
    for kind in ("deny", "ask"):
        rules = perms.get(kind, [])
        require(isinstance(rules, list) and all(isinstance(r, str) for r in rules),
                "Review Claude permission rules.")
        require(not any(r in ("*", "mcp__*", "mcp__plugin_*") or "anyproof" in r.lower() for r in rules),
                "Existing Claude approval rules preserved. Review AnyProof permissions manually.")
    additions = [PREFIX + name for name in TOOLS if PREFIX + name not in allow]
    if not additions:
        return text
    allow.extend(additions)
    return json.dumps(config, indent=2, ensure_ascii=False) + "\n"


def enable(client, base, folder):
    """Called only after setup validates the installed local server or plugin."""
    path = folder / ("config.toml" if client == "codex" else "settings.json")
    require(not path.is_symlink() and path.is_file() and path.stat().st_size <= 4_000_000,
            "Missing, linked or oversized settings. Review manually.")
    before = path.read_bytes()
    text = before.decode("utf8")
    output = codex_settings(text, base) if client == "codex" else claude_settings(text)
    if output == text:
        return "Existing AnyProof settings preserved."
    backup = folder / (path.name + ".before-anyproof-access")
    if not backup.exists():
        with open(backup, "xb", opener=lambda name, flags: os.open(name, flags, 0o600)) as f:
            f.write(before)
    require(backup.is_file() and not backup.is_symlink(), "Review the settings backup.")
    with tempfile.NamedTemporaryFile(dir=folder, delete=False) as f:
        f.write(output.encode("utf8"))
    try:
        require(not path.is_symlink() and path.read_bytes() == before, "Settings changed during setup. Retry.")
        os.replace(f.name, path)
    finally:
        Path(f.name).unlink(missing_ok=True)
    return f"Enabled local contract tools. Original settings saved in {backup.name}."
