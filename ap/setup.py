"""Configure detected clients without replacing unrelated settings or hook trust."""
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

from .core import require
from .team import save

BASE = Path(__file__).resolve().parents[1]


def call(*cmd):
    proc = subprocess.run(cmd, cwd=BASE, capture_output=True, text=True, timeout=60)
    require(proc.returncode==0,(proc.stderr or proc.stdout or "command failed")[:400])
    return proc.stdout


def configure_codex(base, home, *, inspect_only=False):
    path = home / "hooks.json"
    require(not path.is_symlink(),"linked hooks.json, merge manually")
    data = json.loads(path.read_text()) if path.exists() else {}
    hooks = data.setdefault("hooks",{})
    require(isinstance(hooks,dict),"unexpected hooks format")
    cfg = json.loads(call(str(base/".venv/bin/python"),"-I",str(base/"codex_hook.py"),"--config"))
    added = []
    for event,groups in cfg["hooks"].items():
        current = hooks.setdefault(event,[])
        found = False
        for group in current:
            for handler in group.get("hooks",[]):
                cmd = handler.get("command","")
                if "anyproof_hook.py" in cmd or "codex_hook.py" in cmd:
                    require(not found and handler.get("type") == "command"
                            and cmd == groups[0]["hooks"][0]["command"]
                            and not group.get("matcher") and not handler.get("async"),
                            "Different or duplicate AnyProof hook for " + event +
                            ". Review /hooks and the active installation. No hook was replaced.")
                    found = True
        if not found:
            current.extend(groups)
            added.append(event)
    if added and not inspect_only:
        if path.exists():
            backup = home/"hooks.before-anyproof.json"
            if not backup.exists():
                save(backup,path.read_text())
                backup.chmod(0o600)
        save(path,json.dumps(data,indent=2)+"\n",replace=path.exists())
    return added


def check_claude(base, installed):
    """Only report success for the generated plugin bound to this installation."""
    matches = [p for p in installed if p.get("id") == "anyproof@anyproof-local"]
    require(len(matches) == 1 and matches[0].get("enabled") is True,
            "Expected one enabled local AnyProof plugin. Review claude plugin list.")
    root = Path(matches[0]["installPath"])
    require(root.is_absolute(), "Expected an absolute plugin path.")
    python, main = str(base / ".venv/bin/python"), str(base / "anyproof.py")
    config = json.loads((root / ".mcp.json").read_text())
    require(config == {"mcpServers": {"contracts": {"command": python, "args": ["-I", main, "mcp"]}}},
            "Claude MCP server differs from this installation. Check the selected plugin.")
    expected = json.loads((base / "hooks/hooks.json").read_text())
    for groups in expected["hooks"].values():
        for group in groups:
            for handler in group["hooks"]:
                handler["command"] = shlex.join([python, "-I", main, "hook"])
    require(json.loads((root / "hooks/hooks.json").read_text()) == expected,
            "Claude hooks differ from the local MCP installation. Review the plugin before enabling checks.")


def setup(allow_local_checks=False):
    print(call("sh",str(BASE/"link-cli.sh")).strip())
    errors = []
    for client in ["codex","claude"]:
        if not shutil.which(client):
            print(client, "not installed. Run anyproof setup after installation.")
            continue
        try:
            if client=="codex":
                home = Path(os.environ.get("CODEX_HOME", Path.home()/".codex"))
                home.mkdir(mode=0o700, parents=True, exist_ok=True)
                servers = json.loads(call("codex","mcp","list","--json"))
                old = next((x for x in servers if x["name"]=="anyproof"),None)
                py = str(BASE/".venv/bin/python")
                args = ["-I",str(BASE/"anyproof.py"),"mcp"]
                if old:
                    require(old.get("enabled") and old["transport"].get("command")==py and
                            old["transport"].get("args")==args,"existing AnyProof server differs or is disabled")
                else:
                    configure_codex(BASE, home, inspect_only=True)
                    call("codex","mcp","add","anyproof","--",py,*args)
                added = configure_codex(BASE,home)
                print("Codex configured.", "Review new commands in /hooks." if added else "Existing hooks preserved. Check trust in /hooks.")
            else:
                listings = call("claude","plugin","list","--json")
                old = next((x for x in json.loads(listings) if x.get("id")=="anyproof@anyproof-local"),None)
                if not old:
                    call(sys.executable,"-I",str(BASE/"enable.py"))
                    if "anyproof-local" not in call("claude","plugin","marketplace","list"):
                        call("claude","plugin","marketplace","add",str(BASE/"local-marketplace"))
                    call("claude","plugin","install","anyproof@anyproof-local","--scope","user")
                    listings = call("claude","plugin","list","--json")
                check_claude(BASE, json.loads(listings))
                print("Claude Code configured.")
            if allow_local_checks:
                from .permissions import enable
                if client == "claude":
                    check_claude(BASE, json.loads(call("claude","plugin","list","--json")))
                    folder = Path(os.environ.get("CLAUDE_CONFIG_DIR", Path.home()/".claude"))
                else:
                    folder = Path(os.environ.get("CODEX_HOME", Path.home()/".codex"))
                print(enable(client, BASE, folder))
        except (ValueError, OSError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired) as exc:
            errors.append(client)
            print(client,"setup incomplete:",str(exc)[:300])
    print("Start fresh sessions. Try anyproof demo, then anyproof dashboard.")
    if not shutil.which("anyproof"):
        print('Add to your shell profile: export PATH="$HOME/.local/bin:$PATH"')
    return 2 if errors else 0
