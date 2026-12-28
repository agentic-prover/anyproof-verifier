"""Prepare a local marketplace for a persistent user installation."""

import json
import shlex
import shutil
from pathlib import Path


def stage(base):
    root = base / "local-marketplace"
    target = root / "plugins" / "anyproof"
    manifest = base / ".claude-plugin" / "plugin.json"
    if root.exists() and not (root / ".anyproof-generated").exists():
        raise ValueError("refusing to overwrite existing marketplace")
    root.mkdir(exist_ok=True)
    (root / ".anyproof-generated").touch()
    (root / ".claude-plugin").mkdir(exist_ok=True)
    (target / ".claude-plugin").mkdir(parents=True, exist_ok=True)
    shutil.copy2(manifest, target / ".claude-plugin/plugin.json")
    catalog = dict(
        name="anyproof-local",
        owner=dict(name="AnyProof"),
        plugins=[
            dict(
                name="anyproof",
                source="./plugins/anyproof",
                version=json.loads(manifest.read_text())["version"],
                description="Automatic verification on code changes",
            )
        ],
    )
    (root / ".claude-plugin/marketplace.json").write_text(json.dumps(catalog, indent=2))
    hooks = json.loads((base / "hooks/hooks.json").read_text())
    (target / "hooks").mkdir(exist_ok=True)
    python = str(base / ".venv/bin/python")
    main = str(base / "anyproof.py")
    for groups in hooks["hooks"].values():
        for group in groups:
            for h in group["hooks"]:
                h["command"] = shlex.join([python, "-I", main, "hook"])
    (target / "hooks/hooks.json").write_text(json.dumps(hooks, indent=2))
    server = dict(command=python, args=["-I", main, "mcp"])
    (target / ".mcp.json").write_text(
        json.dumps(dict(mcpServers=dict(contracts=server)), indent=2)
    )
    shutil.copytree(base / "skills", target / "skills", dirs_exist_ok=True)
    (target / "ap.sh").write_text(
        "#!/bin/sh\nexec sh " + shlex.quote(str(base / "ap.sh")) + ' "$@"\n'
    )
    return root


if __name__ == "__main__":
    print(stage(Path(__file__).resolve().parent))
