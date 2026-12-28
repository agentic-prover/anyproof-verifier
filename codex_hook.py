"""Run with hook JSON on stdin, or print a user-reviewable configuration."""
import json
import shlex
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
if __name__ == "__main__":
    from ap.release_switch import startup
    startup("codex_hook.py")
    from ap import localenv
    localenv.apply(BASE)                                # compilers outside the client's PATH (anyproof.env)

from anyproof import automatic, project

EVENTS = ("SessionStart", "UserPromptSubmit", "PostToolUse", "Stop")


def main():
    if sys.argv[1:] == ["--config"]:
        cmd = shlex.join([str(BASE / ".venv/bin/python"), "-I", str(BASE / "codex_hook.py")])
        handler = dict(type="command", command=cmd, timeout=45)
        print(json.dumps({"hooks": {e: [{"hooks": [handler]}] for e in EVENTS}}, indent=2))
        return
    event = json.load(sys.stdin)
    cwd = Path(event["cwd"]).resolve()
    if cwd in (Path.home(), Path("/")) or not cwd.is_dir():
        return
    event["session_id"] = "codex-" + event["session_id"]
    kind = event["hook_event_name"]
    if kind == "PostToolUse":
        event["tool_name"] = "Bash"
    import os
    if os.environ.get("ANYPROOF_HOOK", "engine") == "contracts":      # the earlier contract-store workflow
        automatic.WORKFLOW = automatic.WORKFLOW.replace(
            "Follow the anyproof:verify workflow", "Use the AnyProof MCP tools"
        ).replace("plugin ap.sh", shlex.quote(str(BASE / "ap.sh")))
        result = automatic.handle(project(cwd), event)
    else:
        from ap.engine import agent     # the same single method as the Claude Code hook
        result = agent.handle(project(cwd), event)
    if result and (kind != "Stop" or result.get("decision") == "block"):
        print(json.dumps(result))


if __name__ == "__main__":
    main()
