#!/bin/sh
# Connect this AnyProof folder to Claude Code and/or Codex on Linux.
#
#   sh install-linux.sh claude            Claude Code only
#   sh install-linux.sh codex             Codex only
#   sh install-linux.sh claude codex      both
#
# Options: --yes          do not ask (for scripts; the list of files is still printed)
#          --allow-check  Codex: let the 'check' tool run without a prompt, which a headless
#                         'codex exec' needs. 'check' runs the functions of the project.
#          --env-only     only write anyproof.env (no agent is touched)
#
# Run it from the shell in which the compilers work (clang++, javac, rustc, go, node ...):
# their directories are recorded in anyproof.env, because an agent starts hooks with its own
# environment, not with your shell profile. Run it again after installing another compiler.
#
# The agent's configuration folder is the one the agent itself would use:
# $CLAUDE_CONFIG_DIR or ~/.claude, and $CODEX_HOME or ~/.codex. Nothing is changed before
# the files are listed and you answer y.
set -eu
base=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cd "$base"

claude=no codex=no yes=no allow_check=no env_only=no
for arg in "$@"; do
    case "$arg" in
        claude) claude=yes ;;
        codex) codex=yes ;;
        --yes) yes=yes ;;
        --allow-check) allow_check=yes ;;
        --env-only) env_only=yes ;;
        *) sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2 ;;
    esac
done
if [ "$claude$codex$env_only" = nonono ]; then
    sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2
fi
[ "$(uname -s)" = Linux ] || { echo "This script is for Linux. On macOS run sh setup.sh." >&2; exit 2; }
py="$base/.venv/bin/python"
[ -x "$py" ] || { echo "No Python environment here yet. Run: sh install.sh --quick" >&2; exit 1; }
[ -f "$base/anyproof.py" ] && [ -f "$base/ap/localenv.py" ] || { echo "Incomplete AnyProof folder: $base" >&2; exit 1; }

if [ -n "$(find "$base" -maxdepth 0 -perm /022)" ] || [ -n "$(find "$base/ap" -maxdepth 0 -perm /022)" ]; then
    echo "Note: this folder is writable by its group or by others (the usual Linux umask 002 makes it so)."
    echo "      Checks and hooks work, but 'anyproof release ...' refuses such a folder. To use it:"
    echo "      chmod -R go-w '$base'"
fi

confirm() {
    [ "$yes" = yes ] && return 0
    printf '%s [y/N] ' "$1"
    read -r answer || answer=
    case "$answer" in y|Y|yes|YES) return 0 ;; *) return 1 ;; esac
}

# ---- 1. anyproof.env: where the compilers are (a file of this folder, not of an agent)
new_env=$(mktemp)
trap 'rm -f "$new_env"' EXIT
{
    echo "# Written by install-linux.sh. Directories of compilers and verifiers that agents'"
    echo "# hooks would not find on their own PATH. Run the script again to refresh."
    dirs=
    for tool in clang++ clang gcc javac java rustc cargo go node npx tsc cbmc jbmc kani frama-c \
                dotnet scala scalac kotlinc swiftc ruby dafny z3 esbmc klee; do
        hit=$(command -v "$tool" 2>/dev/null) || continue
        case "$hit" in /*) ;; *) continue ;; esac
        d=$(dirname "$hit")
        case "$d" in /usr/bin|/bin|/usr/local/bin|/usr/sbin|/sbin|"$base/.venv/bin") continue ;; esac
        case ":$dirs:" in *":$d:"*) ;; *) dirs=${dirs:+$dirs:}$d ;; esac
    done
    [ -z "$dirs" ] || echo "PATH=$dirs"
    for name in JAVA_HOME GOPATH GOCACHE GOROOT CARGO_HOME RUSTUP_HOME ANYPROOF_TOOLS TMPDIR; do
        eval "value=\${$name:-}"
        [ -z "$value" ] || echo "$name=$value"
    done
} > "$new_env"
echo "1. Compiler locations for hooks: $base/anyproof.env"
sed 's/^/     /' "$new_env"
if [ -f anyproof.env ] && cmp -s "$new_env" anyproof.env; then
    echo "   unchanged."
elif confirm "   Write this file?"; then
    (umask 022; cat "$new_env" > anyproof.env.tmp && mv anyproof.env.tmp anyproof.env)
else
    echo "   not written."
fi
[ "$env_only" = yes ] && exit 0

status=0

# ---- 2. Claude Code: the plug-in from a marketplace staged inside this folder
if [ "$claude" = yes ]; then
    dir=${CLAUDE_CONFIG_DIR:-$HOME/.claude}
    echo
    echo "2. Claude Code ($(command -v claude || echo 'not on PATH')), configuration folder $dir"
    if ! command -v claude >/dev/null; then
        echo "   Claude Code is not on PATH. Install it and run this script again."; status=1
    else
        echo "   Files that will be created or changed:"
        echo "     $base/local-marketplace/                 (generated plug-in: hooks, MCP server, skill)"
        echo "     $dir/settings.json                       (adds extraKnownMarketplaces.anyproof-local and"
        echo "                                               enabledPlugins[\"anyproof@anyproof-local\"])"
        echo "     $dir/plugins/known_marketplaces.json     (adds anyproof-local)"
        echo "     $dir/plugins/installed_plugins.json      (adds anyproof@anyproof-local)"
        echo "     $dir/plugins/cache/anyproof-local/       (copy of the generated plug-in)"
        echo "   No permission rule is added: Claude Code will ask before it runs an AnyProof tool."
        echo "   The hooks run $py -I $base/anyproof.py hook"
        echo "   at session start, on each prompt, after each tool call and at the end of a turn."
        if confirm "   Change these files?"; then
            "$py" -I enable.py >/dev/null
            if claude plugin marketplace list 2>/dev/null | grep -q anyproof-local; then
                claude plugin marketplace update anyproof-local
            else
                claude plugin marketplace add "$base/local-marketplace"
            fi
            if claude plugin list --json 2>/dev/null | grep -q '"anyproof@anyproof-local"'; then
                claude plugin update anyproof@anyproof-local --scope user || true
            else
                claude plugin install anyproof@anyproof-local --scope user
            fi
            "$py" -I - "$base" <<'PY' || status=1
import json, subprocess, sys
from pathlib import Path
base = Path(sys.argv[1]); sys.path.insert(0, str(base))
from ap.setup import check_claude
listing = subprocess.run(["claude", "plugin", "list", "--json"], capture_output=True, text=True, timeout=60).stdout
try:
    check_claude(base, json.loads(listing))
    print("   Claude Code: plug-in installed and bound to", base)
except (ValueError, OSError, KeyError) as exc:
    print("   Claude Code: installed plug-in does not match this folder:", exc); sys.exit(1)
PY
            echo "   Start a new claude session. To remove: claude plugin uninstall anyproof@anyproof-local --scope user"
            echo "   and claude plugin marketplace remove anyproof-local"
        else
            echo "   Claude Code left unchanged."
        fi
    fi
fi

# ---- 3. Codex: an MCP server in config.toml and four hook handlers in hooks.json
if [ "$codex" = yes ]; then
    dir=${CODEX_HOME:-$HOME/.codex}
    echo
    echo "3. Codex ($(command -v codex || echo 'not on PATH')), configuration folder $dir"
    if ! command -v codex >/dev/null; then
        echo "   Codex is not on PATH. Install it and run this script again."; status=1
    else
        echo "   Files that will be created or changed:"
        echo "     $dir/config.toml   (codex mcp add: a table [mcp_servers.anyproof] that starts"
        echo "                         $py -I $base/anyproof.py mcp)"
        [ "$allow_check" = no ] ||
        echo "                        (--allow-check: a table [mcp_servers.anyproof.tools.check] with"
        [ "$allow_check" = no ] ||
        echo "                         approval_mode = \"approve\"; copy kept as config.toml.before-anyproof-check)"
        echo "     $dir/hooks.json    (adds one handler each to SessionStart, UserPromptSubmit, PostToolUse, Stop:"
        echo "                         $py -I $base/codex_hook.py"
        echo "                         other handlers are kept; copy kept as hooks.before-anyproof.json)"
        echo "   Any codex command may also refresh the login token in $dir/auth.json, as usual."
        if confirm "   Change these files?"; then
            mkdir -p "$dir"
            "$py" -I - "$base" "$dir" "$allow_check" <<'PY' || status=1
import json, subprocess, sys
from pathlib import Path
base, home, allow = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3] == "yes"
sys.path.insert(0, str(base))
from ap.setup import configure_codex

def call(*cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if r.returncode:
        raise ValueError((r.stderr or r.stdout or "command failed")[:300])
    return r.stdout

try:
    python, args = str(base / ".venv/bin/python"), ["-I", str(base / "anyproof.py"), "mcp"]
    old = next((s for s in json.loads(call("codex", "mcp", "list", "--json")) if s["name"] == "anyproof"), None)
    if old:
        if not (old.get("enabled") and old["transport"].get("command") == python and old["transport"].get("args") == args):
            raise ValueError("an MCP server named anyproof exists and points elsewhere or is disabled; "
                             "review 'codex mcp get anyproof' (nothing was changed)")
    else:
        configure_codex(base, home, inspect_only=True)        # refuse before the first change if hooks conflict
        call("codex", "mcp", "add", "anyproof", "--", python, *args)
    added = configure_codex(base, home)
    print("   Codex: MCP server", "kept" if old else "added", "· hooks", "added: " + ", ".join(added) if added else "already present")
    if allow:
        import tomllib
        path = home / "config.toml"
        text = path.read_text(encoding="utf-8")
        tools = tomllib.loads(text).get("mcp_servers", {}).get("anyproof", {}).get("tools", {})
        mode = tools.get("check", {}).get("approval_mode")
        if mode is None:
            backup = home / "config.toml.before-anyproof-check"
            if not backup.exists():
                backup.write_text(text, encoding="utf-8"); backup.chmod(0o600)
            new = text.rstrip() + '\n\n[mcp_servers.anyproof.tools.check]\napproval_mode = "approve"\n'
            tomllib.loads(new)
            path.write_text(new, encoding="utf-8")
            print("   Codex: 'check' may run without a prompt")
        else:
            print("   Codex: existing approval setting for 'check' kept:", mode)
except (ValueError, OSError, KeyError, TypeError) as exc:
    print("   Codex setup incomplete:", str(exc)[:300]); sys.exit(1)
PY
            echo "   Codex runs a new hook only after you accepted it: start codex once and review /hooks."
            echo "   A headless run needs: codex exec --dangerously-bypass-hook-trust ... (and --allow-check here"
            echo "   if the agent should call the check tool itself)."
            echo "   To remove: codex mcp remove anyproof, and delete the codex_hook.py handlers from $dir/hooks.json"
        else
            echo "   Codex left unchanged."
        fi
    fi
fi
exit $status
