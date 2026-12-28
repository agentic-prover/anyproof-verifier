"""Environment of this installation, for processes an agent starts.

A hook or MCP server is started by Claude Code or Codex with that client's
environment, not with the shell profile in which the compilers and verifiers
were put on PATH. Where they live outside the system directories (a machine
without administrator rights, a toolchain unpacked under a data disk) every
language but Python would be reported as "not analysed: ... is not installed".

The installer records the needed settings once in ``anyproof.env`` beside
``anyproof.py``; every entry point applies it before any tool is looked up.
One setting per line, ``NAME=value``, ``#`` starts a comment, no quoting and
no expansion. ``PATH`` is special: its directories are put in front of the
inherited PATH (those already present are not repeated). Every other name is
set only if the inherited environment does not already set it, so a shell
that exports its own value keeps it.

The file is read only if it is a regular file owned by the current user and
not writable by anyone else: it decides which compilers are run.
"""
import os
import stat
from pathlib import Path

NAME = "anyproof.env"
LIMIT = 65536


def read(base):
    """The settings of the file as an ordered list of (name, value); [] if there is none."""
    path = Path(base) / NAME
    try:
        info = path.lstat()
    except OSError:
        return []
    if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.geteuid() or info.st_mode & 0o022
            or info.st_size > LIMIT):
        return []
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return []
    out = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        name, value = line.split("=", 1)
        name = name.strip()
        if name.replace("_", "a").isalnum() and not name[0].isdigit() and "\0" not in value:
            out.append((name, value.strip()))
    return out


def apply(base, environ=None):
    """Apply the installation's settings to ``environ`` (the process environment by default)."""
    environ = os.environ if environ is None else environ
    for name, value in read(base):
        if name == "PATH":
            have = [d for d in environ.get("PATH", "").split(os.pathsep) if d]
            front = []
            for d in value.split(os.pathsep):
                if d and d not in have and d not in front:
                    front.append(d)
            environ["PATH"] = os.pathsep.join(front + have)
        elif name not in environ:
            environ[name] = value
    return environ
