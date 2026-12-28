#!/bin/sh
set -eu
cd "$(dirname "$0")"
.venv/bin/python -I - "$@" <<'PY'
import argparse
import fcntl
import os
from pathlib import Path
import shlex
import stat
import tempfile

parser = argparse.ArgumentParser(description="Manage only the AnyProof command in ~/.local/bin.")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--switch-from", type=Path, metavar="OLD_INSTALL")
mode.add_argument("--remove", action="store_true")
args = parser.parse_args()
base = Path.cwd()
old = args.switch_from
if old is not None and not old.is_absolute():
    parser.error("Use an absolute previous installation path.")
target = Path.home() / ".local/bin/anyproof"

def launcher(root):
    return ("#!/bin/sh\nexec sh " + shlex.quote(str(root / "ap.sh")) + ' "$@"\n').encode()

def refuse():
    raise SystemExit(f"Existing command left untouched: {target}")

if not args.remove:
    if not (base / "ap.sh").is_file() or not (base / "anyproof.py").is_file():
        parser.error("Incomplete AnyProof installation.")
    target.parent.mkdir(parents=True, exist_ok=True)
elif not target.parent.is_dir():
    raise SystemExit("No launcher directory found.")

# Serialize cooperating installers without leaving a lock file behind.
directory = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
try:
    fcntl.flock(directory, fcntl.LOCK_EX)
    try:
        info = target.lstat()
    except FileNotFoundError:
        info = None
    if info is None:
        if old is not None or args.remove:
            raise SystemExit("Expected launcher missing. No change made.")
    else:
        expected = launcher(old.resolve() if old else base)
        if (not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or
                info.st_uid != os.geteuid() or info.st_size != len(expected) or
                target.read_bytes() != expected):
            refuse()
    if args.remove:
        target.unlink()
        print(f"Removed only {target}")
    else:
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as out:
            temp = Path(out.name)
            try:
                out.write(launcher(base))
                out.flush()
                os.fchmod(out.fileno(), 0o755)
                os.fsync(out.fileno())
                if info is None:
                    os.link(temp, target)
                else:
                    if (target.lstat().st_ino, target.lstat().st_mtime_ns) != (info.st_ino, info.st_mtime_ns) or target.read_bytes() != expected:
                        refuse()
                    os.replace(temp, target)
            finally:
                temp.unlink(missing_ok=True)
        print(f"Ready. Try {target} demo")
finally:
    os.close(directory)
PY
