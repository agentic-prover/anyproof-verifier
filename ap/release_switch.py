"""Dispatch CLI, MCP and hook processes through one explicit installation choice."""
import argparse
import functools
import secrets
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

STATE = ".anyproof-release.json"
BASE = Path(__file__).resolve().parents[1]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def private(path, directory=False):
    info = path.lstat()
    valid = stat.S_ISDIR(info.st_mode) if directory else stat.S_ISREG(info.st_mode) and info.st_nlink == 1
    require(valid and info.st_uid == os.geteuid() and not info.st_mode & 0o022,
            f"Expected an owner-controlled {'directory' if directory else 'file'} at {path}")


def snapshot(root):
    """Detect edits to the selected verifier. Never use this as publisher authentication."""
    require(root.is_absolute() and root == root.resolve(strict=True), "Expected a canonical installation path.")
    private(root, True)
    private(root / ".venv", True)
    private(root / "ap", True)
    require(os.access(root / ".venv/bin/python", os.X_OK), "Missing installation Python.")
    return fingerprint(root, check_permissions=True)


def fingerprint(root, check_permissions=False):
    """Bind a resident checker to its code and formal definitions, even before first switch."""
    files = {root / f for f in ("anyproof.py", "codex_hook.py", "ap.sh", "ap/kernel.py")}
    files.update(p for p in (root / "ap").rglob("*") if p.suffix in (".py", ".lean"))
    h = hashlib.sha256()
    for path in sorted(files):
        if check_permissions:
            private(path)
        h.update(os.fsencode(path.relative_to(root)) + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return {"path": str(root), "sha256": h.hexdigest()}


def state(base):
    path = base / ".venv" / STATE
    try:
        path.lstat()
    except FileNotFoundError:
        return None
    private(base / ".venv", True)
    private(path)
    require(path.stat().st_size <= 16384, "Invalid release record size.")
    record = json.loads(path.read_bytes())
    require(isinstance(record, dict) and set(record) in ({"base", "active", "previous"},
                                                        {"base", "active", "previous", "generation"})
            and record["base"] == str(base), "Unrecognized release record.")
    for key in ("active", "previous"):
        ref = record[key]
        require(isinstance(ref, dict) and set(ref) == {"path", "sha256"}
                and isinstance(ref["path"], str) and Path(ref["path"]).is_absolute()
                and isinstance(ref["sha256"], str) and len(ref["sha256"]) == 64,
                "Malformed release reference.")
    return record


def validate(ref, base):
    root = Path(ref["path"])
    require(snapshot(root) == ref, "Selected verifier changed. Check the installation or run anyproof release rollback.")
    require(root == base or state(root) is None, "Nested release switches are unsupported.")
    return root


def health(root):
    """Only invoked on the trusted installation explicitly selected by the operator."""
    check = subprocess.run([str(root / ".venv/bin/python"), "-I", "-X", "anyproof_probe", str(root / "anyproof.py"),
                            "doctor", "--proof", "--json"], cwd=root, stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=120, check=True)
    report = json.loads(check.stdout)
    require(report.get("lean") == str(root / ".venv/anyproof-lean/bin/lean"),
            "Health check reached a different installation.")
    result = report["proof_check"]
    require(result.get("status") == "passed" and result.get("correct_claim") == "kernel_checked"
            and result.get("wrong_claim") == "proof_withheld", "Candidate failed the proof self-test.")


def select(base, destination=None):
    """Switch or roll back under a directory lock. Never write to a project or client profile."""
    import fcntl
    directory = base / ".venv"
    private(directory, True)
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError("AnyProof is busy. Finish running checks or close older clients and retry.") from exc
        old = state(base)
        current = old["active"] if old else snapshot(base)
        if destination is None:
            require(old is not None, "No previous release to restore.")
            target = old["previous"]
        else:
            require(destination.is_absolute(), "Supply an absolute trusted installation directory.")
            target = snapshot(destination.resolve(strict=True))
        require(target["path"] != current["path"], "That release is already selected.")
        root = validate(target, base)
        # A cached plugin retains its own hook declarations and instructions.
        skills = {p.relative_to(root) for p in (root / "skills").rglob("*") if p.is_file()}
        require(skills == {p.relative_to(base) for p in (base / "skills").rglob("*") if p.is_file()},
                "Client skills changed. Use a separate setup.")
        for sub in ("hooks/hooks.json", ".mcp.json", *sorted(skills)):
            require((root / sub).read_bytes() == (base / sub).read_bytes(),
                    f"Client integration changed in {sub}. Use a separate setup.")
        health(root)
        validate(target, base)
        require(state(base) == old, "Release selection changed during checking.")
        record = dict(base=str(base), active=target, previous=current, generation=secrets.token_hex(16))
        with tempfile.NamedTemporaryFile(dir=directory, delete=False) as temp:
            path = Path(temp.name)
            try:
                temp.write(json.dumps(record).encode())
                temp.flush()
                os.fsync(temp.fileno())
                os.replace(path, directory / STATE)
            finally:
                path.unlink(missing_ok=True)
        return record
    finally:
        os.close(fd)


def manage(base, args):
    parser = argparse.ArgumentParser(prog="anyproof release")
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("status")
    actions.add_parser("switch").add_argument("directory", type=Path, help="Trusted installed release")
    actions.add_parser("rollback")
    options = parser.parse_args(args)
    if options.action == "status":
        record = state(base)
        if record:
            validate(record["active"], base)
        else:
            record = dict(base=str(base), active=snapshot(base), previous=None)
    else:
        record = select(base, getattr(options, "directory", None))
        print("Restart connected clients to load this selection.", file=sys.stderr)
    print(json.dumps(record, indent=2))
    return 0


def dispatch(entry, lease=None):
    """Select before importing the verifier. Already running processes keep their own root."""
    try:
        args = sys.argv[1:]
        if entry == "anyproof.py" and args[:1] == ["release"]:
            raise SystemExit(manage(BASE, args[1:]))
        if (entry == "anyproof.py" and args == ["doctor", "--proof", "--json"]
                and "anyproof_probe" in sys._xoptions):
            return
        record = state(BASE)
        if not record:
            return
        root = validate(record["active"], BASE)
        if root == BASE:
            return
        if entry == "anyproof.py" and args[:1] == ["setup"]:
            raise ValueError("Restore the original installation before changing client setup.")
        if entry == "codex_hook.py" and args == ["--config"]:
            return
        require("anyproof_dispatch" not in sys._xoptions, "Recursive release switch refused.")
        python = str(root / ".venv/bin/python")
        options = ["-X", "anyproof_dispatch"]
        if lease is not None:
            # A pre-protocol target retains this shared lock until process exit.
            options += ["-X", "anyproof_lease=" + json.dumps([str(BASE), lease])]
            os.set_inheritable(lease, True)
        os.execv(python, [python, "-I", *options, str(root / entry), *args])
    except (ValueError, OSError, KeyError, TypeError, AttributeError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"AnyProof release selection failed. {exc}", file=sys.stderr)
        raise SystemExit(2)


# A resident MCP server pins a selection, not a permanent lock. Every
# request holds a shared lease from validation through its final write.
_SESSION = None


def shared(base):
    import fcntl
    fd = os.open(base / ".venv", os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BaseException:
        os.close(fd)
        raise
    return fd


def startup(entry):
    """Acquire before dispatch so even an exec into a previous release is covered."""
    global _SESSION
    args = sys.argv[1:]
    if entry == "anyproof.py" and (args[:1] == ["release"] or
            (args == ["doctor", "--proof", "--json"] and "anyproof_probe" in sys._xoptions)):
        return dispatch(entry)
    base = BASE
    fd = None
    try:
        inherited = sys._xoptions.get("anyproof_lease")
        if inherited is not None:
            path, candidate = json.loads(inherited)
            base = Path(path)
            require(base.is_absolute() and type(candidate) is int and candidate > 2 and
                    os.path.samestat(os.fstat(candidate), (base / ".venv").stat()),
                    "Invalid release lease.")
            fd = candidate
            os.set_inheritable(fd, False)
        elif (base / ".venv").is_dir():
            fd = shared(base)
        dispatch(entry, fd)
        if entry == "anyproof.py" and args[:1] == ["mcp"]:
            pinned = state(base)
            active = validate(pinned["active"], base) if pinned else base
            require(active == BASE, "Release changed at startup. Restart the client.")
            _SESSION = (base, pinned, None if pinned else fingerprint(base))
        else:
            # One-shot CLI and hook commands retain the descriptor until exit.
            fd = None
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        raise SystemExit(f"AnyProof release unavailable. Restart the client after switching. {exc}") from exc
    finally:
        if fd is not None:
            os.close(fd)


def guarded(fn):
    """Preserve the annotated MCP schema and reject stale calls before entering a tool."""
    @functools.wraps(fn)
    def call(*args, **kwargs):
        if _SESSION is None:
            return fn(*args, **kwargs)
        base, pinned, initial = _SESSION
        fd = None
        try:
            try:
                if (base / ".venv").is_dir():
                    fd = shared(base)
                current = state(base)
                require(current == pinned, "Release selection changed.")
                if current:
                    require(validate(current["active"], base) == BASE, "Wrong release.")
                else:
                    require(fingerprint(base) == initial, "Initial installation changed.")
            except (OSError, ValueError, TypeError, RuntimeError) as exc:
                raise RuntimeError("AnyProof release changed or is busy. Restart the client before retrying.") from exc
            return fn(*args, **kwargs)
        finally:
            if fd is not None:
                os.close(fd)
    return call
