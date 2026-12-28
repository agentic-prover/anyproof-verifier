"""Backend-independent contract ledger. Never imports a parser or solver."""

from functools import wraps
import hashlib
import json
import os
import re
from pathlib import Path
from threading import RLock
from typing import Protocol


# The integer engines share Z3's default native context across projects.
# Keep nested calls on one thread and serialize concurrent verification.
_solver_lock = RLock()


def solver_session(function):
    @wraps(function)
    def guarded(*args, **kwargs):
        with _solver_lock:
            return function(*args, **kwargs)
    return guarded


class Backend(Protocol):
    model: str

    def analyze(self, source: bytes, proposals: dict) -> dict:
        """Return symbol -> {signature, checks: {claim: {status, ...}}}."""
        ...


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def require(test, msg="outside supported subset"):
    if not test:
        raise ValueError(msg)


def python_source(raw):
    """Decode supported Python sources and check compilation without executing them."""
    bom = raw.startswith(b"\xef\xbb\xbf")
    data = raw[3:] if bom else raw
    lines = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n").split(b"\n", 2)
    for line in lines[:2]:
        match = re.match(br"^[ \t\f]*#.*?coding[:=][ \t]*([-_.a-zA-Z0-9]+)", line)
        if match:
            encoding = match[1].lower().replace(b"_", b"-")
            require(encoding in (b"utf-8", b"utf8") or
                    (encoding == b"ascii" and not bom and data.isascii()),
                    "Unsupported Python source encoding. Save as UTF-8 before verification.")
            require(not bom or match[1].lower().replace(b"_", b"-") == b"utf-8",
                    "Conflicting Python encoding and byte order mark")
            break
        if line.strip(b" \t\f") and not line.lstrip(b" \t\f").startswith(b"#"):
            break
    text = data.decode("utf8")
    # Parsing alone accepts module-level returns, duplicate arguments and
    # other programs for which Python cannot construct executable code.
    try:
        compile(text, "<verification input>", "exec", dont_inherit=True, optimize=0)
    except SyntaxError as exc:
        raise ValueError(f"Python compilation failed at line {exc.lineno}: {exc.msg}") from None
    except (OverflowError, RecursionError):
        raise ValueError("Python compilation exceeded interpreter limits") from None
    return text


class Project:
    def __init__(self, root, backends):
        self.root = Path(root).resolve(strict=True)
        self.backends = backends
        self.store = self.root / ".anyproof"
        require(not self.store.is_symlink(), "unsafe ledger path")

    def relative(self, path):
        p = Path(os.path.abspath(self.root / path))
        require(
            p.is_relative_to(self.root) and p.resolve() == p,
            "outside project or symlink",
        )
        return p.relative_to(self.root).as_posix()

    def record(self, name):
        return self.store / (digest(name.encode()) + ".json")

    def read(self, file):
        require(
            not file.is_symlink() and file.is_file() and file.stat().st_size < 4000000,
            "invalid ledger file",
        )
        row = json.loads(file.read_bytes())
        require(
            row["version"] == 1 and file == self.record(self.relative(row["path"])),
            "invalid ledger identity",
        )
        return row

    def paths(self):
        require(not self.store.exists() or self.store.is_dir(), "invalid ledger")
        return [self.read(f)["path"] for f in sorted(self.store.glob("*.json"))]

    @solver_session
    def check(self, path, proposals=None):
        name = self.relative(path)
        p = self.root / name
        file = self.record(name)
        old = self.read(file) if file.exists() or file.is_symlink() else None
        report = dict(
            version=1,
            path=name,
            pinned=bool(old),
            functions={},
            issues=[],
            regressions=[],
        )
        backend = self.backends.get(p.suffix)
        try:
            require(backend is not None, "no adapter for extension")
            require(p.is_file(), "missing source")
            with p.open("rb") as f:
                src = f.read(65537)
            require(len(src) <= 65536, "source over 64 KiB")
            report.update(model=backend.model, sha256=digest(src))
            extra = dict((old or {}).get("proposals", {}))
            for symbol, claim in (proposals or {}).items():
                extra[symbol] = list(dict.fromkeys(extra.get(symbol, []) + [claim]))
            report["proposals"] = extra
            funcs = backend.analyze(src, extra)
            report["functions"] = funcs
            require(funcs, "no supported functions")
            for symbol, claims in extra.items():
                for claim in claims:
                    result = (
                        funcs.get(symbol, {})
                        .get("checks", {})
                        .get("ensure " + claim, {})
                    )
                    if result.get("status") != "proved":
                        report["issues"].append(
                            f"{symbol}: requested claim {claim} {result.get('status', 'unchecked')} {result.get('witness', '')}"
                        )
            if old:
                require(old["model"] == backend.model, "verification model changed")
            for symbol, info in funcs.items():
                if not info.get("checks"):
                    report["issues"].append(symbol + ": unsupported")
                for key, check in info.get("checks", {}).items():
                    if check["status"] == "unknown":
                        report["issues"].append(symbol + ": inconclusive " + key)
                    if check.get("required") and check["status"] == "refuted":
                        report["issues"].append(symbol + ": failed " + key)
            for symbol, prior in (old or {}).get("functions", {}).items():
                now = funcs.get(symbol)
                if not now or now.get("signature") != prior["signature"]:
                    report["issues"].append(symbol + ": missing or changed signature")
                    continue
                for key, claim in prior["checks"].items():
                    if claim["status"] != "proved":
                        continue
                    verdict = now.get("checks", {}).get(key, {})
                    if verdict.get("status") == "refuted":
                        report["regressions"].append(
                            dict(
                                symbol=symbol, claim=key, witness=verdict.get("witness")
                            )
                        )
                    elif verdict.get("status") != "proved":
                        report["issues"].append(symbol + ": unverified " + key)
        except (ValueError, OSError, RecursionError) as e:
            report["issues"].append(str(e)[:160])
        report["status"] = (
            "regression"
            if report["regressions"]
            else "incomplete"
            if report["issues"]
            else "checked"
        )
        return report

    def pin(self, path, proposals=None):
        r = self.check(path, proposals)
        require(not r["pinned"], "baseline exists; refusing to overwrite")
        require(r["status"] == "checked", "cannot pin incomplete analysis")
        for symbol, f in r["functions"].items():
            f["checks"] = {
                k: v for k, v in f["checks"].items() if v["status"] == "proved"
            }
            require(f["checks"], "no proved claim for " + symbol)
        r["pinned"] = True
        data = json.dumps(r, indent=2, sort_keys=True).encode()
        require(len(data) < 4000000, "record too large")
        self.store.mkdir(exist_ok=True)
        file = self.record(r["path"])
        require(
            digest((self.root / r["path"]).read_bytes()) == r["sha256"],
            "source changed during check",
        )
        with file.open("xb") as out:
            out.write(data)
        return r


def summary(r):
    if (r["issues"] == ["expected standalone Python function definitions"]
            and not r["regressions"] and not r["functions"]):
        baseline = ("Pinned baseline could not be verified." if r["pinned"]
                    else "No standalone baseline is pinned.")
        return (f"{r['path']} — standalone integer check incomplete. "
                "This checker only accepts files containing function definitions alone. "
                f"{baseline} Use anyproof status FILE for contract and call checks.")
    lines = [f"{r['path']}: standalone integer check {r['status']} ({'pinned' if r['pinned'] else 'unpinned'})"]
    if r["status"] == "checked":
        lines[0] = (f"{r['path']}: standalone integer analysis completed "
                    f"({'pinned' if r['pinned'] else 'unpinned'}). See contract status for individual rules.")
    for x in r["regressions"]:
        lines.append(f"REGRESSION {x['symbol']}: {x['claim']} at {x['witness']}")
    lines.extend(r["issues"])
    for name, fn in r["functions"].items():
        checks = fn.get("checks", {})
        for key, v in checks.items():
            if v.get("required") and v["status"] == "refuted":
                lines.append(f"{name}: {key} fails at {v.get('witness')}")
        facts = [k for k, v in checks.items() if v["status"] == "proved"]
        if facts:
            lines.append("Integer model for " + name + " proved: " + ", ".join(facts))
    return "\n".join(lines)
