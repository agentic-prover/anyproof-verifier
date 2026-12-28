"""Deterministic capability selection. Each attempt checks the same obligation."""

import tempfile
from pathlib import Path

from . import generate, native
from .core import python_source, Project, digest, require


def supports(path):
    return Path(path).suffix in {suffix for suffix, _ in native.TOOLS.values()}


def snapshot(db, path):
    name = db.relative(path)
    file = db.root / name
    require(file.is_file(), "missing source")
    with file.open("rb") as f:
        buf = f.read(65537)
    require(len(buf) <= 65536, "source over 64 KiB")
    return file, buf


def plan(db, path, symbol="", claim="", tool="auto"):
    file, buf = snapshot(db, path)
    ext = file.suffix
    name = db.relative(file)
    src = python_source(buf) if ext == ".py" else buf.decode("utf8")
    targets = (
        generate.py_targets(src) if ext == ".py" else generate.native_targets(src, ext)
    )
    matches = [t for t in targets if not symbol or t[0] == symbol]
    require(
        len(matches) == 1,
        "Specify a unique standalone symbol. Existing annotations or complex declarations require native mode.",
    )
    target = matches[0]
    symbol, args, _ = target
    require(
        1 <= len(args) <= 3 and len(args) == len(set(args)),
        "requires 1-3 distinct int parameters",
    )
    contract = claim or generate.DEFAULTS.get((symbol.lower(), len(args)))
    require(
        contract,
        "Supply an intended claim over result and arg0, arg1, arg2 from the task or caller.",
    )
    tree = generate.validate(contract, len(args))
    steps = []
    notes = []
    if ext in db.backends:
        # Capability probe on precisely the bytes used to construct the harness.
        try:
            info = db.backends[ext].analyze(buf, {}).get(symbol, {})
        except (ValueError, RecursionError):
            info = {}
        if info.get("checks") and info.get("signature") == args:
            steps.append(
                dict(
                    tool="z3",
                    reason="Supported pure integer expression; check universally under "
                    + db.backends[ext].model,
                    available=True,
                )
            )
        else:
            notes.append("Z3 translator does not cover this function or module.")
    backend = next(k for k, (suffix, _) in native.TOOLS.items() if suffix == ext)
    try:
        code = generate.harness(src, ext, target, tree)
        reason = {
            "crosshair": "Symbolically search the generated PEP 316 wrapper for counterexamples.",
            "frama-c": "Check an ACSL postcondition with WP and runtime error obligations.",
            "openjml": "Check a JML postcondition with ESC.",
        }[backend]
        steps.append(
            dict(
                tool=backend,
                available=bool(native.find(backend)),
                reason=reason,
                harness=code,
            )
        )
    except ValueError as exc:
        notes.append(str(exc))
    choices = [
        s["tool"] for s in steps if s["available"] and tool in ("auto", s["tool"])
    ]
    if not choices:
        notes.append(
            "No matching installed tool. Inspect unavailable steps or use a project recipe."
        )
    return dict(
        path=name,
        sha256=digest(buf),
        symbol=symbol,
        arguments=args,
        claim=contract,
        origin="proposed" if claim else "name heuristic; confirm intent",
        steps=steps,
        order=choices,
        notes=notes,
    )


def attempt(db, p, step):
    tool = step["tool"]
    if tool == "z3":
        r = db.check(p["path"], {p["symbol"]: p["claim"]})
        require(r.get("sha256") == p["sha256"], "stale plan")
        checks = r["functions"].get(p["symbol"], {}).get("checks", {})
        key = "ensure " + p["claim"]
        safety = checks.get("no signed overflow")
        if safety and safety["status"] != "proved":
            key = "no signed overflow"
        evidence = checks.get(key, {"status": "unknown"})
        return dict(
            tool=tool,
            status=evidence["status"],
            obligation=key,
            model=r.get("model"),
            evidence=evidence,
            safety=safety,
            regressions=r["regressions"],
            issues=r["issues"],
        )
    with tempfile.TemporaryDirectory(prefix="plverify") as tmp:
        filename = "ap_generated.py" if tool == "crosshair" else Path(p["path"]).name
        (Path(tmp) / filename).write_text(step["harness"], encoding="utf8")
        result = native.execute(Project(tmp, {}), tool, filename)
        result.pop("command", None)
        result["harness_sha256"] = result.pop("sha256")
        result.pop("path")
        return result
