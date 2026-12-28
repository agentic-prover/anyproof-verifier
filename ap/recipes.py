"""Data-only discovery. Only the explicit CLI runner executes project commands."""

import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from .core import digest, require


def fingerprint(obj):
    return digest(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode())


def hash_file(p):
    require(p.is_file(), "not a regular file: " + str(p))
    import hashlib

    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(131072), b""):
            h.update(b)
    return h.hexdigest()


def template(path, symbol, claim):
    return dict(
        version=1,
        source=path,
        symbol=symbol or "TARGET",
        claim=claim or "INTENDED BEHAVIOUR",
        kind="test",
        harness="RELATIVE_PATH_TO_NATIVE_HARNESS",
        dependencies=[],
        argv=["INSTALLED_TOOL", "{harness}", "{source}"],
        pass_marker="EXACT SUCCESS LINE",
    )


def catalog(db, path=None):
    folder = db.store / "recipes"
    require(not folder.is_symlink(), "symlinked recipes folder")
    for file in sorted(folder.glob("*.json")):
        require(
            not file.is_symlink() and file.is_file() and file.stat().st_size <= 65536,
            "invalid recipe file",
        )
        raw = file.read_bytes()
        r = json.loads(raw)
        require(
            isinstance(r, dict)
            and r.get("version") == 1
            and isinstance(r.get("source"), str),
            "invalid recipe: " + file.name,
        )
        if path is not None and r["source"] != path:
            continue
        require(
            re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,99}", file.stem),
            "invalid recipe name",
        )
        for k in ("symbol", "claim", "source", "kind"):
            require(
                isinstance(r.get(k), str) and r[k].strip(), "missing recipe field: " + k
            )
        require(
            db.relative(r["source"]) == r["source"], "source must be project relative"
        )
        require(r["kind"] in ("test", "verification"), "unsupported evidence kind")
        if r["kind"] == "test":
            marker = r.get("pass_marker")
            require(
                isinstance(marker, str)
                and marker.strip()
                and len(marker.splitlines()) == 1,
                "test requires one exact success line",
            )
        argv = r.get("argv")
        require(
            isinstance(argv, list)
            and argv
            and all(isinstance(a, str) and "\0" not in a for a in argv),
            "argv must be a string array",
        )
        require(re.fullmatch(r"[a-zA-Z0-9_+.\-]+", argv[0]), "use a tool name on PATH")
        deps = r.get("dependencies", [])
        require(
            isinstance(deps, list) and all(isinstance(d, str) for d in deps),
            "invalid dependencies",
        )
        require(
            "{source}" in argv or ("{harness}" in argv and r.get("harness")),
            "include {source} or {harness} in argv",
        )
        require(
            ("{harness}" in argv) == bool(r.get("harness")),
            "harness and placeholder must occur together",
        )
        ids = r.get("clauses", [])
        require(
            isinstance(ids, list) and all(isinstance(i, str) for i in ids),
            "clauses must be contract clause ids",
        )
        yield dict(r, id="recipe:" + file.stem, recipe_sha256=digest(raw))


def executable(name):
    if name == "python-plugin":
        return sys.executable
    bundled = Path(sys.executable).parent / name
    if name == "z3" and bundled.is_file():
        return str(bundled)
    result = shutil.which(name)
    return str(Path(result).absolute()) if result else None


def step(db, r):
    paths = {"{source}": r["source"]}
    if r.get("harness"):
        paths["{harness}"] = r["harness"]
    inputs = {}
    for item in list(paths.values()) + r.get("dependencies", []):
        require(db.relative(item) == item, "inputs must be project-relative")
        inputs[item] = hash_file(db.root / item)
    scope = {}
    if r.get("clauses"):
        from . import contracts
        current, _ = contracts.refresh(db, r["source"], write=False)
        unit = contracts.resolve(current, r["symbol"])
        require(unit and current["sha256"] == inputs[r["source"]],
                "Check target changed. Review the source and contract.")
        expected = contracts.recipe_scope(unit, r["clauses"])
        require(r.get("contract_scope") == expected,
                "Contract scope changed or missing. Review the signature, assumptions and clauses. "
                "Regenerate a generated check or create a newly reviewed check. Keep pinned checks intact.")
        scope["contract_scope"] = expected
        scope["generated"] = r.get("generated") is True
    exe = executable(r["argv"][0])
    args = [str(db.root / paths[x]) if x in paths else x for x in r["argv"][1:]]
    return dict(
        tool=r["id"],
        kind=r["kind"],
        available=bool(exe),
        argv=[exe or r["argv"][0], *args],
        reason="Project verification recipe for this exact source and obligation",
        inputs=inputs,
        recipe_sha256=r["recipe_sha256"],
        pass_marker=r.get("pass_marker"),
        clauses=r.get("clauses", []),
        **scope,
    )


def plan(db, name, symbol, claim, tool, records):
    matching = [
        r
        for r in records
        if (tool in ("auto", r["id"]))
        and (not symbol or r["symbol"] == symbol)
        and (not claim or r["claim"] == claim)
    ]
    require(matching, "No matching recipe for this obligation")
    require(
        len({(r["symbol"], r["claim"]) for r in matching}) == 1,
        "Multiple obligations. Select the exact recipe using tool=recipe:NAME.",
    )
    steps = [step(db, r) for r in matching]
    steps.sort(key=lambda s: s["kind"] != "verification")
    p = dict(
        path=name,
        sha256=steps[0]["inputs"][name],
        symbol=matching[0]["symbol"],
        claim=matching[0]["claim"],
        origin="project recipe",
        steps=steps,
        order=[s["tool"] for s in steps if s["available"]],
        notes=[
            "Review the command and harness. Run through the CLI in a trusted project."
        ],
    )
    p["plan_id"] = fingerprint(p)
    # Keep the existing plan identity stable. Only derive the handoff after
    # hashing the source, dependencies, executable and exact recipe.
    if p["order"]:
        p["cli_args"] = ["auto", p["path"], p["symbol"], "--claim", p["claim"],
                         "--tool", tool, "--expect-plan", p["plan_id"]]
    return p


def execute(db, p, s):
    # Separate outputs avoid holding arbitrary-size verifier logs in memory.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        try:
            proc = subprocess.run(
                s["argv"],
                cwd=db.root,
                stdin=subprocess.DEVNULL,
                stdout=out,
                stderr=err,
                timeout=60,
            )
        except subprocess.TimeoutExpired:
            return dict(tool=s["tool"], status="timeout")

        def tail(f):
            f.seek(max(0, f.tell() - 16000))
            return f.read().decode("utf8", "replace")

        stdout, stderr = tail(out), tail(err)
    status = "review_required"
    if proc.returncode != 0:
        status = "command_failed"
    elif s["kind"] == "test" and s["pass_marker"] in stdout.splitlines():
        from .contracts import verdicts
        outcomes = verdicts(stdout)
        if any(v[0] == "fail" for v in outcomes.values()):
            status = "command_failed"
        elif (not any(v[0] == "review" for v in outcomes.values())
              and (not s.get("generated") or set(outcomes) == set(s["clauses"]))):
            status = "tests_passed"
    return dict(
        tool=s["tool"],
        kind=s["kind"],
        status=status,
        exit_code=proc.returncode,
        stdout=stdout,
        stderr=stderr,
        claim=p["claim"],
    )
