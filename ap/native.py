"""Explicit CLI integration for trusted projects. Hooks do not run project code."""

import hashlib
import importlib.util
import os
from pathlib import Path
import tempfile
import time
import xml.etree.ElementTree as ET
import json
import shutil
import subprocess
import sys

from .core import digest, require

TOOLS = {
    "crosshair": (
        ".py",
        [
            sys.executable,
            "-I",
            "-m",
            "crosshair",
            "check",
            "--report_all",
            "--per_condition_timeout",
            "3",
        ],
    ),
    "frama-c": (".c", ["frama-c", "-wp", "-wp-rte"]),
    "openjml": (".java", ["openjml", "--esc", "--progress"]),
}


def find(tool):
    if tool == "crosshair":
        return sys.executable if importlib.util.find_spec("crosshair") else None
    return shutil.which(TOOLS[tool][1][0])


def inventory():
    return {k: find(k) or "unavailable" for k in TOOLS}


def python_snapshot(db):
    """Fingerprint local Python and common test configuration without following links."""
    from .automatic import EXCLUDE
    h = hashlib.sha256()
    budget, entries = 64 << 20, 30000
    def fail(exc):
        raise exc
    for directory, dirs, files in os.walk(db.root, onerror=fail):
        entries -= len(dirs) + len(files)
        require(entries >= 0, "Python input inventory too large")
        dirs[:] = sorted(set(dirs) - EXCLUDE)
        base = Path(directory)
        require(not any((base / d).is_symlink() for d in dirs), "Linked directory in Python inputs")
        for name in sorted(files):
            if not (name.endswith((".py", ".pyi", ".pyx", ".pth", ".lock"))
                    or name in {"pytest.ini", ".pytest.ini", "pyproject.toml", "setup.cfg", "tox.ini",
                                "requirements.txt", "pytest.toml", ".pytest.toml"}):
                continue
            path = base / name
            require(not path.is_symlink() and path.is_file(), "Unsupported Python input")
            require(path.stat().st_size <= budget, "Python inputs exceed 64 MiB")
            with path.open("rb") as f:
                raw = f.read(budget + 1)
            budget -= len(raw)
            require(budget >= 0, "Python inputs exceed 64 MiB")
            h.update(os.fsencode(path.relative_to(db.root)) + b"\0" + hashlib.sha256(raw).digest())
    return h.hexdigest()


def pytest_counts(report, name):
    """Accept only complete, internally consistent xunit1 results for the requested file."""
    require(not report.is_symlink() and report.is_file() and report.stat().st_size <= 4000000,
            "Missing or oversized pytest report")
    raw = report.read_bytes()
    require(b"<!" not in raw and b"\0" not in raw, "Unsupported XML declaration")
    root = ET.fromstring(raw)
    require(root.tag == "testsuites" and len(root) == 1 and root[0].tag == "testsuite",
            "Expected one pytest suite")
    suite = root[0]
    cases = suite.findall("testcase")
    counts = dict(passed=0, failed=0, errors=0, skipped=0)
    require(len(cases) == int(suite.attrib["tests"]), "Incomplete pytest report")
    for case in cases:
        require(case.get("file") == name and case.get("name"), "Unexpected pytest case source")
        outcomes = [n.tag for n in case if n.tag != "properties"]
        require(len(outcomes) <= 1, "Ambiguous pytest result")
        key = {"failure":"failed", "error":"errors", "skipped":"skipped"}[outcomes[0]] if outcomes else "passed"
        counts[key] += 1
    for key, attr in (("failed","failures"), ("errors","errors"), ("skipped","skipped")):
        require(counts[key] == int(suite.attrib[attr]), "Inconsistent pytest counts")
    return counts


def run_pytest(db, path):
    """Explicit CLI only. Keep case outcomes separate from all contract clauses."""
    from . import automatic, contracts
    name = db.relative(path)
    source = db.root / name
    require(source.is_file() and name.endswith(".py") and contracts.role(name) == "test",
            "Choose a Python test file")
    python = shutil.which("python") or shutil.which("python3")
    require(python, "Activate the project Python environment containing pytest")
    before = python_snapshot(db)
    record = dict(path=name, tool="pytest", started=time.time_ns(), inputs=before,
                  sha256=digest(source.read_bytes()), status="error")
    cache = automatic.cache(db)
    target = cache / ("pytest-" + digest(os.fsencode(name)) + ".json")
    with automatic.lock(cache):
        automatic.save(target, record)
    output = {}
    with tempfile.TemporaryDirectory(prefix="anyproof-pytest-") as folder:
        xml = Path(folder)/"results.xml"
        # A private bytecode cache avoids same-size edits reusing old Python bytecode.
        argv = [python, "-B", "-X", "pycache_prefix=" + folder, "-m", "pytest", "-q",
                "-p", "no:cacheprovider", "--rootdir=" + str(db.root), "-o", "addopts=",
                "-o", "junit_family=xunit1", "--junitxml=" + str(xml), "--", name]
        try:
            proc = subprocess.run(argv, cwd=db.root, stdin=subprocess.DEVNULL, capture_output=True,
                                  timeout=60, env=dict(os.environ, PYTEST_ADDOPTS="", PYTHONOPTIMIZE=""))
            output.update(exit_code=proc.returncode, stdout=proc.stdout[-16000:].decode("utf8","replace"),
                          stderr=proc.stderr[-4000:].decode("utf8","replace"))
            if proc.returncode == 5:
                record["status"] = "no_tests"
            elif proc.returncode in (0, 1):
                counts = pytest_counts(xml, name)
                record["counts"] = counts
                if counts["failed"] or counts["errors"]:
                    record["status"] = "tests_failed"
                elif proc.returncode == 0:
                    record["status"] = ("incomplete" if counts["skipped"] else
                                        "tests_passed" if counts["passed"] else "no_tests")
        except subprocess.TimeoutExpired:
            record["status"] = "timeout"
        except (ET.ParseError, KeyError, OSError, ValueError) as exc:
            output["issue"] = str(exc)[:250]
    try:
        if python_snapshot(db) != before or digest(source.read_bytes()) != record["sha256"]:
            record["status"] = "source_changed"
    except (OSError, ValueError):
        record["status"] = "source_changed"
    with automatic.lock(cache):
        if automatic.load(target, {}).get("started") == record["started"]:
            automatic.save(target, record)
        else:
            record["status"] = "superseded"
    return dict(record, **output)


def pytest_history(db):
    """Read local history once per review. Never run pytest or trust old input hashes."""
    from . import automatic
    paths = list(automatic.cache(db).glob("pytest-*.json"))
    if not paths:
        return {}
    try:
        current = python_snapshot(db)
    except (OSError, ValueError):
        current = None
    results = {}
    for f in paths:
        try:
            if f.is_symlink() or f.stat().st_size > 16384:
                continue
            r = automatic.load(f, {})
            name = db.relative(r["path"])
            require(f.name == "pytest-" + digest(os.fsencode(name)) + ".json", "Wrong test file")
            status = r["status"]
            counts = r.get("counts", {})
            if not current or current != r["inputs"] or digest((db.root/name).read_bytes()) != r["sha256"]:
                status, counts = "stale", {}
            if status == "tests_passed":
                require(type(counts.get("passed")) is int and counts["passed"] > 0
                        and counts.get("failed") == counts.get("errors") == counts.get("skipped") == 0,
                        "Invalid test counts")
            require(status in {"tests_passed", "tests_failed", "incomplete", "no_tests", "stale",
                               "source_changed", "timeout", "error"}, "Unknown test status")
            if status not in {"tests_passed", "tests_failed", "incomplete"}:
                counts = {}
            stamp = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(r["started"] / 1e9))
            detail = ", ".join(f"{counts[k]} {k}" for k in ("passed","failed","errors","skipped") if counts.get(k))
            summary = status.replace("_", " ") + (f" ({detail})" if detail else "")
            message = f"Last pytest run for this file ({stamp}): {summary}. "
            message += ("Rerun after input changes." if status == "stale" else "Contract claims are assessed separately.")
            results[name] = dict(status=status, counts=counts, started=r["started"], message=message)
        except (OSError, ValueError, TypeError, KeyError, AttributeError, OverflowError):
            continue
    return results


def execute(db, tool, path, custom=None):
    relative = db.relative(path)
    p = db.root / relative
    require(p.is_file(), "missing source")
    if tool == "pytest":
        require(not custom, "pytest takes one test file")
        return run_pytest(db, path)
    if tool == "auto":
        tool = next((t for t, (suffix, _) in TOOLS.items() if p.suffix == suffix), None)
        require(tool, "no native adapter; specify custom -- COMMAND ... {file}")
    if tool == "custom":
        require(custom and "{file}" in custom, "include a literal {file} argument")
        argv = [str(p) if part == "{file}" else part for part in custom]
    else:
        require(not custom and tool in TOOLS, "invalid native tool or extra parameters")
        suffix, cmd = TOOLS[tool]
        require(p.suffix == suffix, "wrong file type")
        require(find(tool), tool + " unavailable")
        argv = [find(tool), *cmd[1:], str(p)]
    result = dict(
        tool=tool,
        path=relative,
        sha256=digest(p.read_bytes()),
        command=argv,
        status="error",
    )
    try:
        proc = subprocess.run(
            argv,
            cwd=db.root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=60,
            encoding="utf8",
            errors="replace",
        )
    except subprocess.TimeoutExpired:
        return dict(result, status="timeout")
    result.update(
        exit_code=proc.returncode,
        stdout=proc.stdout[-16000:],
        stderr=proc.stderr[-4000:],
    )
    if not p.is_file() or digest(p.read_bytes()) != result["sha256"]:
        result["status"] = "source_changed"
    elif tool == "crosshair":
        if proc.returncode == 1:
            result["status"] = "finding"
        elif proc.returncode == 0:
            result["status"] = (
                "no_counterexample_reported"
                if proc.stdout.strip()
                else "no_checks_reported"
            )
    elif proc.returncode == 0:
        result["status"] = "review_required"
    return result


def cli(db, argv):
    require(
        len(argv) >= 2,
        "native auto|pytest|crosshair|frama-c|openjml FILE or native custom FILE -- COMMAND {file}",
    )
    tool, path, *rest = argv
    require(not rest or rest[0] == "--", "expected -- before command")
    report = execute(db, tool, path, rest[1:])
    print(json.dumps(report, indent=2))
    return {"tests_passed": 0, "tests_failed": 3, "finding": 3, "no_counterexample_reported": 0, "review_required": 4}.get(
        report["status"], 2
    )
