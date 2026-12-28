"""Independent cross-check of C verdicts with CBMC.

CBMC shares no code with this engine: its own parser, its own reading of the
C standard, its own encoding. It is bounded, so it can contradict a proof but
never confirm one. A function is eligible when every parameter is a scalar and
no precondition restricts the inputs, so that CBMC explores exactly the same
input space with no harness to trust.
"""
import os
import shutil
import subprocess
import tempfile

from . import procs, api

FLAGS = ["--signed-overflow-check", "--div-by-zero-check", "--bounds-check", "--pointer-check",
         "--undefined-shift-check", "--no-unwinding-assertions", "--no-malloc-may-fail",
         "--no-standard-checks"]


def available():
    return shutil.which("cbmc") is not None


def eligible(func, spec):
    if spec and spec.get("requires"):
        return False
    return all(t.kind in ("bv", "bool") for _, t in func["params"])


def run(text, name, unwind=8, timeout=30):
    """'violation', 'none-found' (within the bound) or 'unavailable: reason'."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "unit.c")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)
        cmd = ["cbmc", path, "--function", name, "--unwind", str(unwind)] + FLAGS
        try:
            r = procs.call(cmd, capture_output=True, text=True, timeout=timeout, cwd=d)
        except subprocess.TimeoutExpired:
            return "unavailable: CBMC timed out"
        except OSError as e:
            return "unavailable: %s" % e
    if r.returncode == 10 and "VERIFICATION FAILED" in r.stdout:
        return "violation"
    if r.returncode == 0 and "VERIFICATION SUCCESSFUL" in r.stdout:
        return "none-found"
    return "unavailable: CBMC exit %d" % r.returncode


def loop_free(func_entry):
    return not (func_entry.get("properties") and any(p.get("measures") for p in func_entry["properties"]))


def annotate(text, lang, report, unwind=8, timeout=30):
    """Attach a cross_check field to each eligible function of a C report and
    withdraw any proof that CBMC contradicts. Never upgrades a verdict."""
    if lang != "c" or not available() or report.get("error"):
        return report
    try:
        funcs = {f["name"]: f for f in api.parse_source(text, lang)}
    except (SyntaxError, ValueError, RecursionError):
        return report
    specs = report.get("specs") or {}
    for entry in report["functions"]:
        f = funcs.get(entry["name"])
        safety = next((p for p in entry.get("properties", []) if p["kind"] == "safety"), None)
        if f is None or safety is None or not eligible(f, specs.get(entry["name"])):
            continue
        verdict = run(text, entry["name"], unwind, timeout)
        ours = safety["status"]
        if verdict.startswith("unavailable"):
            entry["cross_check"] = {"tool": "cbmc", "result": verdict}
        elif verdict == "violation" and ours in ("model_proved", "conditional"):
            entry["cross_check"] = {"tool": "cbmc", "result": "disagrees",
                                    "detail": "CBMC reports a violation where this engine found none"}
            safety["status"] = "inconclusive"
            entry["status"] = "inconclusive"
            entry["reason"] = "withdrawn: the independent checker CBMC reports a violation; treat as a tool defect"
        elif verdict == "none-found" and ours == "counterexample_confirmed" and loop_free(entry):
            entry["cross_check"] = {"tool": "cbmc", "result": "disagrees",
                                    "detail": "CBMC finds no violation for a failure this engine replayed"}
        else:
            entry["cross_check"] = {"tool": "cbmc", "result": "agrees" if (
                (verdict == "violation") == (ours == "counterexample_confirmed")) else "no contradiction",
                "bound": unwind}
    return report
