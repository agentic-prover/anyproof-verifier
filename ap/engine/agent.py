"""The engine as coding agents meet it: one hook handler and the MCP results.

After an agent changes a source file the hook verifies that file and puts the
outcome into the agent's context. It never blocks a tool call, never asks for
a second turn and stays silent for files it has no frontend for. A run that
does not fit the hook's time is reported as not finished, never as clean.
"""
import io
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from . import api, procs, project

BUDGET = 22            # seconds of one hook call; hooks.json allows 45
MAX_FILES = 4
MAX_LINES = 14

GUIDE = (
    "AnyProof checks the functions you change automatically after each edit: Python, C, Java, Rust and C-like C++ by "
    "its own proof method; other languages (such as TypeScript, Go, C#, Kotlin, Swift, Ruby, PHP) by running generated "
    "inputs, which is testing and not proof; Solidity and Dafny by their installed checkers. Its "
    "own method runs the real function, replays each run in a solver and explores until every branch outcome was "
    "run or shown impossible; the verifiers installed on this machine are asked too "
    "(such as CBMC, Frama-C, Kani, JBMC) about what that leaves open. How to read a result: 'FAILS (input reproduced)' is a concrete input on which the "
    "real function failed or broke its contract; fix the code, or if that input is not meant to be accepted, "
    "state the precondition as a comment directly above the function ('# requires: n > 0', '// requires: ...'; "
    "also 'ensures: result >= 0' and '# raises ValueError: n < 0'), taken from the request and the callers, never "
    "from the implementation. 'proved on every path of the real code' holds for every input and trusts the tracer "
    "and the solver; it is not a kernel-checked proof. 'proved by an installed verifier [tool]' is that tool's proof "
    "of the contract as translated for it. 'may fail (not reproduced) [tool]' is a tool's report that no real run "
    "confirmed: treat it as a lead, not as a failure. 'fails on an input whose type was guessed' means that the function declares no types: write them into the function and check again before you change its logic. 'BOUNDED proof, only for: ...' covers every input and path inside the limits it names and nothing beyond them: always "
    "repeat the limits. 'no failure found, but the search was not complete', 'not decided' and 'not "
    "analysed' are not proofs; 'CONTRACT WEAKENED' means the contract now asks more of callers or promises "
    "less than the one a person approved: restore it, never edit the lock; 'not analysed' gives the reason, often an undeclared parameter type or a call to "
    "something outside the function. 'PARTLY proved' names clauses that could not be read: restate them with "
    "comparisons, arithmetic, len, indexing and all(...)/any(...) over range(...) or a list. A loop that is not "
    "closed or not decided in time needs an '# invariant:' comment directly above it, usually the ensures clause "
    "with the loop variable in place of the result; it is checked, never trusted. To make a function provable: declare parameter and result types, keep the "
    "logic free of files, network, time and randomness. A test or a bounded proof of a contract is a good result: do not rewrite clear, working code (a comprehension as an index loop, a library call by hand) "
    "only to get a proof, unless the user asked for one. Never tell the user more than the result says, and never "
    "weaken a contract to make a result pass. In Python, where a few clauses cannot say all of the result, write a second, plain and slow version of the function "
    "from the request and name it: '# ensures: result == simple(xs)'; both are run on the same inputs and compared. Neither may call the other. Tool: check(path) verifies a file or folder on demand and returns "
    "counterexamples and reasons. The other tools of this server belong to the earlier contract-store workflow; "
    "use them only on request."
)

ADVICE = ("Fix reproduced failures or state the intended precondition as a contract comment; report results "
          "exactly as worded here.")


def compact(report, limit=40):
    """A report small enough for an agent's context, with nothing reworded."""
    out = {"path": report.get("path")}
    for k in ("error", "backend_error", "seconds", "reused"):
        if report.get(k):
            out[k] = report[k]
    rows = []
    order = {"counterexample_confirmed": 0, "potential_counterexample": 1, "vacuous": 2, "invalid_specification": 2}
    for f in sorted(report.get("functions", []), key=lambda f: (order.get(f["status"], 5), f.get("line") or 0)):
        row = {"name": f["name"], "line": f.get("line"), "status": f["status"],
               "meaning": project.headline(f)}
        for k in ("reason", "engine_status", "engine_note", "assumed_count", "assumed_classes"):
            if f.get(k):
                row[k] = f[k]
        if f.get("assumed"):
            row["assumed"] = f["assumed"][:8]
        if f.get("backend"):
            b = f["backend"]
            row["backend"] = {k: b[k] for k in ("tool", "version", "method", "status", "reason", "open_goals",
                                                "failures", "notes", "bound") if b.get(k)}
        if f.get("universal"):
            u = f["universal"]
            row["traced_execution"] = {k: u[k] for k in ("status", "reason", "failures", "feedback", "paths",
                                                         "loops_with_invariants", "partial_callees", "if_added", "weak_contract") if u.get(k)}
        props = []
        for p in f.get("properties", []):
            item = {k: p[k] for k in ("id", "status", "claim", "inputs", "outcome", "evidence", "reason") if
                    p.get(k) is not None}
            if p.get("failures"):
                item["failures"] = p["failures"][:6]
            if p["status"] != project.PROVED or f["status"] != project.PROVED:
                props.append(item)
        if props:
            row["properties"] = props
        rows.append(row)
    out["functions"] = rows[:limit]
    if len(rows) > limit:
        out["functions_omitted"] = len(rows) - limit
    return out


def check(root, path, fresh=False, backend="auto", timeout_ms=4000):
    """What the MCP tool returns for a file or a folder under root."""
    root = Path(root).resolve()
    names = project.discover(root, [path])
    if not names:
        return {"status": "nothing_to_check",
                "reason": "no Python, C, C++, Java or Rust source at this path inside the project"}
    names = names[:200]
    if len(names) == 1:
        reports = [project.check_file(root, names[0], timeout_ms, fresh, None, backend)]
    else:
        reports = project.check_paths(root, names, timeout_ms, fresh, None, None, backend)
    many = len(reports) > 1
    files = []
    for r in reports:
        c = compact(r, 12 if many else 60)
        if many:
            c["functions"] = [f for f in c["functions"] if f["status"] not in (project.PROVED, "tool_proved", "paths_proved")]
        files.append(c)
    return {"summary": project.summary(reports), "files": files, "note": project.NOTE}


def fingerprints(text, lang):
    """name -> digest of a function's source and contract, or None if unreadable."""
    import hashlib
    try:
        funcs = api.parse_source(text, lang)
    except (SyntaxError, ValueError, RecursionError):
        return None
    specs = project.source_specs(text, lang)
    out, used = {}, {}
    if lang == "python":
        from . import simple
        two = simple.plan(text, specs, None)
        used = two.sources if two else {}       # a new simple version is a new contract
    for f in funcs:
        h = hashlib.sha256((f.get("source") or "").encode() + json.dumps([specs.get(f["name"])] + ([used[f["name"]]] if f["name"] in used else []), sort_keys=True).encode())
        out[f["name"]] = h.hexdigest()[:16] if f["name"] not in out else "duplicate"
    return out


def committed(root, name):
    """The file as git last committed it, or None."""
    try:
        r = procs.call(["git", "show", "HEAD:./" + name], cwd=str(root), capture_output=True, timeout=5)
        return r.stdout.decode("utf-8") if r.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired, UnicodeDecodeError):
        return None


def touched(root, name, before):
    """(names of functions that differ from ``before``, current fingerprints).
    ``before`` is what this session last saw; without it the committed version
    is the baseline; without that every function counts as changed."""
    lang = api.LANGS.get(Path(name).suffix.lower())
    try:
        now = fingerprints((Path(root) / name).read_text(encoding="utf-8"), lang)
    except (OSError, UnicodeDecodeError):
        now = None
    if now is None:
        return None, None
    if before is None:
        old = committed(root, name)
        before = fingerprints(old, lang) if old is not None else None
    if before is None:
        return None, now
    return {n for n, h in now.items() if before.get(n) != h}, now


def cause(reason):
    """What the agent can do something about: for a language that is only tested, that is why it was not tested."""
    run = re.search(r"(\d+ generated inputs were run on the real function and none failed, but no clause of the contract could be evaluated \(.*\)), so the", reason)
    if run:
        return run[1][:260] + " | write it as a condition, such as n > 0, len(xs) == n or all(x >= 0 for x in xs)"
    if reason.startswith("there is no proof method"):
        reason = reason.split(". ", 1)[-1].replace("Not tested either: ", "not tested: ", 1)
        wording = "clause could not be written" in reason
        return reason[:220] + " | write it as a condition, such as n > 0, len(xs) == n or all(x >= 0 for x in xs)" if wording else reason.split(". ")[0]
    return project.first(reason)


def brief(report, only=None):
    """A few lines for the hook: failures first, then one count line. With
    ``only`` the details are limited to those functions; the counts are not."""
    if report.get("error"):
        return ["%s: not analysed: %s" % (report["path"], report["error"])]
    s = project.summary([report])
    if not s["functions"]:
        return []
    words = {}
    for f in report["functions"]:       # "no crash" and "contract held" are different things
        w = project.headline(f) if f["status"] == "tested_no_violation" else project.WORDS.get(f["status"], f["status"])
        words[w] = words.get(w, 0) + 1
    counts = "; ".join("%d %s" % (n, w) for w, n in sorted(words.items()))
    lines = ["%s: %d function%s: %s" % (report["path"], s["functions"], "" if s["functions"] == 1 else "s", counts)]
    if only is not None:
        loud = ("counterexample_confirmed", "vacuous", "invalid_specification", "potential_counterexample")
        rest = sum(1 for f in report["functions"] if f["name"] not in only and f["status"] in loud)
        report = dict(report, functions=[f for f in report["functions"] if f["name"] in only])
        if only:
            lines.append("  changed: " + ", ".join(
                "%s %s" % (f["name"], project.headline(f)) for f in report["functions"][:12]))
        if rest:
            lines.append("  %d unchanged function%s in this file also ha%s findings; see check(%s)"
                         % (rest, "" if rest == 1 else "s", "s" if rest == 1 else "ve", json.dumps(report["path"])))
    # why something is open, and what nobody has promised yet: the two things the agent can do something about
    for f in report["functions"][:12]:
        if f["status"] in ("unsupported", "inconclusive") and f.get("reason"):
            lines.append("  %s: %s: %s" % (f["name"], project.WORDS[f["status"]], cause(f["reason"])[:360]))
    specs = report.get("specs") or {}
    silent = [f["name"] for f in report["functions"] if not (specs.get(f["name"]) or {}).get("ensures") and not f.get("unread_contract")
              and f["status"] not in ("unsupported", "counterexample_confirmed", "guessed_failure")]
    if silent and len(silent) <= 12:
        lines.append("  no 'ensures:' line: %s. Only crashes were looked for. To have the result checked, write what the request promises "
                     "about it directly above the function, as a condition: %s ensures: result >= 0 and len(xs) == n" % (
                         ", ".join(silent), "#" if report["path"].endswith((".py", ".rb", ".jl", ".R", ".ex", ".pl", ".sh")) else "//"))
    little = [(f["name"], f["universal"]["weak_contract"].split(": ", 1)[1]) for f in report["functions"][:12] if (f.get("universal") or {}).get("weak_contract")]
    if little:
        lines.append("  the contract says little: %s. If the request promises more, add the clause that rules this answer out (when is it right?), or in Python compare with a simple second version, '# ensures: result == simple(...)'; otherwise leave it."
                     % "; ".join("%s (%s)" % x for x in little[:4]))
    urgent = dict(report, functions=[f for f in report["functions"] if f["status"] in
                                     ("counterexample_confirmed", "vacuous", "invalid_specification")])
    later = dict(report, chosen_method=None, functions=[f for f in report["functions"] if f["status"] in ("potential_counterexample", "guessed_failure")
                                                            or f.get("contract_note") and f not in urgent["functions"]])
    for part in (urgent, later):
        buf = io.StringIO()
        project.render(part, out=buf)
        for row in buf.getvalue().splitlines():
            if len(lines) >= MAX_LINES:
                lines.append("  ... more with check(%s)" % json.dumps(report["path"]))
                return lines
            lines.append("  " + row[:300])
    return lines


def run(root, name, seconds):
    """Verify one file in a child process so a slow solver run can be abandoned."""
    main = Path(__file__).resolve().parents[2] / "anyproof.py"
    # after each edit only the installed verifiers that answer within seconds are asked; check(path) asks all of them
    cmd = [sys.executable, "-I", str(main), "check", name, "--json", "--jobs", "1", "--timeout-ms", "2000",
           "--backend", "auto"]
    try:
        # The tools stop a little before the end, so that what AnyProof's own method found is always reported.
        r = procs.run(cmd, max(1, seconds), str(root), dict({"ANYPROOF_FUNCTION_SECONDS": "8"}, **dict(
            os.environ, ANYPROOF_QUICK="1", ANYPROOF_TOOLS_UNTIL=str(time.time() + seconds - 4))))
        data = json.loads(r.stdout)
        return data["files"][0] if data.get("files") else None
    except subprocess.TimeoutExpired:
        return {"path": name, "error": "verification did not finish within the hook's time; call check(%s)"
                                       % json.dumps(name), "functions": []}
    except (OSError, ValueError, KeyError, IndexError):
        return {"path": name, "error": "verification could not run; call check(%s)" % json.dumps(name),
                "functions": []}


def source(name):
    return Path(name).suffix.lower() in api.LANGS


def handle(db, event):
    from .. import automatic as au
    kind = event["hook_event_name"]
    started = time.monotonic()
    home = au.cache(db)
    session = event.get("session_id", "default")
    file = home / ("engine-" + au.digest(session.encode()) + ".json")
    with au.lock(home):
        state = au.load(file, dict(seen={}, ready=False))
        if kind == "SessionEnd":
            file.unlink(missing_ok=True)
            return None
        if kind in ("SessionStart", "UserPromptSubmit"):
            if kind == "SessionStart" or not state.get("ready"):
                try:
                    state.update(seen=au.scan(db, started + 12), ready=True)
                except TimeoutError:
                    state.update(seen={}, ready=False)      # too large to watch: only direct edits are checked
                au.save(file, state)
            return au.response(kind, [GUIDE]) if kind == "SessionStart" else None
        if kind == "Stop":
            return None
        changed = []
        tool = event.get("tool_name", "Edit")
        if tool in au.DIRECT:
            data = event.get("tool_input", {})
            raw = data.get("file_path") or data.get("notebook_path")
            if not raw:
                return None
            path = Path(event["cwd"]) / raw
            # the project itself may be reached through a link (/var on macOS); a link inside it is still refused
            above = next((p for p in path.parents if p.resolve() == db.root), None)
            if above is not None:
                path = db.root / path.relative_to(above)
            try:
                name = db.relative(path)
            except ValueError:
                return None                                  # outside the project, or a symlink
            if path.is_file() and au.eligible(name):
                state["seen"][name] = au.snapshot(path)
                changed = [name]
        elif state.get("ready"):
            try:
                now = au.scan(db, started + 8, state["seen"])
            except TimeoutError:
                return None
            changed = sorted(n for n in now if not au.same_content(state["seen"].get(n), now[n]))
            state["seen"] = now
        au.save(file, state)
    names = [n for n in changed if source(n) and (db.root / n).is_file()]
    lines, known, fresh = [], state.get("functions", {}), {}
    for name in names[:MAX_FILES]:
        left = BUDGET - (time.monotonic() - started)
        if left < 2:
            lines.append("%s: not checked yet; call check(%s)" % (name, json.dumps(name)))
            continue
        only, now = touched(db.root, name, known.get(name))
        report = run(db.root, name, left)
        if report:
            lines += brief(report, only)
            if now is not None and not report.get("error"):
                fresh[name] = now
    if fresh:
        with au.lock(home):
            state = au.load(file, dict(seen={}, ready=False))
            state.setdefault("functions", {}).update(fresh)
            au.save(file, state)
    if len(names) > MAX_FILES:
        lines.append("%d more changed source files were not checked; call check on them" % (len(names) - MAX_FILES))
    if not lines:
        return None
    return dict(hookSpecificOutput=dict(hookEventName=kind,
                                        additionalContext=("AnyProof\n" + "\n".join(lines) + "\n" + ADVICE)[:6000]))
