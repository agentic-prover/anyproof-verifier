"""Python functions checked where they live: with their imports, their base classes and the libraries of the project.

AnyProof's own method, and the tools behind the same gate, take a function out of its file and refuse what reaches further.
Most functions of real projects do. Here nothing is taken out: Hypothesis (sym/py_place.py) gets the module as the project
imports it. What comes out is a failure, run a second and third time in new processes, or a test; it is never a proof.

Asked for what is still open after everything else, in a full check only, not right after an edit. A file is imported if
importing it is what files like it are for: it belongs to a package, or its top level only defines things. ANYPROOF_IN_PLACE=0
switches this off.

What keeps it from doing harm, one behind the other: a function whose own text deletes, writes, starts programs or connects is
not run (TOUCHES); the wall of py_place stops such steps anywhere below it; secrets of the environment are not passed on.
"""
import ast
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from . import procs

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sym")
MARK = "ANYPROOF-PLACE "
OPEN = ("unsupported", "inconclusive")
SECONDS, EXAMPLES, FILE_SECONDS = 3.0, 120, 150.0
LATE = "not run in its project: the %d seconds for this file were used up before its turn" % FILE_SECONDS
CALM = (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Pass, ast.Delete)
TOUCHES = re.compile(
    r"\b(shutil|subprocess|socket|ctypes|multiprocessing|pty|signal|sqlite3)\.|\brmtree\b|"
    r"\bos\.(remove|unlink|rmdir|removedirs|rename|renames|replace|system|kill|killpg|exec\w*|spawn\w*|posix_spawn\w*|popen|truncate|"
    r"ftruncate|write|fork\w*|chmod|chown|mkdir|makedirs|link|symlink|abort|_exit|putenv|unsetenv|environ\[)|"
    r"\.(unlink|rmdir|write_text|write_bytes|touch|mkdir|symlink_to|hardlink_to|rename)\(|\bPopen\b|\bopen\(|\b(exec|eval)\(")


def calm(body):
    """Statements that a module meant for importing has at its top level."""
    for n in body:
        if isinstance(n, ast.If):
            if "__name__" in ast.unparse(n.test):
                continue
            if not calm(n.body + n.orelse):
                return False
        elif isinstance(n, ast.Try):
            if not calm(n.body + n.orelse + n.finalbody + [x for h in n.handlers for x in h.body]):
                return False
        elif isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) or isinstance(n, ast.Raise) or isinstance(n, CALM):
            continue
        else:
            return False
    return True


def touching(text):
    """{(name, line)} of the functions that are not run: their text, or that of a function of the file they mention, touches
    something outside."""
    tree, defs = ast.parse(text), {}
    for n in tree.body:
        for f in [n] + (n.body if isinstance(n, ast.ClassDef) else []):
            if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                defs.setdefault(f.name, []).append((n.name + "." + f.name if f is not n else f.name, f))
    bad = {k for k, fs in defs.items() if any(TOUCHES.search(ast.unparse(f)) for _, f in fs)}
    more = True
    while more:
        more = False
        for k, fs in defs.items():
            if k not in bad and any(isinstance(x, ast.Name) and x.id in bad or isinstance(x, ast.Attribute) and x.attr in bad
                                    for _, f in fs for x in ast.walk(f)):
                bad.add(k)
                more = True
    return {(name, f.lineno) for k in bad for name, f in defs[k]}


def address(path):
    """(folder to import from, dotted name of the module)."""
    path = Path(os.path.abspath(path))
    parts, folder = [path.stem], path.parent
    while (folder / "__init__.py").is_file():
        parts.insert(0, folder.name)
        folder = folder.parent
    if parts[-1] == "__init__":
        parts.pop()
    return str(folder), ".".join(parts)


def packages(folder):
    """The installed packages of the project's own environment, if it is for this version of Python."""
    want = "python%d.%d" % sys.version_info[:2]
    out, seen = [p for p in os.environ.get("ANYPROOF_PYTHONPATH", "").split(os.pathsep) if p], []
    here = Path(folder)
    for base in [here] + list(here.parents)[:6]:
        seen += [base / ".venv", base / "venv", base / "env"]
        if (base / ".git").exists() or (base / "pyproject.toml").exists():
            break
    if os.environ.get("VIRTUAL_ENV"):
        seen.append(Path(os.environ["VIRTUAL_ENV"]))
    for v in seen:
        for p in (v / "lib" / want / "site-packages", v / "Lib" / "site-packages"):
            if p.is_dir() and str(p) not in out and os.path.realpath(p) not in [os.path.realpath(x) for x in sys.path if x]:
                out.append(str(p))
    return out


def environment():
    keep = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "TZ", "SYSTEMROOT", "PYTHONHASHSEED")
    return dict({k: v for k, v in os.environ.items() if k in keep}, PYTHONDONTWRITEBYTECODE="1", HYPOTHESIS_STORAGE_DIRECTORY=os.path.join(
        tempfile.gettempdir(), "anyproof-hypothesis"))


def reason(text, path):
    """Why the file is not imported, or None."""
    if os.environ.get("ANYPROOF_IN_PLACE") == "0":
        return "switched off"
    if os.environ.get("ANYPROOF_QUICK") or not path:
        return "not right after an edit"
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError, RecursionError):
        return "the file does not parse"
    folder, name = address(path)
    if not all(p.isidentifier() for p in name.split(".")) or not name:
        return "the file cannot be imported by its name"
    if name.split(".")[-1] in ("setup", "conftest", "__main__", "manage", "noxfile", "fabfile"):
        return "a file that is run, not imported"
    if "." not in name and not calm(tree.body):
        return "the file does something when it is imported"
    return None


def job(path, functions, **more):
    folder, name = address(path)
    extra = packages(folder)
    return dict({"paths": [folder] + extra, "library": extra, "module": name, "file": os.path.abspath(path), "functions": functions,
                 "tester": os.path.join(HERE, "py_test.py"), "seconds": SECONDS, "examples": EXAMPLES}, **more)


def rows(j, seconds):
    """What the driver printed. It may have been stopped in the middle of a function: then its last row is a start."""
    with tempfile.TemporaryDirectory() as work:
        file = os.path.join(work, "job.json")
        with open(file, "w", encoding="utf-8") as fh:
            json.dump(j, fh)
        try:
            said = procs.call([sys.executable, "-I", os.path.join(HERE, "py_place.py"), file], capture_output=True, text=True,
                              timeout=seconds, cwd=work, env=environment()).stdout
        except subprocess.TimeoutExpired as e:
            said = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else e.stdout or ""
        except OSError:
            return []
    out = []
    for line in said.split("\n"):
        if line.startswith(MARK):
            try:
                out.append(json.loads(line[len(MARK):]))
            except ValueError:
                pass
    return out


def hunt(path, functions):
    """{(name, line): row}, and why the module could not be imported."""
    got, left, end = {}, list(functions), time.time() + FILE_SECONDS
    while left and time.time() < end:
        out = rows(job(path, left), min(end - time.time() + 5, 20 + len(left) * (SECONDS + 3)))
        if not out and got and time.time() >= end:
            break
        if not out or out[0].get("import"):
            return got, (out[0]["import"] if out else "the import did not finish")
        done = {(r["name"], r.get("line")) for r in out if "name" in r}
        got.update({(r["name"], r.get("line")): r for r in out if "name" in r})
        stuck = next(((r["start"], r.get("line")) for r in reversed(out) if "start" in r), None)
        if stuck and stuck not in done and time.time() >= end:
            break                   # the clock stopped this one, not its input
        if stuck and stuck not in done:
            got[stuck] = {"name": stuck[0], "line": stuck[1], "skipped": "a generated input stopped the test run"}
            done.add(stuck)
        rest = [f for f in left if (f["name"], f.get("line")) not in done]
        if len(rest) == len(left):
            break
        left = rest
    for f in left if time.time() >= end else ():
        got.setdefault((f["name"], f.get("line")), {"name": f["name"], "line": f.get("line"), "skipped": LATE})
    return got, None


def confirmed(path, item, failure):
    """The same input fails in the same way in two more processes."""
    for _ in range(2):
        out = rows(job(path, [item], given=failure["recipes"], examples=1), 30)
        again = next((r.get("failure") for r in out if "name" in r), None)
        if not again or again.get("clause") != failure.get("clause") or (
                not failure["outcome"].startswith("returns ") and again["outcome"].split(":")[0] != failure["outcome"].split(":")[0]):
            return False
    return True


def annotate(text, report, path, specs):
    """Adds what Hypothesis finds in place to the functions that are still open."""
    from . import backends
    from .toolplugins import hypothesis
    entries = [e for e in report.get("functions", []) if e["status"] in OPEN and not e.get("engine_note")]
    if not entries or report.get("error") or not hypothesis.BACKEND.detect():
        return report
    why = reason(text, path)
    if why:
        report["in_place"] = why
        return report
    bad = {(n.split(".")[-1], k) for n, k in touching(text)}
    items = []
    for e in list(entries):
        if any(n == e["name"].split(".")[-1] and abs(k - (e.get("line") or k)) <= 3 for n, k in bad):
            e["in_place"] = "not run: its code writes, deletes, starts programs or connects"
            entries.remove(e)
        else:
            items.append({"name": e["name"], "line": e.get("line"), "spec": specs.get(e["name"]) or {}})
    if not items:
        return report
    got, failed = hunt(path, items)
    if failed:
        report["in_place"] = "the module could not be imported: %s" % failed
    tool = {"tool": "hypothesis", "version": hypothesis.BACKEND.detect(), "method": backends.TESTING, "trust": hypothesis.BACKEND.trust, "in_place": True}
    for e, item in zip(entries, items):
        r = got.get((item["name"], item["line"]))
        if not r:
            continue
        was = (e.get("reason") or "").rstrip(".")
        f = r.get("failure")
        if f and confirmed(path, item, f):
            e.update(engine_status=e["status"], engine_reason=was, status="counterexample_confirmed", reason="", found_by="hypothesis",
                     backend=dict(tool, status="counterexample_confirmed"), universal={
                         "status": "counterexample_confirmed", "reason": "", "failures": [dict(
                             {k: f.get(k) for k in ("inputs", "outcome", "line", "clause")},
                             evidence="found by Hypothesis; the real function was run on this input in its project, three times")]})
        elif r.get("ran") and not f and not r.get("error"):
            promised = len(item["spec"].get("ensures") or []) + len(item["spec"].get("raises") or {})
            notes, c = [], r.get("counts") or {}
            if r.get("left"):
                notes.append("%s stayed at the default or empty" % ", ".join(r["left"]))
            if c.get("threw"):
                notes.append("on %d more inputs it, or a library, refused the input on purpose" % c["threw"])
            if c.get("outside"):
                notes.append("%d more calls were stopped because they reach files, programs or the network" % c["outside"])
            if c.get("hollow"):
                notes.append("%d more failed on a generated object that may not have been set up as in real use; without a contract that is not called a failure" % c["hollow"])
            if c.get("slow"):
                notes.append("%d more took too long" % c["slow"])
            if r.get("unread"):
                if promised <= 1:
                    e["reason"] = "%s. Hypothesis ran it in its project, but the contract could not be evaluated (%s)" % (was, r["unread"])
                    continue
                notes.append("not evaluated on some: %s" % r["unread"])
            e.update(engine_status=e["status"], engine_reason=was, status="tested_no_violation", tested={"ran": r["ran"], "unread": []},
                     backend=dict(tool, status="tested_no_violation"), reason=(
                         "Hypothesis ran the real function in its project on %d generated inputs%s; none failed%s%s. This is a test, not a proof. Not proved because: %s" % (
                             r["ran"], " that satisfy the requires clauses" if item["spec"].get("requires") else "",
                             " and every ensures clause held" if promised else ". The function has no ensures clause, so nothing about its result was checked",
                             " (%s)" % "; ".join(notes) if notes else "", was)))
            if not promised:
                e["no_contract"] = True
        elif r.get("skipped") or f or r.get("error"):
            if r.get("skipped") == LATE:        # the answer depends on the machine's load: say so where it is read
                e["reason"] = "%s. Hypothesis: %s (`--fresh` tries again)" % (was, LATE)
            e["in_place"] = r.get("skipped") or ("a failure was seen once and not again" if f else r["error"])
        else:
            c = r.get("counts") or {}
            e["in_place"] = "no generated input was a test (%s)" % (", ".join("%s: %d" % kv for kv in sorted(c.items())) or "none met the requires clauses")
    return report
