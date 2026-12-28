"""Read-only Git review. No imports, tests or recipes from the project."""
import ast
import json
import os
from pathlib import Path
import shlex
import subprocess

from . import automatic, contracts, daily, gate, units
from .core import python_source, Project, require
from .frontends import adapters


def git(root, *args, optional=False):
    try:
        result = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "--no-pager", "--no-replace-objects", *args],
            cwd=root, capture_output=True, timeout=20,
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0"),
        )
    except subprocess.TimeoutExpired:
        raise ValueError("Git timed out. Review a smaller checkout.") from None
    if result.returncode and not optional:
        raise ValueError("Git could not read this checkout or revision. Run anyproof status outside Git.")
    return result.stdout if not result.returncode else b""


def baseline(root, base):
    revision = git(root,"rev-parse","--verify","--end-of-options",
                   (base or "HEAD")+"^{commit}",optional=not base).strip()
    return git(root,"merge-base","HEAD",revision.decode()).strip() if base and revision else revision


def changed(root, base=None, revision=None):
    """Include tracked, staged and untracked paths, treating renames as delete/add."""
    names = set()
    if revision is None:
        revision = baseline(root, base)
    if revision:
        data = git(root,"diff","--no-ext-diff","--no-textconv","--no-renames",
                   "--name-only","-z",revision.decode(),"--")
    else:
        data = git(root,"ls-files","--cached","-z")
    data += git(root,"ls-files","--others","--exclude-standard","-z")
    for part in data.split(b"\0"):
        if part:
            names.add(os.fsdecode(part))
    return names


def test_import_extension(old, new):
    """Allow a test to add fresh names to an existing explicit import."""
    previous = ast.parse(python_source(old))
    updated = ast.parse(python_source(new))
    def context(tree):
        return [n for n in tree.body if not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    left, right = context(previous), context(updated)
    if len(left) != len(right):
        return False
    additions = set()
    for a, b in zip(left, right):
        if ast.dump(a) == ast.dump(b):
            continue
        if (not isinstance(a, ast.ImportFrom) or not isinstance(b, ast.ImportFrom)
                or a.level or b.level or a.module != b.module or a.module == "__future__"
                or len(a.names) >= len(b.names)):
            return False
        matched = 0
        for alias in b.names:
            if matched < len(a.names) and ast.dump(alias) == ast.dump(a.names[matched]):
                matched += 1
                continue
            if alias.asname or alias.name in additions or alias.name == "*" or alias.name.startswith("test_"):
                return False
            additions.add(alias.name)
        if matched != len(a.names):
            return False
    if not additions or any(isinstance(n, ast.alias) and n.name == "*" for n in ast.walk(previous)):
        return False
    # Keep full scope for existing references, namespace inspection and possible shadowing.
    source = old.decode("utf8")
    return not any(word in source for word in additions | {"globals(", "locals(", "eval(", "exec("})


def unchanged_units(db, name, revision):
    """Limit unrelated Python gaps only for edits localized to top-level functions."""
    if not revision or not name.endswith(".py"):
        return set()
    try:
        path = db.root / db.relative(name)
        if not path.is_file() or path.stat().st_size > units.LIMIT:
            return set()
        spec = revision.decode() + ":" + name
        size = git(db.root, "cat-file", "-s", spec, optional=True).strip()
        if not size or int(size) > units.LIMIT:
            return set()
        old = git(db.root, "cat-file", "blob", spec)
        new = path.read_bytes()
        def split(raw):
            tree = ast.parse(python_source(raw))
            definitions = {}
            context = []
            for stmt in tree.body:
                if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    if stmt.name in definitions:
                        raise ValueError("ambiguous definition")
                    definitions[stmt.name] = ast.dump(stmt)
                else:
                    context.append(ast.dump(stmt))
            return context, definitions
        original, before = split(old)
        current, after = split(new)
        if before.keys() - after.keys():
            return set()
        if current != original and not (contracts.role(name) == "test" and test_import_extension(old, new)):
            return set()
        touched = {key for key in after if before.get(key) != after[key]}
        if not touched:
            return set()
        prior = {u["name"]: u["fingerprint"] for u in units.extract(name, old)[1]}
        now = units.extract(name, new)[1]
        if not touched <= {u["name"] for u in now} or len(now) >= units.MAX_UNITS:
            return set()
        return {u["name"] for u in now if u["name"] not in touched
                and prior.get(u["name"]) == u["fingerprint"] and not touched.intersection(u["depends"])}
    except (OSError, ValueError, SyntaxError, RecursionError):
        return set()


def review(base=None):
    root = Path(os.fsdecode(git(Path.cwd(),"rev-parse","--show-toplevel").rstrip(b"\n"))).resolve()
    db = Project(root, adapters())
    revision = baseline(root, base)
    names = changed(root, base, revision)
    targets = {name for name in names if automatic.eligible(name)
               and contracts.role(name)=="code" and not name.startswith(".github/")}
    from . import examples
    targets.update(n for n in examples.affected(db, names) if automatic.eligible(n))
    team = set()
    manifest = db.store/"team.json"
    if manifest.exists() or manifest.is_symlink():
        try:
            team = {c["file"] for c in gate.validate(gate.read(gate.safe(root,".anyproof/team.json")))}
        except daily.ERRORS as exc:
            return [dict(path=".anyproof/team.json",state="error",reason=str(exc))]
    if ".anyproof/team.json" in names:
        targets.update(team)
        if not team:
            return [dict(path=".anyproof/team.json",state="removed",reason="Team checks were removed.")]
    targets.update(team & names)
    # A changed test can violate a stored library precondition even before
    # the test has its own contract, or when its filename differs from the module.
    test_inputs = {n for n in names if n.endswith(".py") and automatic.eligible(n)
                   and contracts.role(n) == "test" and (root / n).is_file()} - targets
    if not targets and not test_inputs:
        return []
    # A library change can invalidate guarantees in callers with no Git diff.
    impacted = {}
    callers = {}
    for other in contracts.paths(db):
        try:
            if other in targets or db.relative(other) != other:
                continue
            saved = contracts.load(db, other)
            for symbol, unit in (saved or {}).get("units", {}).items():
                for use in unit.get("uses", []):
                    callers.setdefault(use["path"], []).append((use["unit"], other, symbol))
                for dep in unit.get("depends", []):
                    callers.setdefault(other, []).append((dep, other, symbol))
        except daily.ERRORS:
            continue  # daily.review reports corrupt records before building its index
    pending = [(name, None) for name in sorted(targets)]
    seen = set()
    while pending:
        path, changed_symbol = pending.pop()
        if (path, changed_symbol) in seen:
            continue
        seen.add((path, changed_symbol))
        for called, other, symbol in callers.get(path, []):
            if changed_symbol is not None and called != changed_symbol:
                continue
            impacted.setdefault(other, {}).setdefault(symbol, set()).add(path)
            pending.append((other, symbol))
    test_inputs.difference_update(impacted)
    rows = daily.review(db, sorted(targets | set(impacted) | test_inputs))
    # Group duplicate disagreement reports with the implementation finding.
    # Independent failures and input-condition violations stay on the test.
    conflicts = {r["path"] + ":" + r["symbol"]: r for r in rows
                 if r.get("symbol") and r["state"] == "refuted" and r["path"] not in test_inputs
                 and any(cl["kind"] == "example" for cl in r.get("clauses", []))}
    distinct = []
    for row in rows:
        report = row.get("assertion_check", {})
        targets_in_conflict = {item["target"] for item in report.get("comparisons", []) if not item["matched"]}
        if (row["path"] in test_inputs and targets_in_conflict and targets_in_conflict <= conflicts.keys()
                and row["state"] == "refuted" and not row.get("clauses")):
            for target in targets_in_conflict:
                conflicts[target].setdefault("assertion_reports", []).append(
                    dict(path=row["path"], symbol=row["symbol"], **report))
            continue
        distinct.append(row)
    rows = [r for r in distinct if r["path"] not in test_inputs
            or r["state"] in ("error", "refuted", "failing")
            or any(c.get("kind") == "call" and c.get("evidence", "").startswith("review ")
                   for c in r.get("clauses", []))]
    rows = [r for r in rows if r["path"] not in impacted or r["state"] == "error"
            or r.get("symbol") in impacted[r["path"]]]
    gaps = {r["path"] for r in rows if r["state"] == "unspecified" and not r.get("clauses")}
    unchanged = {n: unchanged_units(db, n, revision) for n in (gaps & targets & names) - team}
    # A source selected only by example edits has no changed implementation.
    # Keep any referenced symbols and every existing finding or obligation.
    for name in (gaps & targets) - names - team:
        referenced = set(examples.collect(db, name))
        if referenced and any(r["path"] == name and r.get("symbol") in referenced for r in rows):
            unchanged[name] = {r.get("symbol") for r in rows if r["path"] == name} - referenced
    rows = [r for r in rows if not (r["state"] == "unspecified" and not r.get("clauses")
            and r.get("symbol") in unchanged.get(r["path"], ()))]
    for row in rows:
        name = row["path"]
        if name in impacted:
            row["affected_by"] = sorted(impacted[name].get(row.get("symbol"), []))
        if row["state"]=="error" and not (root/name).exists():
            row.update(state="removed",reason="File deleted or renamed. Check callers and protected rules.")
        if name in team and row["state"] not in ("checked","waived","removed"):
            row["next"] = "anyproof verify --run"
        elif row["state"]=="unspecified":
            row["next"] = shlex.join(["anyproof","contract","--",name])
    return sorted(rows, key=lambda r: {"refuted":0,"failing":0,"error":1,"removed":2,
                                        "checked":5,"waived":6}.get(r["state"],3))


def compact(rows):
    """Group repetitive gaps without losing failures or partially verified claims."""
    groups = {}
    for row in rows:
        state = row["state"]
        clauses = row.get("clauses", [])
        if (state in ("unspecified", "unchecked") and row.get("symbol") and not row.get("reason") and not row.get("affected_by")
                and all(c.get("evidence") in ("unchecked", "assumed") for c in clauses)):
            groups.setdefault((row["path"], state), []).append(row["symbol"])
            continue
        label = row["path"] + (":" + row["symbol"] if row.get("symbol") else "")
        print(state.upper().ljust(12), ascii(label)[1:-1])
        if row.get("affected_by"):
            print("  Affected by " + ascii(", ".join(row["affected_by"]))[1:-1])
        for clause in clauses:
            evidence = clause.get("evidence", "")
            if evidence in ("unchecked", "assumed"):
                continue
            prefix = "Inferred " if "confirm intent" in clause.get("origin", "") else ""
            detail = prefix + clause["text"] + " [" + evidence + "]"
            print("  " + ascii(detail)[1:-1])
            if clause.get("note") and not evidence.startswith("tests_passed"):
                print("    " + ascii(clause["note"])[1:-1])
        remaining = sum(c.get("evidence") == "unchecked" for c in clauses)
        if remaining:
            print(f"  {remaining} unchecked claim(s). Use --verbose for details.")
        message = row.get("reason") or daily.ACTIONS.get(state, "")
        if message:
            print("  " + ascii(message)[1:-1])
    for (path, state), symbols in groups.items():
        names = ", ".join(symbols[:3])
        if len(symbols) > 3:
            names += f" and {len(symbols)-3} more"
        print(state.upper().ljust(12), ascii(f"{path} ({len(symbols)}) {names}")[1:-1])
        print("  " + daily.ACTIONS[state])


def run(base, as_json, verbose):
    rows = review(base)
    code = daily.verdict(rows) if rows else 0
    if as_json:
        print(json.dumps(dict(exit_code=code,items=contracts.public_result(rows)),indent=2))
    elif not rows:
        print("No changed program files. Use anyproof status for the full project.")
    else:
        attention = [r for r in rows if r["state"] not in ("checked","waived")]
        files = len({r["path"] for r in rows})
        print(f"{files} changed or affected file{'s' if files != 1 else ''} · "
              f"{len(attention)} item{'s' if len(attention) != 1 else ''} to review")
        if verbose:
            daily.display(rows)
        elif not attention:
            print("Current evidence covers the changed units." if not code else "Only waivers found.")
        else:
            compact(attention)
            if any(row.get("next")=="anyproof verify --run" for row in rows):
                print("Inspect cases with anyproof verify. For trusted code, run anyproof verify --run.")
            print("Use anyproof review --verbose to inspect individual claims.")
    return code
