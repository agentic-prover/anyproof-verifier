"""Read-only contract review and an isolated, solver-backed walkthrough."""
import argparse
import json
import shlex
import tempfile
from collections import Counter

from . import contracts
from .core import Project, require, digest
from .frontends import adapters

ACTIONS = {
    "refuted": "Inspect the counterexample and fix the code or review the requirement.",
    "failing": "Inspect the failed check and its log.",
    "stale": "Rerun the affected checks against the current source.",
    "unspecified": "State the expected behavior from the requirement.",
    "unchecked": "Attach a proof or run a reviewed test.",
    "review": "Read the verifier report.",
    "removed": "Confirm that removing this contracted unit was intentional.",
    "error": "Check the file and its stored contract.",
    "inferred": "Confirm the inferred rule against the requirement.",
}
ERRORS = (OSError, ValueError, TypeError, KeyError, AttributeError, RecursionError, IndexError)


def demo():
    claim = "(arg0 >= 5000 and result == 0) or (arg0 < 5000 and result == 499)"
    print("Free shipping starts at $50.00. Below that, shipping costs $4.99.")
    with tempfile.TemporaryDirectory(prefix="anyproof-") as root:
        db = Project(root, adapters())
        path = db.root / "checkout.py"
        for op in (">", ">="):
            expr = f"0 if cents {op} 5000 else 499"
            path.write_text(f"def shipping(cents: int) -> int:\n    return {expr}\n")
            report = db.check(path, {"shipping": claim})
            check = report["functions"]["shipping"]["checks"]["ensure " + claim]
            print(f"\n    return {expr}")
            if op == ">":
                require(check["status"] == "refuted", "expected a counterexample")
                cents = check["witness"]["cents"]
                fee = check["model_result"]
                require((cents, fee) == (5000, 499), "unexpected witness")
                print(f"Z3 found a bug. At ${cents/100:.2f} the customer pays ${fee/100:.2f} instead of $0.00.")
            else:
                require(check["status"] == "proved", "the fix did not verify")
                print("Z3 proved the rule in the integer model. Source correspondence remains unchecked.")
    print("\nTry anyproof status in your project or anyproof status FILE for one file.")
    return 0


def verdict(rows):
    states = {r["state"] for r in rows}
    runs = {r["pytest_run"]["status"] for r in rows if "pytest_run" in r}
    if "tests_failed" in runs or states & {"refuted", "failing"}:
        return 3
    if not rows or runs - {"tests_passed"} or states - {"checked", "waived"}:
        return 2
    return 0 if "checked" in states else 2


def scope_token(c, symbol, change):
    """A stale review command must not accept a later edit."""
    return digest(json.dumps([c["path"], c["sha256"], symbol, change], sort_keys=True).encode())[:24]


def inspect_units(db, name, idx):
    rows = []
    if not (db.root / db.relative(name)).exists() and name in idx.records:
        rows.append(dict(path=name, state="error", reason="Source file missing. Cannot check stored requirements."))
        view = dict(units={}, removed_contracts=contracts.removed_claims(idx.records[name], missing=True))
    else:
        c, _ = contracts.refresh(db, name, write=False, idx=idx)
        view = contracts.view(c, db, idx)
    for symbol, u in view["units"].items():
        clauses = u["clauses"]
        state = u["state"]
        if state == "checked" and any("confirm intent" in cl["origin"] for cl in clauses):
            state = "inferred"
        if u.get("example_conflict"):
            clauses.append(dict(kind="example", origin="literal example", text=u["example_conflict"],
                                evidence="refuted by integer model"))
        for boundary in u.get("boundaries", []):
            location = "line " + str(boundary.get("line", "?"))
            if boundary.get("source", name) != name:
                location = boundary["source"] + ":" + str(boundary.get("line", "?"))
            clauses.append(dict(kind="call", origin="callee contract",
                text=boundary["target"] + " requires " + boundary["requirement"],
                evidence=boundary["status"] + " at " + location,
                note=boundary["note"] + contracts.guard_message(boundary)))
        if u.get("translation_issue"):
            rows.append(dict(path=name, symbol=symbol, state="error", clauses=clauses,
                             reason=u["translation_issue"]))
        elif diff := u.get("inference_changes"):
            rows.append(dict(path=name, symbol=symbol, state=state, clauses=clauses,
                             inference_changes=diff, reason=diff[0]["message"]))
        elif changes := u.get("confirmation_changes"):
            row = dict(path=name, symbol=symbol, state=state, clauses=clauses,
                       reason=" ".join(dict.fromkeys(change["reason"] for change in changes)),
                       confirmation_changes=changes)
            if contracts.state(c["units"][symbol], check_scope=False) == "checked":
                row["scope_reviews"] = [
                    dict(rule=change["current"]["claim"], token=scope_token(c, symbol, change))
                    for change in changes]
            rows.append(row)
        else:
            rows.append(dict(path=name, symbol=symbol, state=state, clauses=clauses))
        if report := u.get("assertion_check"):
            rows[-1]["assertion_check"] = report
            if report["mismatched"]:
                rows[-1]["reason"] = report["message"]
        if report := u.get("docstring_check"):
            rows[-1]["docstring_check"] = report
            clauses.append(dict(kind="examples", origin="docstring", text=contracts.doc_summary(report),
                                evidence="static comparison only"))
    for symbol, claims in view.get("removed_contracts", {}).items():
        rows.append(dict(path=name, symbol=symbol, state="removed",
                         reason="Review callers before retiring this requirement or restoring the unit.",
                         clauses=[dict(cl, evidence="removed") for cl in claims]))
    require(rows, "no units found")
    return rows


def review(db, files):
    folder = contracts.folder(db)
    stored = []
    rows = []
    for f in sorted(folder.glob("*.json")):
        try:
            require(not f.is_symlink() and f.is_file() and f.stat().st_size < 4000000,
                    "unsafe or oversized record")
            name = db.relative(json.loads(f.read_bytes())["path"])
            require(contracts.file_for(db, name) == f, "unexpected record name")
            contracts.load(db, name)
            stored.append(name)
        except ERRORS as exc:
            rows.append(dict(path=f.name, state="error", reason=str(exc)[:160]))
    # Never build a partial dependency index from corrupt input.
    if rows:
        return rows
    from . import native
    history = native.pytest_history(db)
    idx = contracts.index(db)
    for name in sorted(set(files or [*stored, *history])):
        try:
            name = db.relative(name)
            items = inspect_units(db, name, idx)
            if name in history:
                items[0]["pytest_run"] = history[name]
            rows.extend(items)
        except ERRORS as exc:
            rows.append(dict(path=name, state="error", reason=str(exc)[:160]))
    from . import gate
    manifest = db.store/"team.json"
    if manifest.exists() or manifest.is_symlink():
        try:
            checks = gate.validate(gate.read(gate.safe(db.root,".anyproof/team.json")))
            for item in checks:
                if files and item["file"] not in files:
                    continue
                origin = "team:"+item["rule"]["id"]+":"+item["symbol"]
                if not any(r["path"]==item["file"] and any(cl["origin"]==origin for cl in r.get("clauses",[])) for r in rows):
                    rows.append(dict(path=item["file"],symbol=item["symbol"], state="unchecked",
                        reason="Pending team check · "+item["rule"]["description"]))
        except ERRORS as exc:
            rows.append(dict(path=".anyproof/team.json",state="error",reason=str(exc)))
    return rows


def display(rows):
    if not rows:
        print("No stored contracts here. Run anyproof status FILE or try anyproof demo.")
        return
    tested = {r["path"] for r in rows if "pytest_run" in r}
    counts = Counter(r["state"] for r in rows)
    print("AnyProof   " + "   ".join(f"{v} {k}" for k, v in sorted(counts.items())))
    for row in sorted(contracts.public_result(rows), key=lambda r: r["state"] not in ACTIONS):
        state = row["state"]
        label = row["path"] + (":" + row["symbol"] if "symbol" in row else "")
        print(f"\n{state.upper()}  {ascii(label)[1:-1]}")
        if "pytest_run" in row:
            print("  " + ascii(row["pytest_run"]["message"])[1:-1])
        if "reason" in row:
            print("  " + ascii(row["reason"])[1:-1])
        if row.get("assertion_check") and not row["assertion_check"]["mismatched"]:
            print("  " + ascii(row["assertion_check"]["message"])[1:-1])
        for cl in row.get("clauses", []):
            detail = f'{cl["kind"]} {cl["text"]}  [{cl["evidence"]}]'
            if "confirm intent" in cl["origin"]:
                detail = "Inferred rule (review intent) " + detail
            print("  " + ascii(detail)[1:-1])
            if cl.get("note"):
                print("  " + ascii(cl["note"])[1:-1])
            if cl.get("assurance"):
                a = cl["assurance"]
                print(f"  Model {a['model']} · translation {a['translation']} · certificate {a['certificate']} · end-to-end {a['end_to_end']}")
        if state in ACTIONS and not row.get("inference_changes"):
            if state == "unchecked" and row["path"] in tested:
                print("  Review the unchecked requirement separately from the file's test results.")
            else:
                print("  " + ACTIONS[state])
        for review in row.get("scope_reviews", []):
            command = shlex.join(["anyproof", "confirm", row["path"], row["symbol"], review["rule"],
                                  "--scope", review["token"]])
            if command.isprintable():
                print("  If the changed scope is intended, run " + command)
        if state == "inferred":
            for cl in row["clauses"]:
                if "confirm intent" in cl["origin"]:
                    command = shlex.join(["anyproof", "confirm", row["path"], row["symbol"], cl["text"]])
                    if command.isprintable():
                        print("  If correct, run " + command)


def confirm(db, path, symbol, text, scope=""):
    """Confirm the rule as reviewed, or explicitly accept a particular scope change."""
    name = db.relative(path)
    original = contracts.load(db, name)
    c, _ = contracts.refresh(db, name, write=False)
    unit = c["units"].get(symbol)
    require(unit and contracts.state(unit, check_scope=False) == "checked", "need a currently checked unit")
    matches = [cl for cl in unit["clauses"] if cl["kind"] == "ensures" and cl["text"] == text]
    require(len(matches) == 1, "no matching inferred rule, review anyproof status")
    clause = matches[0]
    if scope:
        require(any(change["id"] == clause["id"] and scope_token(c, symbol, change) == scope
                    for change in contracts.scope_changes(unit)), "scope changed, review anyproof status again")
    else:
        require(original is None or c["sha256"] == original["sha256"], "source changed, refresh and review first")
        require(clause["origin"] in ("name heuristic; confirm intent", "integer examples; confirm intent",
                                     "sum of helper outputs; confirm intent"),
                "no matching inferred rule, review anyproof status")
    require(contracts.load(db, name) == original, "contract changed during review")
    from . import recipes
    require(recipes.hash_file(db.root / name) == c["sha256"], "source changed during review")
    from . import examples
    examples.ensure_current(db, c)
    clause["origin"] = "confirmed via CLI"
    clause["confirmed_scope"] = contracts.confirmation_scope(unit, clause)
    contracts.store(db, c)
    from . import automatic
    automatic.settle(db, name)


def cli(argv):
    parser = argparse.ArgumentParser(prog="anyproof " + argv[0])
    if argv[0] == "demo":
        parser.parse_args(argv[1:])
        return demo()
    if argv[0] == "confirm":
        parser.description = "Confirm an inferred rule only after comparing it to the requirement."
        parser.add_argument("file")
        parser.add_argument("symbol")
        parser.add_argument("rule")
        parser.add_argument("--scope", default="", help="Accept only the change displayed by status")
        args = parser.parse_args(argv[1:])
        confirm(Project(".", adapters()), args.file, args.symbol, args.rule, args.scope)
        print("Rule confirmed. Existing evidence preserved.")
        return 0
    parser.description = "Review stored contracts or specified files without running project code or saving changes."
    parser.add_argument("files", nargs="*")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv[1:])
    try:
        rows = review(Project(".", adapters()), args.files)
    except ERRORS as exc:
        rows = [dict(path="project", state="error", reason=str(exc)[:160])]
    code = verdict(rows)
    if args.json:
        print(json.dumps(dict(exit_code=code, items=contracts.public_result(rows)), indent=2))
    else:
        display(rows)
    return code
