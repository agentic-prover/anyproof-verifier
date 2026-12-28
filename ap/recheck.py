"""Read-only project audit and explicit single-file proof renewal."""
import argparse
from collections import Counter
from importlib import metadata
import json
from pathlib import Path
import sys

from . import contracts, examples, kernel, recipes
from .core import digest, require

FORMAT = "anyproof-project-recheck-v1"
ERRORS = (OSError, ValueError, KeyError, TypeError, AttributeError, IndexError, RecursionError, OverflowError)


def verifier_identity():
    """A change detector for the installed proof path, not a trust anchor."""
    base = Path(__file__).resolve().parent
    files = {p.name: digest(p.read_bytes()) for ext in ("*.py", "*.lean") for p in sorted(base.glob(ext))}
    packages = {}
    for package in ("z3-solver", "tree-sitter", "tree-sitter-c", "tree-sitter-cpp",
                    "tree-sitter-java", "tree-sitter-rust"):
        try:
            packages[package] = metadata.version(package)
        except metadata.PackageNotFoundError:
            packages[package] = "missing"
    manifest = dict(files=files, python=sys.version, packages=packages,
                    lean=recipes.hash_file(kernel.LEAN) if kernel.LEAN.is_file() else "missing")
    return digest(json.dumps(manifest, sort_keys=True).encode())


def inventory(db):
    """Include malformed and missing inputs so dropping a record cannot improve coverage."""
    folder = contracts.folder(db)
    items = {}
    for p in sorted(folder.glob("*.json")):
        try:
            require(not p.is_symlink() and p.is_file() and p.stat().st_size < 4000000, "Unsafe contract record.")
            raw = p.read_bytes()
            c = json.loads(raw)
            name = db.relative(c["path"])
            require(contracts.file_for(db, name) == p and c["version"] == 1 and isinstance(c["units"], dict),
                    "Invalid contract identity.")
            tracked = {name}
            for unit in c["units"].values():
                tracked.update(db.relative(u["path"]) for u in unit.get("uses", []) if u.get("path"))
            if name.endswith(".py") and len(tracked) > 1:
                from . import finite_certificate
                for key in sorted(tracked):
                    if key.endswith(".py") and (db.root / key).is_file():
                        finite_certificate.check_module_path(db.root, key)
            hashes = {key: recipes.hash_file(db.root/key) if (db.root/key).is_file() else None
                      for key in sorted(tracked)}
            if name.endswith(".py") and contracts.role(name) == "code":
                hashes.update({k: digest(v) for k, v in examples.input_snapshot(db, name).items()})
            items[p.name] = dict(path=name, record=digest(raw), inputs=hashes)
        except ERRORS as exc:
            items[p.name] = dict(path=str(p.relative_to(db.root)), reason=str(exc)[:240])
    return items


def claim_key(path, kind, symbol, claim, rules):
    """The same text with a different meaning or input domain is a new obligation."""
    require(kind in contracts.CHECKED and all(isinstance(v, str) and v for v in (path, symbol, claim))
            and isinstance(rules, list) and all(isinstance(v, str) for v in rules),
            "Invalid claim identity in recheck report.")
    return path, kind, symbol, claim, tuple(rules)


def claims(rows):
    """Track each occurrence. Historical results never supply proof authority."""
    keys = Counter()
    for row in rows:
        results = row.get("results", [])
        require(isinstance(results, list), "Invalid file results in recheck report.")
        for r in results:
            # A function with no output claim has a separate diagnostic row.
            if "kind" not in r and "claim" not in r and r.get("status") == "unchecked":
                continue
            keys[claim_key(row["path"], r["kind"], r["symbol"], r["claim"], r["requires"])] += 1
    return keys


def previous_claims(old):
    """Carry unresolved omissions forward, including legacy return-only omissions."""
    rows = old["files"]
    require(old.get("format") == FORMAT and isinstance(rows, list) and old.get("records") == len(rows),
            "Invalid or incomplete previous report.")
    prior = claims(rows)
    verified = 0
    for row in rows:
        checked = sum(r.get("status") == "kernel_checked" for r in row.get("results", []))
        require(checked == row.get("checked", 0), "Inconsistent previous file count.")
        verified += checked
    require(verified == old.get("checked"), "Inconsistent previous project count.")
    legacy = old.get("missing", [])
    require(isinstance(legacy, list), "Invalid previous omissions.")
    if "missing_claims" in old:
        gaps = old["missing_claims"]
        require(isinstance(gaps, list) and legacy == [
            [g["path"], g["symbol"], g["claim"], g["requires"]] for g in gaps],
            "Inconsistent previous omissions.")
        for g in gaps:
            prior[claim_key(g["path"], g["kind"], g["symbol"], g["claim"], g["requires"])] += 1
    else:
        for path, symbol, claim, rules in legacy:
            prior[claim_key(path, "ensures", symbol, claim, rules)] += 1
    # A retained clause may already be listed as missing in this same report.
    # Keep it across later comparisons without counting the same loss twice.
    retained = Counter()
    for row in rows:
        for symbol, clauses in row.get("removed_contracts", {}).items():
            require(isinstance(clauses, list), "Invalid retained requirements.")
            rules = [c["text"] for c in clauses if c["kind"] == "requires"]
            for c in clauses:
                if c["kind"] != "requires":
                    retained[claim_key(row["path"], c["kind"], symbol, c["text"], rules)] += 1
    return prior | retained


def run(db, previous=None):
    report = dict(format=FORMAT, status="proof_withheld", end_to_end="not established",
                  checked=0, files=[], missing=[], missing_claims=[], counterexamples=0)
    try:
        engine = verifier_identity()
        start = inventory(db)
        report.update(verifier_sha256=engine, records=len(start))
        prior = Counter()
        if previous is not None:
            p = db.root / db.relative(previous)
            require(p.is_file() and p.stat().st_size <= 16000000, "Invalid previous report.")
            snapshot = p.read_bytes()
            old = json.loads(snapshot)
            prior = previous_claims(old)
            report["verifier_changed"] = engine != old["verifier_sha256"]
        rows = []
        for entry in start.values():
            name = entry["path"]
            if "reason" in entry:
                row = dict(status="proof_withheld", reason=entry["reason"])
            else:
                row = contracts.certify_file(db, name, exhaustive=True, expected_record=entry["record"])
                if "sha256" in row:
                    require(row["sha256"] == entry["inputs"][name],
                            "Checked source differs from project inventory. Discarding the run.")
            rows.append(dict(row, path=name))
        require(inventory(db) == start and verifier_identity() == engine,
                "Sources, examples, evidence or verifier changed during checking. Discarding the run.")
        if previous is not None:
            require(db.root / db.relative(previous) == p and p.is_file() and p.stat().st_size == len(snapshot)
                    and p.read_bytes() == snapshot, "Previous report changed. Discarding the run.")
        for row in rows:
            contracts.check_report_imports(db, row["path"], row.get("results", []))
        gaps = [dict(path=path, kind=kind, symbol=symbol, claim=claim, requires=list(rules))
                for path, kind, symbol, claim, rules in (prior - claims(rows)).elements()]
        missing = [[g["path"], g["symbol"], g["claim"], g["requires"]] for g in gaps]
        checked = sum(row.get("checked", 0) for row in rows)
        negative = sum(r.get("counterexample_check") == "kernel_checked"
                       for row in rows for r in row.get("results", []))
        complete = (checked > 0 and not missing and all(row["status"] == "all_claims_checked" for row in rows))
        report.update(files=rows, missing=missing, missing_claims=gaps, checked=checked, counterexamples=negative,
                      status="all_claims_checked" if complete else "partial" if checked else "proof_withheld")
        if not start:
            report["reason"] = "No stored contracts. Add a contract and its intended output first."
    except ERRORS as exc:
        report["reason"] = str(exc)[:240]
    return report


def renew(db, path):
    """Re-prove failed standalone Lean receipts and commit one file only after all pass."""
    import re
    from . import automatic, linked_return
    out = dict(status="proof_withheld", saved=False, renewed=0, end_to_end="not established")
    try:
        name = db.relative(path)
        out["path"] = name
        require(contracts.role(name) == "code", "Choose one program source file.")
        engine = verifier_identity()
        file = contracts.file_for(db, name)
        require(not file.is_symlink() and file.is_file() and file.stat().st_size < 4000000,
                "Expected a saved contract.")
        original = file.read_bytes()
        candidate = json.loads(original)
        expected_record = digest(original)
        view = contracts.load(db, name, expected_record=expected_record)
        require(view and not contracts.pending_replay(view), "Replay interrupted. Retry with Lean available.")
        require(file.read_bytes() == original, "Contract changed during replay. Retry.")
        with (db.root / name).open("rb") as stream:
            raw = stream.read(65537)
        require(len(raw) <= 65536 and digest(raw) == candidate["sha256"] == view["sha256"],
                "Source changed or too large. Review the current contract.")
        require(not examples.input_issue(db, view), "Examples changed. Review the contract.")
        changes = []
        for symbol, unit in view["units"].items():
            rules = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
            target = candidate["units"][symbol]
            for i, clause in enumerate(unit["clauses"]):
                prior = clause.get("evidence") or {}
                for key in ("evidence", "secondary"):
                    ev = clause.get(key) or {}
                    require(ev.get("fingerprint") not in ("stale-module", "stale-obligation")
                            and not (key == "secondary" and ev.get("fingerprint") == "certificate-replay-failed"),
                            "Source, obligation or secondary evidence changed. Review it separately.")
                if prior.get("fingerprint") != "certificate-replay-failed":
                    continue
                old_clause = target["clauses"][i]
                old = old_clause["evidence"]
                cert = old.get("certificate")
                require(isinstance(cert, dict), "Missing original certificate. Review the stored claim.")
                require(old.get("tool") == "lean-affine" and old.get("status") == "proved"
                        and old.get("fingerprint") == unit["fingerprint"]
                        and old.get("module_digest") == view["sha256"] and "witness" not in old
                        and old.get("obligation_sha256") == contracts.obligation(unit, clause)
                        and contracts.eligible_for_receipt(unit, clause, renew=True)
                        and not unit.get("uses") and cert.get("format") not in linked_return.FORMATS
                        and re.fullmatch("[0-9a-f]{64}", cert.get("theorem_sha256", "")),
                        "Only unchanged standalone Lean obligations can be renewed.")
                claim = clause["text"]
                result = contracts.source_proof(db, name, symbol, claim, rules, standalone_check=True,
                                                expected_record=expected_record)
                require(result.get("status") == "kernel_checked" and result.get("sha256") == view["sha256"]
                        and result.get("claim") == claim and result.get("requires") == rules
                        and not result.get("review_intent"), result.get("reason") or "Fresh proof unavailable.")
                fresh = contracts.compact_proof(result)
                require(fresh.get("format") == cert.get("format") and set(fresh) == set(cert)
                        and fresh["theorem_sha256"] != cert["theorem_sha256"]
                        and all(json.dumps(v, sort_keys=True) == json.dumps(cert[k], sort_keys=True)
                                for k, v in fresh.items() if k not in ("theorem_sha256", "feasible_input")),
                        "Certificate structure changed. Review the contract before saving.")
                contracts.attach(target, old_clause, "proved", "lean-affine")
                record = old_clause["evidence"]
                record.update(module_digest=view["sha256"], certificate=fresh)
                contracts.restore_lean(raw, name, view["sha256"], symbol, target, old_clause, record, candidate, db=db)
                changes.append(dict(symbol=symbol, claim=claim, requires=rules,
                                    previous=cert["theorem_sha256"], current=fresh["theorem_sha256"]))
        require(changes, "No eligible stale Lean proofs. No changes made.")
        require(contracts.load(db, name, expected_record=expected_record) == view and not examples.input_issue(db, view)
                and verifier_identity() == engine and db.relative(name) == name,
                "Verification inputs changed. Retry.")
        require(len(json.dumps(candidate, indent=1)) + 1 < 4000000, "Contract too large.")
        contracts.store(db, candidate, expected_snapshot=original)
        out.update(status="renewed", saved=True, renewed=len(changes), results=changes)
        try:
            automatic.settle(db, name)
        except ERRORS:
            out["queue_warning"] = "Evidence saved. Refresh the verification queue."
    except ERRORS + (SyntaxError, ImportError) as exc:
        out["reason"] = str(exc)[:260] or "Could not renew the stored certificates."
    return out


def cli(db, argv):
    p = argparse.ArgumentParser(prog="anyproof recheck", description="Recheck all stored contracts without running project code.")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--renew", metavar="FILE", help="Re-prove stale Lean claims and save only if all replacements check")
    mode.add_argument("--previous", help="Compare with an earlier local recheck JSON report")
    p.add_argument("--json", action="store_true")
    args = p.parse_args(argv)
    if args.renew is not None:
        r = renew(db, args.renew)
        if args.json:
            print(json.dumps(r, indent=2))
        elif r["saved"]:
            print(f"Renewed {r['renewed']} Lean proofs for {r['path']}. Source and requirements unchanged.")
            for row in r["results"]:
                print(" ", row["symbol"], row["claim"], "under", row["requires"])
            print("End-to-end correctness is not established.")
        else:
            print("No changes saved.", r["reason"])
        return 0 if r["saved"] else 2
    r = run(db, args.previous)
    if args.json:
        print(json.dumps(r, indent=2))
    else:
        print(f"{r['checked']} kernel-checked claims, {r['counterexamples']} kernel-checked counterexamples.")
        if r.get("verifier_changed"):
            print("Verifier changed. All evidence was recomputed.")
        for row in r["files"]:
            print(row["path"], row["status"], row.get("reason", ""))
            for symbol, clauses in row.get("removed_contracts", {}).items():
                for clause in clauses:
                    print("  Removed function", symbol, clause["kind"], clause["text"])
            for claim in row.get("results", []):
                if claim["status"] != "kernel_checked" or claim.get("review_intent"):
                    print(" ", claim["symbol"], claim.get("reason") or "Review inferred intent.", claim.get("claim", ""))
        for gap in r["missing_claims"]:
            print("Missing or changed since previous report:", gap["path"], gap["symbol"],
                  gap["kind"], gap["claim"], "under", gap["requires"])
        print(r.get("reason", "Only saved claims under their listed assumptions. End-to-end correctness is not established."))
    return 0 if r["status"] == "all_claims_checked" else 2
