"""Session-scoped edit detection and durable project verification work."""

import fcntl
import json
import os
import stat
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

from . import bindings, contracts, generate, planner, recipes
from .core import digest, summary

EXCLUDE = {
    ".git",
    ".hg",
    ".svn",
    ".venv",
    "venv",
    "__pycache__",
    "node_modules",
    ".anyproof",
    ".tox",
    ".cache",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".gradle",
    ".next",
    ".idea",
    ".DS_Store",
}
DIRECT = {"Write", "Edit", "MultiEdit", "NotebookEdit"}
IGNORE = {
    ".png",
    ".jpg",
    ".jpeg",
    ".gif",
    ".pdf",
    ".zip",
    ".pyc",
    ".class",
    ".o",
    ".so",
    ".dylib",
    ".woff",
    ".woff2",
    ".mp4",
    ".mp3",
    ".lock",
}
WORKFLOW = """AnyProof automatic verification is active. After editing, first call contract(path) and specify_contract for unspecified units using expected_sha256 from contract. A standalone check leaves the stored contract empty. For edits use certify_contract(path) without standalone after recording intended behavior. Report solver results only as model evidence. For each unchecked output with certify_args, call certify_contract with those exact arguments once. When updating contracts for a code change, call save_contract_proof once for each kernel_checked output with save_args using those exact arguments. Never save during a read-only review. Report any remaining gaps. Report each checked claim with its assumptions, review inferred intent and disclose unchecked claims. Never claim unconditional or end-to-end verification. No user command is needed. Every program file you change gets a proof contract under .anyproof/contracts with one entry per function, method or file. Call contract(path), then for each unspecified unit in edit_scope use specify_contract with requires, ensures, effects and raises taken from the request and callers, never copied from the implementation. For exact integer arithmetic prefer an executable equality such as result == 60 * hours + minutes when the requirement gives the conversion. Use waive_contract only for units with no behaviour worth stating. Contracts are written for whoever uses the code later, in any language: keep clauses to parameter names, result and neutral notation. Before you call or compose existing code, call use_contract(name): establish what it requires at your call site and rely only on guarantees with current evidence. All contracts are published in .anyproof/CONTRACTS.md. Then attach evidence: contract_check for Python expression clauses, or create_check with clauses=[ids] for a native harness. Follow the anyproof:verify workflow before finishing. Inspect verification_work, requirements, callers and existing tests. Reuse suitable project checks. If missing, derive a meaningful claim, use create_check to save a minimal native harness and recipe under .anyproof/ when permitted, and run it. Use plan_verification. When requires_execution is false, report the returned evidence directly. Otherwise use run_verification for permitted built-in checks. For use_cli inspect the command then pass cli_args safely to the plugin ap.sh via normal Bash permissions. Report actual failures and unresolved coverage. Do not weaken baselines, bypass permissions, execute untrusted code, or modify unrelated files. Skip non-program files and avoid recursively verifying verification artifacts."""


REMINDER = "AnyProof checked this change. Give each affected unspecified unit a contract (contract, specify_contract, waive_contract), attach evidence (contract_check, create_check, run_verification) and report what stays open."


def cache(db):
    path = Path(
        os.environ.get("ANYPROOF_HOME", Path.home() / ".cache" / "anyproof-v1")
    ).expanduser() / digest(os.fsencode(db.root))
    path.mkdir(parents=True, mode=0o700, exist_ok=True)
    return path


def load(path, default):
    if not path.exists():
        return default
    return json.loads(path.read_bytes())


def save(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", delete=False) as f:
        json.dump(data, f)
    os.replace(f.name, path)


@contextmanager
def lock(root):
    with (root / "lock").open("a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def itemfile(db, name):
    return cache(db) / ("task-" + digest(os.fsencode(name)) + ".json")


def feedback_digest(db, current):
    """Ignore timestamps, but bind displayed evidence to its inputs and result."""
    data = []
    for symbol, unit in sorted(current["units"].items()):
        claims = []
        for clause in unit["clauses"]:
            ev = clause.get("evidence") or {}
            claims.append((clause["id"], clause["kind"], clause["text"], clause["origin"],
                           ev.get("fingerprint"), ev.get("status"), ev.get("tool"), ev.get("note"),
                           ev.get("certificate"), ev.get("module_digest"), clause.get("confirmed_scope")))
        if unit.get("docstring_check"):
            data.append((symbol, unit["docstring_check"]))
        data.append((symbol, unit["fingerprint"], contracts.state(unit), claims,
                     unit.get("boundaries"), unit.get("example_conflict"), unit.get("translation_issue")))
    if current.get("removed"):
        data.append(contracts.removed_claims(current))
    if current.get("example_inputs"):
        data.append(("example_inputs", current["example_inputs"]))
    return digest(json.dumps(data, sort_keys=True).encode())


def cached_inputs_match(db, row, idx, live):
    name = db.relative(row["path"])
    if name not in live:
        live[name] = recipes.hash_file(db.root / name)
    if live[name] != row.get("sha256"):
        return False
    current = idx.records.get(name)
    if not current or current.get("sha256") != live[name] or row.get("feedback_digest") != feedback_digest(db, current):
        return False
    return dependencies_match(db, current, idx, live)


def dependencies_match(db, current, idx, live):
    for unit in current["units"].values():
        for use in unit.get("uses", []):
            key = (use["path"], use["unit"])
            if use.get("normal_return_sha"):
                if recipes.hash_file(db.root / db.relative(key[0])) != use["normal_return_sha"]:
                    return False
                continue
            target = idx.nodes.get(key)
            if not target:
                return False
            _, face, _ = contracts.dependency_snapshot(idx, *key, target, db, live)
            if face != use.get("face"):
                return False
    return True


def unseen_change(db, name, record, idx, live):
    """Check durable inputs without running project code or writing a new verification result."""
    try:
        if name not in live:
            live[name] = recipes.hash_file(db.root / db.relative(name))
        if live[name] != record.get("sha256"):
            return "Source changed since verification."
        from . import examples
        if issue := examples.input_issue(db, record):
            return issue
        if any((cl.get(key) or {}).get("fingerprint") == "certificate-replay-failed"
               for u in record["units"].values() for cl in u["clauses"]
               for key in ("evidence", "secondary")):
            return "Stored certificate failed independent replay."
        if not dependencies_match(db, record, idx, live):
            return "A tracked dependency changed since verification."
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        return "Cannot validate current verification inputs."


def assertion_feedback(db, row, idx=None):
    """Recompute diagnostics on demand even before a test has its own contract."""
    name = row.get("path", "")
    if (not contracts.enabled() or not name.endswith(".py") or contracts.role(name) != "test"
            or row.get("stale") or not row.get("sha256")):
        return
    from . import examples
    try:
        reports = examples.assertion_reports(db, row, idx)
    except (ValueError, OSError, RecursionError, TypeError, KeyError):
        row.update(attention=True, stale=True, evidence={},
                   details=["Could not refresh test comparisons. Review the current inputs."])
        return
    if reports:
        row["assertion_checks"] = reports
        for symbol, report in reports.items():
            if report["mismatched"]:
                row["attention"] = True
                row.setdefault("open_units", {})[symbol] = "refuted"
                row.setdefault("details", []).insert(0, report["message"])


def work(db, limit=30, offset=0):
    root = cache(db)
    files = sorted(
        root.glob("task-*.json"), key=lambda p: p.stat().st_mtime_ns, reverse=True
    )
    rows = [load(f, {}) for f in files]
    idx, live = None, {}
    for row in rows:
        if not row.get("contract"):
            continue
        issue = None
        try:
            if idx is None:
                idx = contracts.index(db)
            from . import examples
            if current := idx.records.get(row["path"]):
                issue = examples.input_issue(db, current)
            if not issue and cached_inputs_match(db, row, idx, live):
                continue
        except (OSError, ValueError, TypeError, KeyError, RecursionError):
            pass
        # Never rewrite history from a read-only query. The next check rebuilds the row.
        row.update(attention=True, stale=True, evidence={}, open_units={}, review_intent=[],
                   details=[(issue or "Source, contract or verification inputs changed or are unavailable.") +
                            " Refresh contract(path) before relying on previous results."])
        for field in ("contract_message", "example_messages", "covered_by_proof", "contract_failures"):
            row.pop(field, None)
    # A fresh session has no task cache. Recover obligations without replaying old proof labels.
    by_path = {row.get("path"): row for row in rows}
    if idx is None:
        idx = contracts.index(db)
    # Keep one task per already-stale caller, listing uncached affected inputs
    # under that task. Unrelated edits still get their own queue entries.
    covered = {}
    todo = [(row["path"], row) for row in rows if row.get("stale") and row.get("path") in idx.records]
    while todo:
        path, owner = todo.pop()
        for unit in idx.records[path]["units"].values():
            for use in unit.get("uses", []):
                dep = use["path"]
                if dep in idx.records and dep not in by_path and dep not in covered:
                    covered[dep] = owner
                    todo.append((dep, owner))
    for name, record in idx.records.items():
        try:
            missing = not (db.root / db.relative(name)).exists()
        except (ValueError, OSError):
            missing = True
        existing = by_path.get(name)
        if not missing and not (existing or {}).get("contract"):
            reason = unseen_change(db, name, record, idx, live)
            if not reason:
                pending = {symbol: state for symbol, state in contracts.open_units(record).items()
                           if state in ("refuted", "failing", "stale", "review", "unchecked")}
                if pending:
                    if existing is None:
                        existing = by_path[name] = dict(path=name, remaining=[], details=[], evidence={})
                        rows.append(existing)
                    existing.update(attention=True, open_units=pending)
                    failures = {s: state for s, state in pending.items() if state in ("refuted", "failing")}
                    if failures:
                        existing["contract_failures"] = failures
                    existing.setdefault("details", []).append("Stored requirements need attention. " +
                        ", ".join(f"{symbol} ({state})" for symbol, state in sorted(pending.items())))
            else:
                if name in covered:
                    owner = covered[name]
                    owner.setdefault("affected_inputs", []).append(name)
                    owner["details"].append(f"{name}: {reason}")
                else:
                    if existing is None:
                        existing = by_path[name] = dict(path=name, remaining=[])
                        rows.append(existing)
                    existing.update(attention=True, stale=True, evidence={}, open_units={}, review_intent=[],
                                    details=[reason + " Refresh contract(path) before relying on previous results."])
        if (not missing and existing and existing.get("stale") and live.get(name) == record.get("sha256")
                and any(e.get("tool") == "lean-affine" and e.get("fingerprint") == "certificate-replay-failed"
                        for unit in record["units"].values() for clause in unit["clauses"]
                        if (e := clause.get("evidence")))):
            existing["renewal"] = {"path": name}
            existing["details"].insert(0, "Review the stored claims. For unchanged standalone code, "
                "renew_contract_proofs(path) can re-prove and save failed Lean receipts together.")
        if not missing and existing and not existing.get("stale"):
            for symbol, state in existing.get("open_units", {}).items():
                if state != "stale" or symbol not in record["units"]:
                    continue
                if diff := contracts.inference_changes(record, symbol):
                    existing.setdefault("inference_changes", {})[symbol] = diff
                    message = diff[0]["message"]
                    if not any(message in line for line in existing.get("details", [])):
                        existing.setdefault("details", []).append(message)
        if not missing and not record.get("removed"):
            continue
        claims = contracts.removed_claims(record, missing)
        if not claims:
            continue
        row = by_path.get(name)
        if row is None:
            row = dict(path=name, details=[], evidence={}, open_units={}, remaining=[])
            rows.append(row)
        if missing:
            row.update(evidence={}, open_units={}, details=[], review_intent=[])
        row.update(attention=True, removed_contracts=claims)
        row.setdefault("open_units", {}).update(dict.fromkeys(claims, "removed"))
        if not row.get("contract_message"):
            row["details"].append("Review removed units with retained clauses: " + ", ".join(sorted(claims)))
    from . import native
    for name, run in native.pytest_history(db).items():
        row = by_path.get(name)
        if row is None:
            row = dict(path=name, attention=False, remaining=[], details=[], evidence={})
            rows.append(row)
        row["pytest_run"] = run
        row.setdefault("details", []).append(run["message"])
        if run["status"] != "tests_passed":
            row["attention"] = True
    for row in rows:
        assertion_feedback(db, row, idx)
        if not row.get("stale") and "unchecked" in row.get("open_units", {}).values():
            # Summarize the saved record only. Never infer a verdict from a missing entry.
            row["evidence_note"] = (
                "Unchecked means at least one claim has no saved evidence. "
                "On-demand proofs are read-only. Use plan_verification to check a claim again. "
                "A missing record does not mean the proof failed."
            )
            row.setdefault("details", []).append(row["evidence_note"])
    rows.sort(key=lambda r: not r.get("attention"))
    return dict(
        total=len(rows),
        attention=sum(bool(r.get("attention")) for r in rows),
        items=rows[max(0, offset) : max(0, offset) + max(1, min(100, limit))],
    )


def focused_contract(db, current):
    """A transient edit view. Never discard stored obligations or claim coverage."""
    from . import review
    name = current["path"]
    candidates = {s for s, u in current["units"].items()
                  if not u["clauses"] and not u.get("boundaries") and not u.get("translation_issue")
                  and contracts.state(u) == "unspecified"}
    if (not candidates or not name.endswith(".py") or not (db.root / ".git").exists()
            or (db.store / "team.json").exists()):
        return current
    try:
        revision = review.baseline(db.root, None)
        excluded = candidates & review.unchanged_units(db, name, revision)
        if excluded and recipes.hash_file(db.root / db.relative(name)) == current["sha256"]:
            return dict(current, units={s: u for s, u in current["units"].items() if s not in excluded})
    except (OSError, ValueError, RecursionError):
        pass
    return current


def contract_feedback(db, row, current, changes=None):
    """Update the hook and MCP view from the same contract, retaining independent diagnostics."""
    row["feedback_digest"] = feedback_digest(db, current)
    row["removed_contracts"] = contracts.removed_claims(current)
    row.get("contract_changes", {}).pop("removed", None)
    row["review_intent"] = [symbol for symbol, unit in current["units"].items()
                            if not unit.get("waived") and (contracts.scope_changes(unit) or any(
                                "confirm intent" in cl["origin"] for cl in unit["clauses"]))]
    if changes is not None:
        row["contract_changes"] = {k: v for k, v in changes.items() if v}
    for line in row.pop("example_messages", []):
        if line in row["details"]:
            row["details"].remove(line)
    evidence = row.setdefault("evidence", {})
    for key in list(evidence):
        if key.startswith("batch:"):
            # Clean old rows written before batch diagnostics were refreshed on specification.
            prefix = key.split(":", 2)[1]
            claim = evidence[key].get("claim", "")
            row["details"][:] = [line for line in row["details"] if not any(
                line.startswith(f"{prefix} {label} rule {claim} [") for label in ("Inferred", "Confirmed"))]
        if key.startswith(("examples:", "batch:")):
            del evidence[key]
    for symbol, unit in current["units"].items():
        for clause in unit["clauses"]:
            e = clause.get("evidence") or {}
            if (e.get("tool") not in ("z3-examples", "z3-batch") or e.get("fingerprint") != unit["fingerprint"]
                    or e.get("module_digest") != current["sha256"]):
                continue
            label = "Inferred" if "confirm intent" in clause["origin"] else "Specified"
            status = "model proved" if e["status"] == "proved" else e["status"]
            line = f"{symbol} {label} rule {clause['text']} [{status}]. {e['note']}"
            confidence = contracts.assurance(e, current["sha256"], symbol, clause["text"])
            if confidence:
                line += (" Translation validated by an independently replayable certificate."
                         if confidence["translation"] == "validated" else
                         " Source certificate checked separately. Translation not established."
                         if confidence["certificate"] == "checked" else " Translation not independently validated.")
            row.setdefault("example_messages", []).append(line)
            row["details"].append(line)
            family = "batch" if e["tool"] == "z3-batch" else "examples"
            evidence[f"{family}:{symbol}:{clause['id']}"] = dict(status=e["status"], claim=clause["text"], assurance=confidence)
    previous = row.get("contract_message")
    if previous and previous in row["details"]:
        row["details"].remove(previous)
    scoped = focused_contract(db, current)
    row["open_units"] = contracts.open_units(scoped)
    count = len(current["units"]) - len(scoped["units"])
    row["unchanged_unspecified_count"] = count
    row["contract_message"] = contracts.headline(scoped, row.get("contract_changes"))
    if count:
        row["contract_message"] += f" Outside this edit: {count} unchanged units without contracts. See full file status."
    row["details"].insert(0, row["contract_message"])
    return scoped


def settle(db, name):
    """Recompute whether a file still needs attention after contract or evidence changes."""
    if contracts.role(name) == "test" and name.endswith(".py"):
        from . import examples
        for source in sorted(examples.affected(db, {name})):
            if (contracts.role(source) == "code" and eligible(source)
                    and (db.root / db.relative(source)).is_file()):
                contracts.refresh(db, source)
                settle(db, source)
    scoped = None
    file = itemfile(db, name)
    with lock(cache(db)):
        row = load(file, {})
        current = contracts.load(db, name)
        if current:
            pending = contracts.open_units(current)
            failures = {k: v for k, v in pending.items() if v in ("refuted", "failing")}
            follow_up = any(state in ("stale", "review", "removed") for state in pending.values())
            inferred = any("confirm intent" in cl["origin"] for unit in current["units"].values()
                           if not unit.get("waived") for cl in unit["clauses"])
            if not row and (failures or follow_up or inferred):
                row = dict(path=name, contract_only=True, remaining=[], details=[], evidence={})
            if row:
                row["contract"] = contracts.file_for_name(name)
                if failures:
                    row["contract_failures"] = failures
                else:
                    row.pop("contract_failures", None)
                if row.get("contract_only") and not row.get("sha256"):
                    row.update(updated=time.time(), sha256=current["sha256"])
                if row.get("sha256") != current["sha256"]:
                    # A direct refresh may race ahead of the edit hook. Do not imply
                    # that old test results or standalone checks apply to new bytes.
                    row.update(sha256=current["sha256"], updated=time.time())
                    row["details"] = ["Source changed. Previous tests no longer apply."]
                    row["remaining"] = sorted(set(row.get("remaining", [])) |
                                              {r["id"] for r in recipes.catalog(db, name)})
                    if Path(name).suffix in db.backends and db.record(name).exists():
                        baseline = db.check(name)
                        row["regression"] = bool(baseline["regressions"])
                        row["baseline_incomplete"] = baseline["status"] != "checked"
                        row["details"].append(summary(baseline)[:2100])
                    row.pop("contract_changes", None)
                    row.pop("covered_by_proof", None)
                    unresolved = set(row.get("unresolved_checks", []))
                    for key, result in row.get("evidence", {}).items():
                        if key.startswith("recipe:") and result.get("status") not in contracts.PASS:
                            unresolved.add(":".join(key.split(":", 2)[:2]))
                    row["unresolved_checks"] = sorted(unresolved)
                    row["evidence"] = {}
                scoped = contract_feedback(db, row, current)
        if not row:
            return
        row["attention"] = needs(db, row, scoped)
        save(file, row)


def needs(db, row, scoped=None):
    return bool(
        row.get("remaining")
        or row.get("unresolved_checks")
        or row.get("contract_failures")
        or row.get("regression")
        or row.get("removed_contracts")
        or row.get("baseline_incomplete")
        or row.get("infrastructure_changed")
        or any(
            x["status"] not in ("proved", "tests_passed", "no_counterexample_reported")
            for x in row.get("evidence", {}).values()
        )
        or (contracts.open_units(scoped) if scoped is not None else
            row.get("contract") and contracts.is_open(db, row["path"]))
    )


def record(db, report):
    """Only actual executions can update the queue. Never mark a test as a proof."""
    p = report["plan"]
    if not report["attempts"]:
        return
    last = report["attempts"][-1]
    step = next((t for t in p["steps"] if t["tool"] == last["tool"]), {})
    try:
        contracts.bind(
            db,
            p,
            report["status"],
            last["tool"],
            step.get("clauses", []),
            str(last.get("obligation", "")),
            contracts.verdicts(last.get("stdout")) if step.get("clauses") else None,
        )
    except (OSError, ValueError, KeyError, TypeError):
        pass
    scoped = None
    file = itemfile(db, p["path"])
    with lock(cache(db)):
        row = load(file, {})
        if not row or row.get("sha256") != p["sha256"]:
            return
        outcome = report["status"]
        tool = report["attempts"][-1]["tool"]
        if tool.startswith("recipe:"):
            step = next(t for t in p["steps"] if t["tool"] == tool)
            history = cache(db) / ("observed-" + digest(tool.encode()) + ".json")
            current = dict(
                recipe=step["recipe_sha256"],
                fixed={k: v for k, v in step["inputs"].items() if k != p["path"]},
            )
            previous = load(history, None)
            if previous and previous != current:
                row["infrastructure_changed"] = True
                row["details"].append(
                    "Verifier inputs differ from first successful test. Review before relying on it."
                )
            elif not previous and outcome == "tests_passed":
                save(history, current)
        row.setdefault("evidence", {})[tool + ":" + p["symbol"]] = dict(
            status=outcome, claim=p["claim"], plan_id=p.get("plan_id")
        )
        if outcome in ("proved", "tests_passed", "no_counterexample_reported"):
            row["remaining"] = [t for t in row.get("remaining", []) if t != tool]
            if tool in row.get("unresolved_checks", []):
                row["unresolved_checks"].remove(tool)
        if row.get("contract"):
            current = contracts.load(db, p["path"])
            if current and current["sha256"] == row.get("sha256"):
                scoped = contract_feedback(db, row, current)
        row["attention"] = needs(db, row, scoped)
        save(file, row)


def meta(path):
    s = path.lstat()
    if stat.S_ISREG(s.st_mode):
        return [s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_ino]


SECRET_SUFFIXES = {".pem", ".key", ".p12", ".pfx", ".keystore", ".jks"}


def secret_like(name):
    """Files that commonly hold credentials are never opened or hashed."""
    low = Path(name).name.lower()
    return (low.startswith(".env") or low.startswith("id_rsa") or low.startswith("id_ed25519")
            or low in ("credentials.json", ".netrc", ".npmrc", ".pypirc") or Path(low).suffix in SECRET_SUFFIXES)


def eligible(name):
    p = Path(name)
    return (not EXCLUDE.intersection(p.parts) and p.suffix.lower() not in IGNORE
            and not secret_like(name))


def container(root):
    """True for a folder that holds several separate projects and is not one itself.
    Scanning it would attribute other projects' activity to this session."""
    if (root / ".git").exists():
        return False
    found = 0
    try:
        for child in root.iterdir():
            if child.is_dir() and not child.is_symlink() and (child / ".git").exists():
                found += 1
                if found >= 2:
                    return True
    except OSError:
        return False
    return False


FRESH = 2_000_000_000       # nanoseconds: the coarsest clock of a common file system


def snapshot(path, previous=None, budget=None):
    """Use metadata as a fast path, and content to distinguish touches from edits."""
    current = meta(path)
    if not current:
        return None
    if previous and previous[:4] == current and len(previous) == 5:
        return previous
    if current[0] <= 1048576 and (budget is None or current[0] <= budget[0]):
        if budget is not None:
            budget[0] -= current[0]
        with path.open("rb") as stream:
            data = stream.read(current[0] + 1)
        if len(data) == current[0] and meta(path) == current:
            current.append(digest(data))
            if time.time_ns() - max(current[1], current[2]) < FRESH:
                # The next write may carry the same times: no change time is noted, so the content is read again.
                current[2] = None
    return current


def same_content(old, new):
    """Compare two snapshots. Hashes decide when both exist. When either side
    was not hashed (size or budget), only size and modification time count:
    change time and inode move without any edit on synced or copied trees."""
    if old == new:
        return True
    if not old or not new:
        return False
    if len(old) == len(new) == 5:
        return old[4] == new[4]
    return old[:2] == new[:2]


def scan(db, deadline, previous=None):
    if db.root in (Path.home().resolve(), Path(db.root.anchor)) or container(db.root):
        return {}
    seen = {}
    budget = [32 * 1024 * 1024]
    previous = previous or {}

    def fail(exc):
        raise exc

    for base, dirs, files in os.walk(db.root, onerror=fail):
        if time.monotonic() > deadline:
            raise TimeoutError("snapshot time budget exceeded")
        dirs[:] = [
            d for d in dirs if d not in EXCLUDE and not (Path(base) / d).is_symlink()
        ]
        for f in files:
            p = Path(base) / f
            name = str(p.relative_to(db.root))
            if not eligible(name):
                continue
            try:
                value = snapshot(p, previous.get(name), budget)
            except FileNotFoundError:
                continue
            if value:
                seen[name] = value
    return seen


def covered_generated(db, current, record, previous):
    """Only a pristine, unpinned generated search with current proofs is redundant."""
    from . import contract_harness
    if record.get("generated") is not True or not record.get("clauses"):
        return False
    key = record["id"]
    label = key.removeprefix("recipe:")
    pinned = bindings.directory(db) / (label + ".json")
    if pinned.exists() or pinned.is_symlink() or previous.get("infrastructure_changed"):
        return False
    if key in previous.get("unresolved_checks", []):
        return False
    for tool, result in previous.get("evidence", {}).items():
        if tool.startswith(key + ":") and result.get("status") not in contracts.PASS:
            return False
    unit = current["units"].get(record["symbol"])
    if not unit or unit.get("waived"):
        return False
    proved = {cl["id"] for cl in unit["clauses"] if cl["kind"] == "ensures"
              and (e := cl.get("evidence")) and e["status"] == "proved"
              and e["tool"] == "z3-compose" and e["fingerprint"] == unit["fingerprint"]
              and e.get("module_digest") == current["sha256"]
              and contracts.assurance(e, current["sha256"], record["symbol"], cl["text"]).get("certificate") == "checked"}
    if not set(record["clauses"]) <= proved:
        return False
    code, data, _ = contract_harness.render(db, current, record["symbol"])
    if label != Path(data["harness"]).stem or data != {
            k:v for k,v in record.items() if k not in ("id", "recipe_sha256")}:
        return False
    harness = db.root / db.relative(data["harness"])
    if recipes.hash_file(harness) != digest(code.encode("utf8")):
        return False
    history = load(cache(db) / ("observed-" + digest(key.encode()) + ".json"), None)
    return not history or history == dict(recipe=record["recipe_sha256"],
        fixed={data["harness"]: digest(code.encode("utf8"))})


def inspect_change(db, name, deadline):
    path = db.root / name
    row = dict(
        path=name,
        attention=True,
        remaining=[],
        evidence={},
        details=[],
        updated=time.time(),
    )
    if not path.is_file():
        row["details"].append("Removed. Check callers and existing guarantees.")
        return row
    db.relative(path)
    with path.open("rb") as f:
        buf = f.read(65537)
    if b"\0" in buf[:4096]:
        return None
    row["sha256"] = recipes.hash_file(path)
    if (db.store / "team.json").is_file():
        from . import gate
        try:
            team = gate.validate(gate.read(gate.safe(db.root, ".anyproof/team.json")))
            matches = [i["rule"]["id"] for i in team if i["file"] == name]
            if matches:
                row["details"].append("Team cases pending: " + ", ".join(matches) +
                    ". Inspect anyproof verify and run anyproof verify --run only for trusted code.")
        except (OSError, ValueError, TypeError, RecursionError):
            row["details"].append("Review invalid .anyproof/team.json.")
    records = list(recipes.catalog(db, name))
    row["remaining"] = [r["id"] for r in records]
    checked = set()
    kind = contracts.role(name)
    tracked = contracts.enabled() and kind == "code"
    changes = None
    if tracked:
        current, changes = contracts.refresh(db, name)
        previous = load(itemfile(db, name), {})
        unresolved = set(previous.get("unresolved_checks", []))
        for tool, result in previous.get("evidence", {}).items():
            if tool.startswith("recipe:") and result.get("status") not in contracts.PASS:
                unresolved.add(":".join(tool.split(":", 2)[:2]))
        if unresolved:
            row["unresolved_checks"] = sorted(unresolved)
            missing = unresolved.difference(row["remaining"])
            if missing:
                row["details"].append("Previously unsuccessful checks are missing or invalid. "
                                      "Restore and review before rerunning " + ", ".join(sorted(missing)))
        for record in records:
            try:
                redundant = covered_generated(db, current, record, previous)
            except (OSError, ValueError, KeyError, TypeError, SyntaxError, StopIteration, RecursionError):
                redundant = False
            if redundant:
                row["remaining"].remove(record["id"])
                row.setdefault("covered_by_proof", []).append(record["id"])
                row["details"].append(record["id"] + " already covered by current proofs. No search executed.")
        for symbol, unit in current["units"].items():
            for clause in unit["clauses"]:
                evidence = clause.get("evidence") or {}
                if evidence.get("tool") in ("z3-limit", "z3-range", "ts-guard", "z3-affix") and evidence["fingerprint"] == unit["fingerprint"]:
                    label = "Inferred" if "confirm intent" in clause["origin"] else "Confirmed"
                    row["details"].append(f"{symbol} {label} rule {clause['text']} [model {evidence['status']}]. {evidence['note']}")
                    key = evidence["tool"][3:] + ":" + symbol
                    row["evidence"][key] = dict(status=evidence["status"], claim=clause["text"])
        row["contract"] = contracts.file_for_name(name)
    elif kind == "data" and not records:
        row.update(attention=False, settled=True)
        row["details"].append("Data or documentation file. No contract.")
        return row
    elif kind == "test":
        if contracts.enabled() and name.endswith(".py") and len(buf) <= 65536:
            test_contract, _ = contracts.refresh(db, name, write=False)
            if any(u.get("boundaries") for u in test_contract["units"].values()):
                contract_feedback(db, row, test_contract)
                row["contract_failures"] = {s: v for s, v in row["open_units"].items()
                                            if v in ("refuted", "failing")}
        row["details"].append(
            "Test file. Bind it to the clauses it checks with create_check clauses=[ids]."
        )
    if row["remaining"]:
        row["details"].append("Reuse project checks through normal Bash permissions: "
                              + ", ".join(row["remaining"]))
    if path.suffix in db.backends:
        result = db.check(name)
        row["details"].append(summary(result)[:2100])
        row["regression"] = bool(result["regressions"])
        for symbol, info in result["functions"].items():
            facts = [
                k for k, v in info.get("checks", {}).items() if v["status"] == "proved"
            ]
            if facts:
                row["evidence"]["z3:" + symbol] = dict(status="proved", claims=facts)
                checked.add(symbol)
        row["baseline_incomplete"] = bool(
            result["pinned"] and result["status"] != "checked"
        )
        if result["status"] == "checked" and result["pinned"] and not records:
            row["attention"] = False
    if len(buf) <= 65536 and any(a.supports(path) for a in planner.ADAPTERS):
        src = buf.decode("utf8")
        targets = (
            generate.py_targets(src)
            if path.suffix == ".py"
            else generate.native_targets(src, path.suffix)
        )
        covered = set()
        for symbol, args, _ in targets:
            claim = generate.DEFAULTS.get((symbol.lower(), len(args)))
            if not claim or time.monotonic() > deadline:
                continue
            if symbol in checked:
                tool = "z3"
            elif path.suffix == ".py" and len(targets) <= 8:
                tool = "crosshair"
            else:
                continue
            result = planner.run(db, name, symbol, claim, tool, row["sha256"])
            if not result["attempts"]:
                continue
            a = result["attempts"][-1]
            status = a["status"]
            row["details"].append(
                f"{tool} {symbol}: name-based hypothesis {claim} -> model {status} "
                + str(a.get("evidence", {}).get("witness", a.get("stdout", "")))[:500]
            )
            row["evidence"]["hypothesis:" + symbol] = dict(status=status, claim=claim)
            if tracked:
                contracts.hypothesis(db, name, symbol, claim, status, tool)
            if status in ("proved", "no_counterexample_reported"):
                covered.add(symbol)
            else:
                row["attention"] = True
        if (
            targets
            and len(covered) == len(targets)
            and not records
            and not row.get("regression")
            and not row.get("baseline_incomplete")
        ):
            row["attention"] = False
    if tracked:
        callers = contracts.propagate(db, name)
        c = contracts.load(db, name)
        scoped = contract_feedback(db, row, c, changes)
        if callers:
            row["details"].append(
                "Callers that use this code; their evidence is now stale, recheck them: " + ", ".join(callers[:12])
            )
        if row["open_units"]:
            row["attention"] = True
        elif (row.get("covered_by_proof") or any(k.startswith(("batch:", "examples:")) for k in row["evidence"]) or any(
                b["status"] == "proved" for u in c["units"].values()
                for b in u.get("boundaries", []))) and not (db.store / "team.json").exists():
            row["attention"] = needs(db, row, scoped)
    if row.get("unresolved_checks") or row.get("contract_failures"):
        row["attention"] = True
    if row["attention"] and not records:
        row["details"].append(
            "Review against intent. Reuse existing checks or construct a native verification recipe."
        )
    if recipes.hash_file(path) != row["sha256"]:
        raise ValueError("changed during check; recheck required")
    return row


def response(kind, lines, block=False):
    if not lines:
        return None
    text = "AnyProof | " + json.dumps(lines, ensure_ascii=True)[:5000]
    if block:
        missing = any(isinstance(item, list) and len(item) == 2
                      and item[0] == "Contracts with open units"
                      and any("unspecified" in units.values() for units in item[1].values())
                      for item in lines)
        action = (
            "One follow-up only. Some changed units still lack stored contracts. "
            "Even if a standalone check passed, call contract(path), then specify_contract for each "
            "unspecified edited unit using expected_sha256 and the request or callers. "
            "Call certify_contract(path) without standalone, save eligible proofs using save_args, "
            "then check verification_work. Report unresolved gaps if blocked."
            if missing else
            "One follow-up only. For files you edited, a read-only check does not save a proof. "
            "If certify_contract returned pending_saves or save_args for an edited unit, use "
            "save_contract_proof with each unsaved eligible claim, then check verification_work. "
            "Never save during read-only reviews. Report remaining gaps without retrying failed saves."
        )
        return dict(
            decision="block",
            reason=WORKFLOW
            + "\n"
            + text
            + "\n" + action,
        )
    return dict(hookSpecificOutput=dict(hookEventName=kind, additionalContext=text))


def handle(db, event):
    kind = event["hook_event_name"]
    root = cache(db)
    session = event.get("session_id", "default")
    file = root / ("session-" + digest(session.encode()) + ".json")
    lines = []
    deadline = time.monotonic() + 18
    with lock(root):
        state = load(file, dict(seen={}, changed=[], blocked=False))
        if kind == "SessionEnd":
            file.unlink(missing_ok=True)
            return
        if kind == "SessionStart":
            save(
                file,
                dict(seen=scan(db, deadline), changed=[], blocked=False, ready=True),
            )
            return response(kind, [WORKFLOW])
        if kind == "UserPromptSubmit":
            state.update(blocked=False, changed=[])
            if not state.get("ready"):
                state.update(seen=scan(db, deadline), ready=True)
            save(file, state)
            return
        tool = event.get("tool_name", "Edit")
        before = state["seen"]
        changed = set()
        created = set()
        transient = set(state.get("new_binaries", []))
        if kind != "Stop" and tool in DIRECT:
            data = event.get("tool_input", {})
            raw = data.get("file_path") or data.get("notebook_path")
            if raw:
                path = Path(event["cwd"]) / raw
                if path.is_symlink():
                    return
                try:
                    name = db.relative(path)
                except ValueError:
                    # An edit outside this project is not this project's change.
                    return
                if not eligible(name):
                    return
                changed.add(name)
                if path.is_file():
                    if state.get("ready") and name not in before:
                        created.add(name)
                    before[name] = snapshot(path)
                else:
                    before.pop(name, None)
        else:
            try:
                now = scan(db, deadline, before)
            except TimeoutError:
                # Too large to compare within the hook budget: report nothing
                # rather than fail the tool call.
                return
            if state.get("ready"):
                created.update(now.keys() - before.keys())
                changed.update(
                    name
                    for name in before.keys() | now.keys()
                    if not same_content(before.get(name), now.get(name))
                )
            state.update(ready=True, seen=now)
        if changed:
            from . import examples
            changed.update(n for n in examples.affected(db, changed) if eligible(n))
        # A change to a declared dependency also invalidates its target.
        if changed and (db.store / "recipes").is_dir():
            for r in recipes.catalog(db):
                if set(r.get("dependencies", []) + [r.get("harness")]) & changed:
                    changed.add(r["source"])
        for name in sorted(changed):
            # Dependency invalidation above still runs for ephemeral build products.
            # Only drop a deletion if this session first saw the file as binary
            # and never opened a task or recorded a contract for it.
            ignored_binary = name in transient
            transient.discard(name)
            if (ignored_binary and name not in state["seen"] and not (db.root / name).exists()
                    and not itemfile(db, name).exists() and not contracts.file_for(db, name).exists()
                    and not (db.store / "team.json").exists() and not (db.store / "recipes").exists()):
                continue
            try:
                if time.monotonic() >= deadline:
                    raise TimeoutError("deferred to agent")
                row = inspect_change(db, name, deadline)
            except (OSError, ValueError, KeyError, TypeError, RecursionError) as e:
                row = dict(
                    path=name,
                    attention=True,
                    details=["Unchecked: " + str(e)[:200]],
                    updated=time.time(),
                )
            if row is None and (name in created or ignored_binary):
                transient.add(name)
            if row:
                # Save only the durable task. Assertion comparisons depend on live sources.
                save(itemfile(db, name), row)
                if time.monotonic() < deadline:
                    assertion_feedback(db, row)
                if name not in state["changed"]:
                    state["changed"].append(name)
                lines.append([name, row["details"]])
        state["new_binaries"] = sorted(transient)
        pending = []
        if kind == "Stop":
            for name in state["changed"]:
                row = load(itemfile(db, name), {})
                if row.get("attention"):
                    pending.append(name)
            for r in bindings.audit(db):
                if r["status"] not in ("inputs_unchanged", "pending_recheck"):
                    lines.append(r)
            for path in db.paths():
                if time.monotonic() >= deadline:
                    lines.append(
                        "Audit time limit reached; use audit for full results."
                    )
                    break
                r = db.check(path)
                if r["status"] != "checked":
                    lines.append(summary(r))
            gaps = {}
            for name in pending[:25]:
                try:
                    c = contracts.load(db, name) if contracts.enabled() else None
                except (OSError, ValueError, KeyError, TypeError):
                    c = None
                if c and (pending_units := contracts.open_units(focused_contract(db, c))):
                    gaps[name] = pending_units
            if gaps:
                lines.append(["Contracts with open units", gaps])
            if pending:
                lines.insert(
                    0,
                    [
                        "Review changed files via verification_work",
                        pending[:25],
                        len(pending),
                    ],
                )
        elif lines:
            lines.insert(0, REMINDER)
        block = bool(
            pending
            and event.get("session_id")
            and not state["blocked"]
            and not event.get("stop_hook_active")
        )
        # Even Stop.additionalContext can resume a noninteractive Claude turn.
        # Never send a second stop payload, even for the same unresolved file.
        if kind == "Stop" and event.get("session_id"):
            if state["blocked"] or event.get("stop_hook_active"):
                lines = []
            elif lines:
                state["blocked"] = True
        save(file, state)
    return response(kind, lines, block)
