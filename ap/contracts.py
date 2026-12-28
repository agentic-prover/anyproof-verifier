"""Proof contracts for every program file, in any language.

A contract lives in .anyproof/contracts and has one entry per code unit.
Derived facts are read from the code and refreshed on every edit. Clauses state
intent, are written once, and survive edits. Evidence is attached to a clause
and is only current while the unit, the same-file units it mentions, and the
code and preconditions of contracted units it calls in other files are unchanged.

Contracts are for the people and agents who use the code later. Each unit has
a language-neutral interface, uses of contracted code are linked so that a
caller sees what it must establish and what it may rely on, and the whole
project is published as .anyproof/CONTRACTS.md. Nothing here runs project code.
"""

import ast
import json
import os
import re
import tempfile
from functools import lru_cache
import time
from pathlib import Path

from . import kernel, planner, recipes, units
from .core import digest, python_source, require, solver_session

FOLDER = "contracts"
CATALOGUE = "CONTRACTS.md"
SHARED_SCOPE = {".go", ".c", ".h", ".cc", ".cpp", ".hpp", ".java", ".kt", ".cs", ".rb", ".sh", ".swift", ".php"}
KINDS = ("requires", "ensures", "effects", "raises")
CHECKED = ("ensures", "effects", "raises")
PASS = {"proved", "tests_passed", "no_counterexample_reported"}
FAIL = {"refuted", "finding", "command_failed"}
OPEN = {"unspecified", "stale", "unchecked", "refuted", "failing", "review"}
DATA = {
    ".md", ".rst", ".txt", ".json", ".jsonl", ".yaml", ".yml", ".toml", ".ini",
    ".cfg", ".csv", ".tsv", ".xml", ".html", ".htm", ".css", ".scss", ".svg",
    ".log", ".env", ".lock", ".ipynb", ".tex", ".bib", ".adoc", ".properties",
    ".gitignore", ".editorconfig", ".map", ".po",
}  # fmt: skip
DATA_NAMES = {"license", "notice", "authors", "changelog", "readme", "codeowners"}
TEST = re.compile(
    r"(^|/)(tests?|__tests__|spec|specs|testdata|fixtures)/"
    r"|(^|/)(test_[^/]*|conftest\.py|[^/]*(_test|_spec|\.test|\.spec)\.[A-Za-z0-9]+)$"
)
COMMENT = {".py": "#", ".rb": "#", ".sh": "#", ".lua": "--", ".hs": "--", ".sql": "--"}


def enabled():
    return os.environ.get("ANYPROOF_CONTRACTS", "on").lower() not in ("off", "0", "no")


CONFIG_SUFFIXES = {".jinja", ".jinja2", ".j2", ".tmpl", ".tpl", ".mustache", ".example", ".sample", ".template",
                   ".conf", ".dockerignore", ".gitattributes", ".local", ".dist", ".in"}
CONFIG_NAMES = {"dockerfile", "procfile", "cname", "pipfile"}  # build scripts such as Makefile stay code


def role(name):
    p = Path(name)
    low = p.name.lower()
    if (p.suffix.lower() in DATA or low in DATA or p.stem.lower() in DATA_NAMES or low.startswith(".env")
            or p.suffix.lower() in CONFIG_SUFFIXES or low in CONFIG_NAMES or low.split(".")[0] in CONFIG_NAMES):
        return "data"
    return "test" if TEST.search(name) else "code"


def folder(db):
    f = db.store / FOLDER
    require(not f.is_symlink(), "unsafe contract folder")
    return f


def file_for(db, name):
    label = re.sub(r"[^A-Za-z0-9._-]", "_", name)[-80:]
    return folder(db) / f"{label}.{digest(name.encode())[:10]}.json"


def module_context(name, raw, sha):
    """Independent Python definitions already carry their own and referenced body hashes."""
    if not name.endswith(".py") or len(raw) > units.LIMIT:
        return sha
    try:
        tree = ast.parse(python_source(raw))
    except (ValueError, SyntaxError, RecursionError):
        return sha
    if (not all(isinstance(n, ast.FunctionDef) and not n.decorator_list and not n.args.defaults
                and not any(n.args.kw_defaults) and not getattr(n, "type_params", ()) for n in tree.body)
            or len({n.name for n in tree.body}) != len(tree.body)):
        return sha
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal, ast.ClassDef)):
            return sha
        if isinstance(n, ast.Name) and n.id in {"globals", "locals", "eval", "exec", "vars", "getattr"}:
            return sha
        if isinstance(n, ast.Attribute) and n.attr.startswith("__"):
            return sha
    for fn in tree.body:
        for annotation in [fn.returns] + [a.annotation for a in ast.walk(fn.args) if isinstance(a, ast.arg)]:
            if annotation and any(not isinstance(n, (ast.Subscript, ast.Name, ast.Load, ast.Tuple, ast.Constant))
                                  for n in ast.walk(annotation)):
                return sha
    return "standalone-python-definitions-v1"


def obligation(unit, clause):
    """A check applies to one clause under precisely the assumptions it checked."""
    return digest(json.dumps([unit.get("module_context"), unit.get("signature"),
                              clause["id"], clause["kind"], clause["text"],
                              [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]],
                             separators=(",", ":")).encode())


def recipe_scope(unit, ids):
    """Bind the test domain and assertions while permitting implementation edits."""
    require(unit and ids and len(ids) == len(set(ids)), "Choose distinct contract clause IDs")
    selected = {c["id"]: c for c in unit["clauses"] if c["kind"] in CHECKED}
    require(set(ids) <= selected.keys(), "Unknown or removed clause. Review the check and its contract.")
    assumptions = [(c["kind"], c["text"]) for c in unit["clauses"]
                   if c["kind"] in ("requires", "raises")]
    targets = [(cid, selected[cid]["kind"], selected[cid]["text"]) for cid in ids]
    return recipes.fingerprint([unit["signature"], assumptions, targets])


def same_lean_intent(unit, clause, record):
    """Compare the old declaration under its original module hash. Never restore evidence."""
    old = record.get("module_digest")
    return (record.get("tool") == "lean-affine" and record.get("status") == "proved"
            and isinstance(old, str) and re.fullmatch("[0-9a-f]{64}", old) is not None
            and record.get("obligation_sha256") == obligation(dict(unit, module_context=old), clause))


def invalidate_obligations(unit):
    for clause in unit.get("clauses", []):
        for key in ("evidence", "secondary"):
            record = clause.get(key)
            if record and record.get("obligation_sha256") != obligation(unit, clause):
                # Native module hashes participate in the obligation digest. Keep a
                # source-only edit stale on every load without changing its reason.
                if record.get("fingerprint") != "stale-module" or not same_lean_intent(unit, clause, record):
                    record["fingerprint"] = "stale-obligation"
                record.pop("certificate", None)
                record.pop("witness", None)


class ReplayedCertificate(dict):
    """Only a successful source replay creates this in-memory receipt. JSON loses it."""
    def __init__(self, raw, symbol, claim, artifact, requires=None):
        from . import affine_certificate
        affine_certificate.verify(raw, symbol, claim, artifact, requires)
        super().__init__(artifact)
        self.snapshot = json.dumps(self, sort_keys=True)


class CompositionReceipt(dict):
    """Proof of a composed source property, independent of the solver translation."""
    def __init__(self, root, path, symbol, assumptions, claim, artifact):
        from . import finite_certificate
        finite_certificate.verify(root, path, symbol, assumptions, claim, artifact)
        super().__init__(artifact)
        self.snapshot = json.dumps(self, sort_keys=True)


class LeanReceipt(dict):
    """An in-memory result of reconstructing the current standalone theorem."""

    def __init__(self, data, sha, symbol, claim):
        super().__init__(data)
        self.binding = (sha, symbol, claim)
        self.snapshot = json.dumps(data, sort_keys=True)


def compact_proof(result):
    proof = result["proof"]
    keys = ("format", "parameters", "coefficients", "feasible_input", "step_bounds", "limit_cap", "theorem_sha256",
            "machine_theorem", "machine_semantics", "helper", "helper_requires", "derived_requires")
    from . import linked_return
    if proof.get("format") in linked_return.FORMATS:
        keys += ("bytecode_sha256", "files", "linked_equation")
    return {key: proof[key] for key in keys if key in proof}


def checker_revision():
    """Invalidate process-local replay results when the checker or its templates change."""
    from . import kernel
    root = Path(__file__).parent
    # Sync clients can update metadata immediately after extraction. Bind
    # templates to actual bytes as well as their identity and modification time.
    # Retain executable metadata as a separate guard on checker replacement.
    return tuple((str(path), stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns,
                  stat.st_ctime_ns if path == kernel.LEAN else digest(path.read_bytes()))
                 for path in [kernel.LEAN, *sorted(root.glob("*.lean"))] for stat in [path.stat()])


@lru_cache(maxsize=128)
def replay_lean(raw, lang, symbol, claim, rules, payload, revision):
    """Cache successes only for identical immutable proof inputs within this process."""
    from . import effects, native_frame, size_branch, two_guards, verified
    candidate = json.loads(payload)
    report = dict(status="kernel_checked", sha256=digest(raw), language=lang,
                  symbol=symbol, claim=claim, requires=list(rules), proof=candidate)
    try:
        if candidate.get("format") == effects.FORMAT:
            require(lang == "python", "Frame language mismatch.")
            checked = effects.prove(raw, symbol, claim, list(rules), replay=candidate)
        elif candidate.get("format") == size_branch.FRAME_FORMAT:
            require(lang == "cpp", "Unsigned frame language mismatch.")
            checked = size_branch.frame(raw, symbol, claim, list(rules), replay=candidate)
        elif candidate.get("format") == two_guards.FRAME_FORMAT:
            checked = two_guards.prove(raw, lang, symbol, claim, list(rules), replay=report, frame=True)
        elif candidate.get("format") == native_frame.FORMAT:
            checked = native_frame.prove(raw, lang, symbol, claim, list(rules), replay=candidate)
        else:
            checked = verified.prove(raw, lang, symbol, claim, list(rules), replay=report,
                                     helper_rules=candidate.get("helper_requires"))
    except verified.z3.Z3Exception as exc:
        raise ValueError("Unable to reconstruct the proof.") from exc
    require(checked["status"] == "kernel_checked" and
            json.dumps(compact_proof(checked), sort_keys=True) == payload,
            "The current kernel proof differs from the saved receipt.")
    return checked["scope"]


def restore_lean(raw, name, sha, symbol, unit, clause, record, saved, *, db=None):
    from . import verified
    lang = verified.LANG.get(Path(name).suffix)
    from . import effects
    require(lang and (clause["kind"] == "ensures" or effects.supported(name, clause))
            and record.get("status") == "proved"
            and record.get("fingerprint") == unit["fingerprint"]
            and record.get("obligation_sha256") == obligation(unit, clause)
            and digest(raw) == sha == record.get("module_digest") and "witness" not in record,
            "Saved proof no longer matches this obligation.")
    rules = tuple(c["text"] for c in unit["clauses"] if c["kind"] == "requires")
    data = record.get("certificate")
    require(isinstance(data, dict), "Missing Lean certificate.")
    from . import array_sum, linked_return, loop, native_frame, sequence, size_branch, two_guards
    frames = (effects.FORMAT, loop.FRAME, array_sum.FRAME, sequence.FRAME, native_frame.FORMAT, size_branch.FRAME_FORMAT, two_guards.FRAME_FORMAT, *linked_return.FORMATS)
    require(effects.supported(name, clause) == (data.get("format") in frames),
            "Certificate kind mismatch.")
    from . import array_call, array_chain, helper_call
    if data.get("format") in (array_call.FORMAT, array_chain.FORMAT):
        require(data.get("helper_requires") == array_call.requirements(raw, lang, symbol, saved),
                "Array helper input requirements changed. Recheck the caller.")
    if data.get("format") == helper_call.FORMAT:
        require(data.get("helper_requires") == helper_call.requirements(raw, lang, symbol, saved),
                "Helper input requirements changed. Recheck the caller.")
    payload = json.dumps(data, sort_keys=True)
    require(len(payload) <= 8192, "Oversized Lean receipt.")
    revision = checker_revision()
    if data.get("format") in linked_return.FORMATS:
        expected_kind = "effects" if data["format"] == linked_return.EFFECT_FORMAT else "raises"
        require(db is not None and lang == "python" and clause["kind"] == expected_kind, "Linked outcome mismatch.")
        fresh = linked_return.prove(db.root, name, raw, symbol, unit, clause["text"], list(rules), replay=data)
        require(json.dumps(compact_proof(fresh), sort_keys=True) == payload, "Linked proof changed.")
        scope = fresh["scope"]
    else:
        scope = replay_lean(raw, lang, symbol, clause["text"], rules, payload, revision)
    require(checker_revision() == revision, "Proof checker changed during replay.")
    record["certificate"] = LeanReceipt(data, sha, symbol, clause["text"])
    record["note"] = scope + ". Lean checked the reconstructed theorem. End-to-end verification is not established."


class PendingReplay(dict):
    """Read-only status during a checker interruption. Never persist this view."""


def pending_replay(contract):
    return any(isinstance(clause.get(key), PendingReplay)
               for group in ("units", "removed") for unit in contract.get(group, {}).values()
               for clause in unit.get("clauses", []) for key in ("evidence", "secondary"))


def replay_saved(db, name, contract):
    from .kernel import CheckerUnavailable
    raw = None
    # Share layout checks only within this read. Certification rereads the files.
    layouts = {}
    list_checks = []
    for symbol, unit in contract["units"].items():
        if name.endswith(".py"):
            from . import finite_certificate
            for use in unit.get("uses", []):
                target = use.get("path")
                if isinstance(target, str) and target.endswith(".py") and target != name:
                    # A nested caller can have package parents the helper never visits.
                    for module in ((name, target) if "/" in name else (target,)):
                        if module not in layouts:
                            try:
                                finite_certificate.check_module_path(db.root, module)
                                layouts[module] = None
                            except (OSError, ValueError, RuntimeError) as exc:
                                layouts[module] = str(exc)[:240] or "Cannot establish a unique module path."
                    issue = layouts.get(name) or layouts[target]
                    if issue:
                        unit["translation_issue"] = issue
                        use["state"] = "stale"
                        use.pop("claim_results", None)
                        for edge in unit.get("boundaries", []):
                            edge.update(status="review", note=unit["translation_issue"])
                        for clause in unit["clauses"]:
                            for key in ("evidence", "secondary"):
                                if (clause.get(key) or {}).get("tool") == "z3-compose":
                                    clause.pop(key)
        for row in unit.get("boundaries", []):
            from . import list_caller
            if list_caller.needs_replay(unit, row):
                recheck = list_caller.restore(db, contract, symbol, unit, row)
                if recheck is not None:
                    list_checks.append((row, recheck))
                continue
            if "call_witness" not in row and row.get("replay") != "source_checked":
                continue
            from . import finite_certificate
            try:
                rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
                checked = finite_certificate.verify_call(db.root, name, symbol, rules, row["call_witness"])
                require(row.get("status") == "refuted" and checked["files"][name] == contract["sha256"]
                        and row.get("source", name) == checked["source"] and row.get("via", []) == checked["via"]
                        and all(row.get(k) == checked[k] for k in ("target", "line", "requirement", "note")),
                        "Call evidence disagrees with the saved finding.")
                row["replay"] = "source_checked"
            except (KeyError, OSError, ValueError, TypeError, SyntaxError, OverflowError, RecursionError):
                row.pop("call_witness", None)
                row.pop("guard_hint", None)
                row.update(status="review", replay="stale",
                           note="Call evidence could not be replayed. Refresh the caller and helper contracts.")
        for clause in unit["clauses"]:
            for key in ("evidence", "secondary"):
                record = clause.get(key) or {}
                # invalidate_obligations already removed this proof. Reclassifying it
                # as a replay failure on every read prevents saving a replacement.
                if (record.get("fingerprint") == "stale-obligation"
                        and record.get("obligation_sha256") != obligation(unit, clause)
                        and "certificate" not in record and "witness" not in record):
                    continue
                # Refresh has already stripped the old certificate. Keep the
                # stale marker stable so a recheck can compare disk and memory.
                if (record.get("tool") == "lean-affine" and record.get("fingerprint") == "stale-module"
                        and record["fingerprint"] != unit["fingerprint"]
                        and record.get("module_digest") != contract["sha256"]
                        and "certificate" not in record and "witness" not in record):
                    continue
                if record.get("tool") != "lean-affine" and "certificate" not in record and "witness" not in record:
                    continue
                try:
                    if raw is None:
                        source = db.root / db.relative(name)
                        require(source.is_file(), "source unavailable")
                        with source.open("rb") as stream:
                            raw = stream.read(65537)
                    if record.get("tool") == "lean-affine":
                        try:
                            restore_lean(raw, name, contract["sha256"], symbol, unit, clause, record, contract, db=db)
                        except (CheckerUnavailable, OSError):
                            # Keep the original untrusted bytes on disk for a fresh attempt.
                            # This view carries neither authority nor a raw certificate.
                            clause[key] = PendingReplay(tool="lean-affine", status="review",
                                fingerprint="replay-pending", obligation_sha256=record.get("obligation_sha256"),
                                note="Proof check interrupted. No proof accepted. Retry when Lean is available.")
                        continue
                    if "witness" in record:
                        from . import affine_certificate
                        require(record.get("status") == "refuted" and "certificate" not in record
                                and record.get("tool") in ("z3-examples", "z3-compose") and clause["kind"] == "ensures"
                                and name.endswith(".py") and digest(raw) == contract.get("sha256")
                                == record.get("module_digest"), "counterexample inputs changed")
                        rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
                        if record["tool"] == "z3-compose":
                            from . import finite_certificate
                            record["note"] = finite_certificate.verify_witness(
                                db.root, name, symbol, rules, clause["text"], record["witness"])[:300]
                        else:
                            record["note"] = affine_certificate.verify_witness(
                                raw, symbol, clause["text"], rules, record["witness"])[:300]
                        continue
                    require(record.get("status") == "proved"
                            and clause["kind"] == "ensures" and name.endswith(".py")
                            and digest(raw) == contract.get("sha256") == record.get("module_digest"),
                            "certificate inputs changed")
                    if record.get("tool") == "z3-compose":
                        assumptions = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
                        record["certificate"] = CompositionReceipt(db.root, name, symbol, assumptions,
                                                              clause["text"], record["certificate"])
                    else:
                        from . import affine_certificate
                        require(isinstance(record["certificate"], dict), "invalid certificate")
                        expected_tool = ("z3-batch" if record["certificate"].get("format") == affine_certificate.BATCH
                                         else "z3-examples")
                        require(record.get("tool") == expected_tool, "unknown certificate type")
                        rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
                        record["certificate"] = ReplayedCertificate(raw, symbol, clause["text"],
                                                                   record["certificate"], rules)
                except (OSError, ValueError, KeyError, AttributeError, SyntaxError, RecursionError, TypeError, OverflowError, ImportError):
                    record.pop("certificate", None)
                    record.pop("witness", None)
                    record["fingerprint"] = "certificate-replay-failed"
                    if record.get("tool") == "lean-affine":
                        record["note"] = "Saved proof did not replay. Refresh and recheck this claim."

    for row, recheck in list_checks:
        list_caller.finish(row, recheck)
    return bool(list_checks)


def record_digest(db, name):
    """Bind all nested checks to one ledger file. Empty means no file, None means unpinned."""
    file = file_for(db, name)
    require(not file.is_symlink(), "Unexpected linked contract.")
    if not file.exists():
        return ""
    require(file.is_file(), "Expected a regular contract file.")
    with file.open("rb") as stream:
        data = stream.read(4000000)
    require(len(data) < 4000000, "Oversized contract file.")
    return digest(data)


def load(db, name, *, _retry=True, expected_record=None):
    f = file_for(db, name)
    if not f.exists() and not f.is_symlink():
        require(not expected_record, "Expected contract disappeared during verification. Retry.")
        return None
    require(
        not f.is_symlink() and f.is_file() and f.stat().st_size < 4000000,
        "invalid contract file",
    )
    snapshot = f.read_bytes()
    if expected_record is not None:
        require(digest(snapshot) == expected_record, "Contract changed since project inventory. Retry.")
    c = json.loads(snapshot)
    require(
        isinstance(c, dict) and c.get("version") == 1 and c.get("path") == name,
        "invalid contract identity",
    )
    for unit in c["units"].values():
        invalidate_obligations(unit)
    replayed_list = replay_saved(db, name, c)
    receipts = [e for unit in c["units"].values() for clause in unit["clauses"]
                for key in ("evidence", "secondary") if (e := clause.get(key))
                and isinstance(e.get("certificate"), LeanReceipt)]
    if receipts:
        # Replay can take seconds. Recheck the inputs after the last Lean process.
        try:
            source = db.root / db.relative(name)
            require(source.is_file(), "Missing source after replay.")
            with source.open("rb") as stream:
                checked_source = stream.read(65537)
                current = digest(checked_source) == c["sha256"]
            from . import linked_return
            for receipt in receipts:
                proof = receipt["certificate"]
                if proof.get("format") in linked_return.FORMATS:
                    symbol = proof.binding[1]
                    current = current and linked_return.current(db.root, name, checked_source, symbol,
                                                                c["units"][symbol], proof)
        except (OSError, ValueError):
            current = False
        if not current:
            for e in receipts:
                e.pop("certificate", None)
                e.update(fingerprint="stale-module", note="Source changed during proof replay. Refresh the contract.")
    if receipts or replayed_list:
        if f.is_symlink() or not f.is_file() or f.stat().st_size >= 4000000 or f.read_bytes() != snapshot:
            require(_retry, "Contract changed repeatedly during replay. Retry.")
            return load(db, name, _retry=False, expected_record=expected_record)
    return c


def store(db, c, *, expected_snapshot=None):
    require(not pending_replay(c), "Proof replay interrupted. Retry before changing this contract.")
    f = file_for(db, c["path"])
    f.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(c, indent=1) + "\n"
    if expected_snapshot is None and f.exists() and f.read_text() == raw:
        return
    with tempfile.NamedTemporaryFile(dir=f.parent, mode="w", delete=False) as t:
        t.write(raw)
    try:
        if expected_snapshot is not None:
            require(recipes.hash_file(db.root / db.relative(c["path"])) == c["sha256"]
                    and not f.is_symlink() and f.is_file() and f.read_bytes() == expected_snapshot,
                    "Source or contract changed before saving. Retry.")
        os.replace(t.name, f)
    except BaseException:
        Path(t.name).unlink(missing_ok=True)
        raise
    try:
        catalogue(db)
    except (OSError, ValueError, KeyError, TypeError):
        pass


def paths(db):
    f = folder(db)
    out = []
    for file in sorted(f.glob("*.json")) if f.is_dir() else []:
        try:
            out.append(json.loads(file.read_bytes())["path"])
        except (OSError, ValueError, KeyError, TypeError):
            continue
    return out


def confirmation_scope(unit, clause):
    """Bind intent to the public call shape and assumptions, separately from proof validity."""
    signature = unit.get("signature", "")
    scope = dict(signature=signature, claim=clause["text"],
                 requires=sorted({cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"}))
    # Extractors cap displayed signatures. Never equate two truncated interfaces by prefix.
    if len(signature) >= 400:
        scope["code"] = unit.get("code", unit["fingerprint"])
    return scope


def scope_changes(unit):
    changes = []
    for cl in unit.get("clauses", []):
        if cl.get("origin") != "confirmed via CLI":
            continue
        before = cl.get("confirmed_scope")
        now = confirmation_scope(unit, cl)
        if before == now:
            continue
        if not isinstance(before, dict):
            reason = ("Previous signature and input requirements were not recorded. "
                      f"Current signature is {now['signature']}. Input requirements are {now['requires']}.")
        else:
            details = []
            for key, label in (("signature", "Signature"), ("requires", "Input requirements"), ("claim", "Rule")):
                if before.get(key) != now[key]:
                    details.append(f"{label} changed from {before.get(key)} to {now[key]}.")
            reason = " ".join(details) or "The previous full signature could not be matched."
        changes.append(dict(id=cl["id"], before=before, current=now, reason=reason))
    return changes


def state(unit, *, check_scope=True):
    """One word for where a unit stands. Assumptions (requires) need no evidence."""
    boundaries = {r["status"] for r in unit.get("boundaries", [])}
    if unit.get("example_conflict") or "refuted" in boundaries:
        return "refuted"
    if unit.get("translation_issue") and unit["clauses"]:
        return "review"
    if unit.get("waived"):
        return "waived"
    clauses = [c for c in unit.get("clauses", []) if c["kind"] in CHECKED]
    if not any(c["kind"] == "ensures" for c in clauses):
        return "unspecified"
    current = lambda c: (c.get("evidence") or {}).get("fingerprint") == unit["fingerprint"]
    status = lambda c: (c.get("evidence") or {}).get("status")
    if any(current(c) and status(c) in ("refuted", "finding") for c in clauses):
        return "refuted"
    if any(current(c) and status(c) in FAIL for c in clauses):
        return "failing"
    if any(c.get("evidence") and not current(c) for c in clauses):
        return "stale"
    if any(not c.get("evidence") for c in clauses):
        return "unchecked"
    if any(status(c) not in PASS for c in clauses):
        return "review"
    if check_scope and scope_changes(unit):
        return "review"
    return "review" if "review" in boundaries else "checked"


def _simple(symbol):
    return re.split(r"[.#]", symbol)[-1]


def _tag(u, cl):
    e = cl.get("evidence")
    if cl["kind"] == "requires":
        return "caller must establish"
    if not e:
        return "unchecked"
    if e["fingerprint"] != u["fingerprint"]:
        return "stale"
    return "%s by %s" % (e["status"], e["tool"])


class ContractIndex(dict):
    """Name lookup plus exact identities for walking previously linked dependencies."""
    def __init__(self):
        super().__init__()
        self.nodes = {}
        self.records = {}


def index(db):
    """Units of the project that carry clauses, by simple name."""
    out = ContractIndex()
    for name in paths(db):
        try:
            c = load(db, name)
        except (OSError, ValueError, KeyError, TypeError):
            continue
        if c:
            out.records[name] = c
        for symbol, u in (c or {}).get("units", {}).items():
            out.nodes[name, symbol] = dict(u, _source_sha=c.get("sha256"))
            if u["kind"] in ("function", "method") and u.get("clauses"):
                out.setdefault(_simple(symbol), []).append(
                    (name, symbol, out.nodes[name, symbol]))
    return out


def promise(u):
    """What every caller is bound by: the signature and the preconditions."""
    req = [cl["text"] for cl in u["clauses"] if cl["kind"] == "requires"]
    return digest((u.get("signature", "") + "\n" + "\n".join(req)).encode()) if req else ""


def dependency_snapshot(idx, path, symbol, unit, db, live):
    """Bind a caller to all tracked reachable inputs, independent of refresh order."""
    def binding(key, target):
        return digest(json.dumps([*key, target.get("_source_sha"), promise(target)]).encode())

    def current(name):
        if name not in live:
            try:
                live[name] = recipes.hash_file(db.root / db.relative(name))
            except (OSError, ValueError):
                live[name] = None
        return live[name]

    nodes = getattr(idx, "nodes", {})
    root = (path, symbol)
    todo, seen = [root], set()
    inputs = []
    stale = False
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        require(len(seen) <= 2048, "Dependency graph too large for an automatic check")
        target = unit if key == root else nodes.get(key)
        actual = current(key[0])
        if not target:
            stale = True
            inputs.append((*key, "missing", actual))
            continue
        stale |= not actual or actual != target.get("_source_sha")
        inputs.append((*key, binding(key, target), actual))
        for local in target.get("depends", []):
            todo.append((key[0], local))
        for use in target.get("uses", []):
            child = (use["path"], use["unit"])
            if use.get("normal_return_sha") and child not in nodes:
                actual_child = current(child[0])
                inputs.append((*child, "inferred", actual_child))
                stale |= actual_child != use["normal_return_sha"]
                continue
            child_unit = nodes.get(child)
            if not child_unit or use.get("source_binding") != binding(child, child_unit):
                stale = True
            todo.append(child)
    snapshot = digest(json.dumps(sorted(inputs)).encode())
    return binding(root, unit), snapshot, stale


def link(idx, name, calls, words, imports=None, db=None, live=None):
    """Contracted units in other files that this unit calls.

    Matching is by name, so a link needs a second sign: the caller's file
    mentions the callee's module or class, or both sit in one directory of a
    language whose files share a namespace. Ambiguous names are left out.
    """
    here = Path(name)
    uses = []
    for call in calls:
        picks = []
        imported = (imports or {}).get(call)
        key = imported[1] if imported else call
        for path, symbol, u in idx.get(key, []):
            if path == name:
                continue
            there = Path(path)
            if imported:
                ok = (path, symbol) == imported
            elif "." in symbol:
                ok = symbol.split(".")[0] in words
            else:
                ok = there.stem in words or (
                    there.parent == here.parent
                    and there.suffix == here.suffix
                    and here.suffix.lower() in SHARED_SCOPE
                )
            if ok:
                picks.append((path, symbol, u))
        if len(picks) != 1:
            continue
        path, symbol, u = picks[0]
        # Evidence for a caller is obtained by running the used code, so it is
        # bound to that code as well as to the preconditions it must honour.
        row = dict(
            path=path,
            unit=symbol,
            state=state(u),
            face=digest((promise(u) + u.get("code", u["fingerprint"])).encode()),
        )
        for kind in ("requires", "ensures", "effects", "raises"):
            texts = [cl["text"] for cl in u["clauses"] if cl["kind"] == kind]
            if texts:
                row[kind] = texts
        if row["state"] == "checked":
            row["claim_results"] = [
                [cl["text"], cl["evidence"]["status"]]
                for cl in u["clauses"] if cl["kind"] in CHECKED
            ]
        if db is not None and live is not None:
            direct, snapshot, stale = dependency_snapshot(idx, path, symbol, u, db, live)
            row.update(source_binding=direct, face=snapshot)
            # The implementation may be identical while the examples that
            # supported a helper's inferred rule have changed or disappeared.
            from . import automatic
            if stale or automatic.unseen_change(db, path, idx.records[path], idx, live):
                row["state"] = "stale"
                row.pop("claim_results", None)
        if imported:
            row["local_name"] = call
        uses.append(row)
    return uses[:30]


@solver_session
def refresh(db, path, write=True, idx=None, trace=None):
    """Regenerate the contract for the current source. Returns (contract, changes)."""
    name = db.relative(path)
    require(not name.startswith(".anyproof/"), "not a program file")
    p = db.root / name
    require(p.is_file(), "missing source")
    with p.open("rb") as f:
        raw = f.read(units.LIMIT + 1)
        # Bind the digest to exactly the bytes passed to extraction. Large files
        # receive a whole-file fallback, so hash their remaining bytes as well.
        if len(raw) > units.LIMIT:
            import hashlib
            h = hashlib.sha256(raw)
            for block in iter(lambda: f.read(65536), b""):
                h.update(block)
            sha = h.hexdigest()
        else:
            sha = digest(raw)
    old = load(db, name)
    language, found = units.extract(name, raw)
    if len(raw) > units.LIMIT:
        found[0].update(body_sha256=sha, fingerprint=digest(sha.encode()))
    context = module_context(name, raw, sha)
    before = (old or {}).get("units", {})
    changes = dict(new=[], changed=[], removed=[], drift={}, context=[])
    entries = {}
    idx = index(db) if idx is None else idx
    words = set(re.findall(r"[A-Za-z_]\w*", raw.decode("utf8", "ignore"))) if idx else set()
    imports = {}
    live = {}
    if name.endswith(".py") and len(raw) <= 65536:
        from . import composition
        imports = composition.named_imports(raw, name)
    for u in found:
        prior = before.get(u["name"])
        entry = dict(
            kind=u["kind"],
            signature=u["signature"],
            lines=u["lines"],
            body_sha256=u["body_sha256"],
            fingerprint=u["fingerprint"],
            code=u["fingerprint"],
            module_context=context,
            interface=u["interface"],
            depends=u["depends"],
            derived=u["derived"],
            clauses=(prior or {}).get("clauses", []),
            next=(prior or {}).get("next", 1),
        )
        if u["doc"]:
            entry["doc"] = u["doc"]
        if prior and prior.get("waived"):
            entry["waived"] = prior["waived"]
        uses = link(idx, name, u["calls"], words, imports, db, live) if idx else []
        if imports and u["name"] in ("clamp_index", "clip_index") and not entry.get("waived"):
            composition.discover_bounds(db, name, u["calls"], imports, uses)
        if uses:
            entry["uses"] = uses
            faces = "".join(x["face"] for x in uses)
            if faces:
                # Changed code or preconditions of used code end this unit's evidence.
                entry["fingerprint"] = digest((u["fingerprint"] + faces).encode())
        if prior is None:
            changes["new"].append(u["name"])
        elif prior.get("code", prior["fingerprint"]) == u["fingerprint"]:
            if prior["fingerprint"] != entry["fingerprint"]:
                changes["context"].append(u["name"])
        else:
            changes["changed"].append(u["name"])
            was = {(d["kind"], d["text"]) for d in prior.get("derived", [])}
            now = {(d["kind"], d["text"]) for d in u["derived"]}
            delta = ["+ %s: %s" % d for d in sorted(now - was)] + [
                "- %s: %s" % d for d in sorted(was - now)
            ]
            if delta:
                changes["drift"][u["name"]] = delta[:12]
            if prior.get("signature") != u["signature"]:
                changes["drift"].setdefault(u["name"], []).insert(
                    0, "signature was " + prior.get("signature", "?")[:200]
                )
            # A waiver covers the code that was reviewed, not its successor.
            entry.pop("waived", None)
        entries[u["name"]] = entry
    removed = dict((old or {}).get("removed", {}))
    for symbol, prior in before.items():
        if symbol not in entries and prior.get("clauses"):
            removed[symbol] = prior
            changes["removed"].append(symbol)
    for symbol in entries:
        if symbol in removed and not entries[symbol]["clauses"]:
            entries[symbol].update(
                clauses=removed[symbol]["clauses"], next=removed[symbol].get("next", 1)
            )
            del removed[symbol]
    for unit in entries.values():
        invalidate_obligations(unit)
        for clause in unit["clauses"]:
            evidence = clause.get("evidence") or {}
            if evidence.get("tool") == "z3-examples":
                evidence["fingerprint"] = "stale-examples"
            if evidence.get("tool") == "z3-compose":
                evidence["fingerprint"] = "stale-composition"
            if (evidence.get("module_digest",sha) != sha
                    and (evidence.get("fingerprint") != "stale-obligation"
                         or same_lean_intent(unit, clause, evidence))):
                evidence["fingerprint"] = "stale-module"
            if "team_digest" in evidence:
                from . import gate
                try:
                    checks = gate.validate(gate.read(gate.safe(db.root, ".anyproof/team.json")))
                    current = any(digest(gate.encode(item).encode()) == evidence["team_digest"] for item in checks)
                except (ValueError, KeyError, TypeError, OSError, RecursionError):
                    current = False
                if not current or evidence.get("source_digest") != sha:
                    evidence["fingerprint"] = "stale-team-check"
    c = dict(version=1, path=name, language=language, sha256=sha, units=entries)
    if name.endswith(".py") and len(raw) <= 65536 and entries.keys() & {"clamp", "clip", "clamp_value"}:
        from . import ranges
        ranges.infer(c, raw)
    if name.endswith(".py") and len(raw) <= 65536:
        from . import affixes, batches, examples
        examples.infer(db, c, raw, trace=trace)
        if entries.keys() & batches.NAMES:
            batches.infer(c, raw)
        if entries.keys() & affixes.NAMES:
            affixes.infer(c, raw)
    if name.endswith(".ts") and len(raw) <= 65536 and b"Limit(" in raw:
        from . import limits
        limits.infer(c, raw)
    if name.endswith(".py") and any(u.get("uses") or u.get("depends") or any(
            cl["kind"] == "requires" for cl in u["clauses"]) for u in entries.values()):
        from . import composition
        composition.inspect(db, c, raw, trace=trace)
    if removed:
        c["removed"] = removed
    require(db.relative(name) == name and recipes.hash_file(p) == sha,
            "Source changed during verification. Refresh the contract and retry.")
    if "example_inputs" in c:
        from . import examples
        examples.ensure_current(db, c)
    if write and not pending_replay(c):
        store(db, c)
        # The independent checker reads helper requirements from disk. On a new
        # source revision it could not use the previous version's declarations.
        if (name.endswith(".py") and len(raw) <= 65536 and (old or {}).get("sha256") != sha
                and any(u.get("depends") and any(
                    (cl.get("evidence") or {}).get("tool") == "z3-compose"
                    and not cl["evidence"].get("certificate") for cl in u["clauses"])
                        for u in entries.values())):
            from . import composition
            composition.inspect(db, c, raw, trace=trace)
            require(db.relative(name) == name and recipes.hash_file(p) == sha,
                    "Source changed during local call checking. Refresh the contract and retry.")
            if "example_inputs" in c:
                from . import examples
                examples.ensure_current(db, c)
            store(db, c)
    return c, changes


def assurance(evidence, sha, symbol, claim):
    """Separate proof scope, translation evidence and independent replay."""
    if evidence.get("status") != "proved":
        return {}
    cert = evidence.get("certificate")
    if evidence.get("tool") == "lean-affine" and isinstance(cert, LeanReceipt) and (
            cert.binding == (sha, symbol, claim) and cert.snapshot == json.dumps(cert, sort_keys=True)
            and evidence.get("module_digest") == sha):
        return dict(model="proved", translation="validated", certificate="checked",
                    kernel="Lean 4", theorem_sha256=cert["theorem_sha256"], end_to_end="not established")
    composed = evidence.get("tool") == "z3-compose" and isinstance(cert, CompositionReceipt)
    checked = ((composed or (evidence.get("tool") == "z3-examples" and isinstance(cert, ReplayedCertificate)))
               and cert.snapshot == json.dumps(cert, sort_keys=True)
               and cert.get("sha256") == sha and cert.get("symbol") == symbol
               and cert.get("claim") == claim and evidence.get("module_digest") == sha)
    if evidence.get("tool") == "z3-batch" and isinstance(cert, ReplayedCertificate):
        from . import affine_certificate
        if (cert.get("format") == affine_certificate.BATCH and cert.get("sha256") == sha
                and evidence.get("module_digest") == sha and cert.get("symbol") == symbol
                and cert.get("claim") == claim and cert.snapshot == json.dumps(cert, sort_keys=True)):
            return dict(model="proved", translation="not established", certificate="checked",
                        source_rule="ceiling division for nonnegative totals and positive sizes",
                        end_to_end="not established")
    if checked and "encoding" in cert and (composed or cert.get("requires")):
        return dict(model="proved", translation="validated", certificate="checked",
                    source_domain=("all exact integers satisfying the input requirements" if cert.get("requires")
                                   else "all exact integers"), end_to_end="not established")
    if checked and composed:
        result = dict(model="proved", translation="not established", certificate="checked",
                      source_cases=cert["cases"], end_to_end="not established")
        if "calls" in cert:
            result["source_calls"] = sum(row["count"] for row in cert["calls"].values() if row["requires"])
        return result
    return dict(model="proved", translation="validated" if checked else "not established",
                certificate="checked" if checked else "none", end_to_end="not established")


def public_result(value):
    """Keep internal solver verdicts distinct from source certificate results."""
    if isinstance(value, list):
        return [public_result(item) for item in value]
    if not isinstance(value, dict):
        return value
    result = {k: public_result(v) if k not in ("certificate", "witness") else v
              for k, v in value.items()}
    if result.get("status") == "proved":
        result["status"] = "model_proved"
    for key in ("evidence", "additional_evidence"):
        if isinstance(result.get(key), str) and result[key].startswith("proved "):
            result[key] = "model " + result[key]
    return result


def counterexample_detail(raw, symbol, claim, requires, witness):
    """Keep a source replay distinct from a checked negative theorem."""
    from . import kernel
    detail = dict(counterexample=witness, counterexample_check="source_replayed")
    try:
        proof = kernel.check_counterexample(raw, symbol, claim, requires, witness)
    except (ValueError, KeyError, TypeError, OSError, SyntaxError, RecursionError, OverflowError) as exc:
        detail["counterexample_limit"] = str(exc)[:240]
    else:
        detail.update(counterexample_check="kernel_checked", counterexample_proof=proof)
    return detail


def example_counterexample(db, saved, raw, symbol, requires, *, stored_claim=None):
    """Recover an in-domain literal failure without assuming a general contract."""
    from . import affine_certificate as affine, examples
    try:
        names, body = affine.source_expression(raw, symbol)
        tree = ast.parse(python_source(raw))
        fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == symbol)
        samples = examples.collect(db, saved["path"], tree, dict(saved)).get(symbol, [])
        samples = samples + list(examples.doc_examples(fn))
        for args, expected, origin in samples[:80]:
            if len(args) != len(names) or type(expected) is not int:
                continue
            actual = affine.witness_value(body, dict(zip(names, args, strict=True)))
            if actual == expected or type(actual) is not int:
                continue
            # A test mismatch alone cannot refute an unrelated output rule.
            # verify_witness also checks the exact rule yields this expected value.
            claim = f"result == {expected}" if stored_claim is None else stored_claim
            witness = dict(format=affine.WITNESS, sha256=digest(raw), symbol=symbol, claim=claim,
                           requires=requires, parameters=names, inputs=list(args), actual=actual,
                           expected=expected, scope=affine.SCOPE)
            try:
                affine.verify_witness(raw, symbol, claim, requires, witness)
            except ValueError:
                continue
            detail = counterexample_detail(raw, symbol, claim, requires, witness)
            if stored_claim is not None:
                return dict(example_origin=str(origin), scope="One input violating the stored equality", **detail)
            if "counterexample_proof" in detail:
                detail["counterexample_proof"].pop("theorem")
            return dict(example_origin=str(origin), scope="This literal example only", **detail)
    except (ValueError, KeyError, TypeError, SyntaxError, RecursionError, OverflowError, StopIteration):
        pass
    return {}


@kernel.proof_request
def check_report_imports(db, name, results):
    """Recheck the inputs actually used by successful proofs, including unsaved outcomes."""
    if not name.endswith(".py"):
        return
    from . import finite_certificate
    snapshots = {}
    for row in results:
        files = row.get("source_files")
        if row.get("status") != "kernel_checked" or not files:
            continue
        key = tuple(sorted(files))
        if key not in snapshots:
            require(name in files, "Missing caller in imported proof.")
            sources = finite_certificate.read_sources(db.root, key)
            hashes = {p: digest(raw) for p, raw in sources}
            require(hashes == files, "Imported source changed during batch checking. Retry.")
            declarations = finite_certificate.read_requirements(db.root, sources, name)
            snapshots[key] = (hashes, {p + ":" + fn: list(rules) for p, fn, rules in declarations})
        hashes, declared = snapshots[key]
        require(hashes == files, "Imported source changed during batch checking. Retry.")
        rules = row.get("helper_requirements", {})
        if "calls" in row:
            rules = {k: v["requires"] for k, v in row["calls"].items()}
        require(all(declared.get(k) == v for k, v in rules.items()),
                "Imported requirements changed during batch checking. Retry.")


def certify_file(db, path, *, exhaustive=False, selected=None, expected_record=None):
    """Read-only replay of stored claims. Only individual output claims can be kernel checked."""
    report = dict(status="proof_withheld", end_to_end="not established", checked=0, results=[])
    try:
        name = db.relative(path)
        from . import verified
        require(Path(name).suffix in verified.LANG, "Use Python, Java, Rust, C or C++.")
        if expected_record is None:
            expected_record = record_digest(db, name)
        saved = load(db, name, expected_record=expected_record)
        require(saved, "Run contract on this file first.")
        source = db.root / name
        if selected is None:
            retained = removed_claims(saved, missing=not source.is_file())
            if retained:
                report.update(removed_contracts=retained,
                              reason="Removed functions still have requirements. Review them separately.")
        require(source.is_file(), "Source file missing. Restore the file or review its retained contracts.")
        from . import examples
        issue = examples.input_issue(db, saved)
        require(not issue, issue)
        require(source.stat().st_size <= 65536, "Use exact claim certification for large files.")
        raw = source.read_bytes()
        require(digest(raw) == saved["sha256"], "Source changed. Refresh the contract.")
        _, found = units.extract(name, raw)
        require({u["name"] for u in found} == set(saved["units"]) and found,
                "Incomplete unit inventory. Refresh the contract.")
        require(selected is None or selected in saved["units"], "Unknown stored function.")
        results = []
        attempts = 0
        deadline = time.monotonic() + 24
        for symbol, unit in saved["units"].items():
            if selected is not None and symbol != selected:
                continue
            inputs = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
            outputs = [c for c in unit["clauses"] if c["kind"] == "ensures"]
            if not outputs:
                conflict = unit.get("example_conflict")
                reason = ("Recorded example conflict: " + " ".join(str(conflict).split())[:210]
                          if conflict else "No stored output claim.")
                row = dict(symbol=symbol, status="unchecked", reason=reason)
                if conflict and (exhaustive or attempts < 4 and time.monotonic() < deadline):
                    attempts += 1
                    row.update(example_counterexample(db, saved, raw, symbol, inputs))
                results.append(row)
            for c in unit["clauses"]:
                if c["kind"] == "requires":
                    continue
                row = dict(symbol=symbol, kind=c["kind"], claim=c["text"], requires=inputs,
                           status="unchecked", origin=c["origin"])
                from . import effects
                if c["kind"] != "ensures" and not effects.supported(name, c):
                    row["reason"] = "Outside return-value certification."
                elif not exhaustive and (attempts >= 4 or time.monotonic() >= deadline):
                    row["reason"] = "File check limit reached. Resume with certify_contract and certify_args."
                    row["certify_args"] = dict(path=name, symbol=symbol, claim=c["text"], requires=list(inputs))
                else:
                    attempts += 1
                    options = {"standalone_check": True} if selected is not None else {}
                    result = source_proof(db, name, symbol, c["text"], inputs, expected_record=expected_record, **options)
                    proof = result.pop("proof", None)
                    if proof:
                        fields = ("theorem_sha256", "trusted_boundary", "axioms", "direct_decoding",
                                  "instruction_agreement", "compilation_check")
                        row.update({k: proof[k] for k in fields if k in proof})
                        if "format" in proof:
                            row["certificate_format"] = proof["format"]
                        if "affine_vc" in proof:
                            row["affine_vc_sha256"] = proof["affine_vc"]["theorem_sha256"]
                    linked = result.pop("source_link_proof", None)
                    if linked:
                        row["source_link_sha256"] = linked["theorem_sha256"]
                    bytecode = result.pop("bytecode_proof", None)
                    if bytecode:
                        row["bytecode_sha256"] = bytecode["theorem_sha256"]
                    violation = result.pop("counterexample_proof", None)
                    if violation:
                        row["counterexample_proof"] = {k: v for k, v in violation.items() if k != "theorem"}
                    row.update(result)
                results.append(row)
        examples.ensure_current(db, saved)
        require(load(db, name, expected_record=expected_record) == saved and recipes.hash_file(source) == saved["sha256"],
                "Source or contract changed during file checking. Refresh and retry.")
        require(all(r.get("sha256") == saved["sha256"] for r in results
                    if r["status"] == "kernel_checked" or "sha256" in r),
                "Claim source differs from the checked file. Retry.")
        check_report_imports(db, name, results)
        checked = sum(r["status"] == "kernel_checked" for r in results)
        status = "all_claims_checked" if checked and checked == len(results) and not report.get("removed_contracts") else (
            "partial" if checked else "proof_withheld")
        report.update(path=name, sha256=saved["sha256"], status=status, checked=checked,
                      results=results, scope="Stored output claims under listed assumptions. Review inferred intent.")
    except (ValueError, KeyError, TypeError, AttributeError, IndexError, OSError, SyntaxError,
            RecursionError, OverflowError) as exc:
        report["reason"] = str(exc)[:240]
    return report


def current_search(unit, clause, record):
    """Only a current, unsuccessful counterexample search can accompany a new proof."""
    return (record.get("tool") == "crosshair" and record.get("status") == "no_counterexample_reported"
            and record.get("fingerprint") == unit["fingerprint"]
            and record.get("obligation_sha256") == obligation(unit, clause)
            and "certificate" not in record and "witness" not in record)


def eligible_for_receipt(unit, clause, *, renew=False):
    prior = clause.get("evidence") or {}
    other = clause.get("secondary") or {}
    replaceable = not other and (not prior or current_search(unit, clause, prior))
    renewal = (renew and prior.get("tool") == "lean-affine" and prior.get("status") == "proved"
               and (not other or current_search(unit, clause, other)))
    return ((replaceable or renewal)
            and not unit.get("example_conflict") and not unit.get("waived")
            and not scope_changes(unit) and "confirm intent" not in clause["origin"]
            and not any((c.get(key) or {}).get("status") in FAIL
                        for c in unit["clauses"] for key in ("evidence", "secondary")))


def save_proof(db, path, symbol, claim, requires):
    """Recheck one explicit standalone obligation before recording its compact certificate."""
    from . import automatic, examples
    try:
        name = db.relative(path)
        expected_record = record_digest(db, name)
        saved = load(db, name, expected_record=expected_record)
        require(saved and symbol in saved["units"], "Read the stored contract before saving evidence.")
        original = file_for(db, name).read_bytes()
        require(digest(original) == expected_record and json.loads(original) == saved,
                "Refresh stale contract evidence before saving.")
        unit = saved["units"][symbol]
        from . import effects
        matches = [c for c in unit["clauses"] if c["text"] == claim
                   and (c["kind"] == "ensures" or effects.supported(name, c))]
        require(len(matches) == 1, "Supply one exact stored output claim.")
        clause, = matches
        prior = clause.get("evidence") or {}
        if not eligible_for_receipt(unit, clause, renew=True):
            if any((c.get(key) or {}).get("status") in FAIL
                   for c in unit["clauses"] for key in ("evidence", "secondary")):
                raise ValueError("Existing evidence retained. Resolve the failed or refuted check before saving.")
            if unit.get("example_conflict") or unit.get("waived") or scope_changes(unit) or "confirm intent" in clause["origin"]:
                raise ValueError("Existing evidence retained. Review the intent, waiver, examples or changed scope first.")
            raise ValueError("Existing evidence retained. A separate proof cannot replace the current check. "
                             "Use certify_contract for read-only verification. Do not retry the save.")
        result = source_proof(db, name, symbol, claim, requires, standalone_check=True,
                              expected_record=expected_record)
        if result["status"] != "kernel_checked":
            return result
        require(result.get("sha256") == saved["sha256"], "Source changed while checking.")
        if current_search(unit, clause, prior):
            clause["secondary"] = prior
        attach(unit, clause, "proved", "lean-affine")
        record = clause["evidence"]
        record.update(module_digest=saved["sha256"], certificate=compact_proof(result))
        raw = (db.root / name).read_bytes()
        restore_lean(raw, name, saved["sha256"], symbol, unit, clause, record, saved, db=db)
        examples.ensure_current(db, saved)
        require(db.relative(name) == name and recipes.hash_file(db.root / name) == saved["sha256"]
                and file_for(db, name).read_bytes() == original, "Source or contract changed. Retry.")
        from . import linked_return
        if record["certificate"].get("format") in linked_return.FORMATS:
            require(linked_return.current(db.root, name, raw, symbol, unit, record["certificate"]),
                    "Helper changed before saving the caller proof.")
        require(len(json.dumps(saved, indent=1)) + 1 < 4000000, "Contract too large to store safely.")
        store(db, saved, expected_snapshot=original)
        result.pop("save_args", None)
        result["saved"] = True
        try:
            automatic.settle(db, name)
        except (OSError, ValueError, KeyError, TypeError):
            result["queue_warning"] = "Evidence saved. Refresh the verification queue."
        return result
    except (ValueError, TypeError, OSError, KeyError, SyntaxError, RecursionError, OverflowError) as exc:
        return dict(status="proof_withheld", reason=str(exc)[:240], end_to_end="not established")


def unresolved_outputs(db, unit):
    """Read-only explanation for a missing proof. Never confer assurance from a call check."""
    from . import loop, sequence
    gaps = []
    for use in unit.get("uses", [])[:8]:
        try:
            path, symbol = db.relative(use["path"]), use["unit"]
            if not path.endswith(".py") or not isinstance(symbol, str):
                continue
            record = load(db, path)
            target = record["units"][symbol]
            if state(target) not in OPEN:
                continue
            with (db.root / path).open("rb") as stream:
                raw = stream.read(4097)
            if digest(raw) != record.get("sha256") or sequence.matches(raw, "python"):
                continue
            detail = loop.unsupported_reason(raw, "python", symbol)
            if detail:
                gaps.append(dict(path=path, symbol=symbol, sha256=digest(raw),
                                 category="unsupported_loop", reason=detail))
        except (KeyError, OSError, ValueError, TypeError, AttributeError, SyntaxError, RecursionError, OverflowError):
            continue
    return gaps


def source_proof(db, path, symbol, claim, requires, *, definitions_only=False, standalone_check=False,
                 expected_record=None):
    """Check an exact stored claim without mutating records or running recipes."""
    answer = dict(status="proof_withheld", symbol=symbol, claim=claim, requires=requires,
                  end_to_end="not established")
    try:
        name = db.relative(path)
        require(type(requires) is list and all(type(x) is str for x in requires),
                "Supply the reviewed input rules in order, or [] for none.")
        from . import verified
        require(Path(name).suffix in verified.LANG, "Use Python, Java, Rust, C or C++.")
        if expected_record is None:
            expected_record = record_digest(db, name)
        saved = load(db, name, expected_record=expected_record)
        require(saved and symbol in saved["units"], "No stored contract for this function.")
        from . import examples
        issue = examples.input_issue(db, saved)
        require(not issue, issue)
        unit = saved["units"][symbol]
        require(recipes.hash_file(db.root / name) == saved["sha256"], "Source changed. Refresh the contract.")
        require(not unit.get("translation_issue") and not unit.get("waived"),
                unit.get("translation_issue") or "Resolve conflicting or incomplete evidence first.")
        inputs = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
        require(requires == inputs, "The supplied input rules differ from the current contract.")
        from . import effects
        matches = [c for c in unit["clauses"] if c["text"] == claim
                   and (c["kind"] == "ensures" or effects.supported(name, c))]
        require(len(matches) == 1, "Supply one exact stored output claim.")
        clause = matches[0]
        if unit.get("example_conflict"):
            conflict = " ".join(str(unit["example_conflict"]).split())
            require((clause.get("evidence") or {}).get("fingerprint") != "certificate-replay-failed",
                    "Stored evidence failed replay. Refresh the contract before checking this conflict.")
            source = db.root / name
            raw = source.read_bytes()
            require(digest(raw) == saved["sha256"], "Source changed before counterexample checking.")
            violation = example_counterexample(db, saved, raw, symbol, requires, stored_claim=claim)
            examples.ensure_current(db, saved)
            require(load(db, name, expected_record=expected_record) == saved and recipes.hash_file(source) == saved["sha256"],
                    "Source or contract changed during counterexample checking.")
            answer.update(violation, reason="Recorded example conflict: " + conflict[:210],
                          review_intent="confirm intent" in clause["origin"], sha256=saved["sha256"])
            return answer
        for boundary in unit.get("boundaries", []):
            if boundary["status"] in ("refuted", "review"):
                detail = " ".join(str(boundary.get("note", "")).split())
                rule = " ".join(str(boundary["requirement"]).split())
                if boundary.get("replay") == "source_checked":
                    answer["call_witness"] = boundary["call_witness"]
                raise ValueError(f"Recorded call check ({boundary['status']}): {detail[:130]}. Requires {rule[:70]}." + guard_message(boundary))
        if definitions_only:
            require(name.endswith(".py") and clause.get("evidence"),
                    "Definitions-only checking requires a stored Python caller with linked helpers.")
        fresh_bound = not clause.get("evidence") and verified.bound_claim(claim) is not None
        from . import conditional, helper_call, loop, sequence
        fresh_branch = False
        prior = clause.get("evidence") or {}
        # A search that found no counterexample can coexist with a fresh
        # read-only proof. Never promote or replace the stored search result.
        searchable = (not definitions_only and current_search(unit, clause, prior)
                      and not clause.get("secondary"))
        if name.endswith(".py") and (not prior or searchable) and (db.root / name).stat().st_size <= 4096:
            raw = (db.root / name).read_bytes()
            fresh_branch = (sequence.matches(raw, "python") or conditional.matches(raw, "python") or loop.matches(raw, "python")
                            or helper_call.matches(raw, "python", symbol))
        if (not name.endswith(".py") or fresh_bound or fresh_branch or standalone_check or effects.supported(name, clause)
                or (clause.get("evidence") or {}).get("tool") == "lean-affine"):
            require(not any(change["id"] == clause["id"] for change in scope_changes(unit)),
                    "Review the changed scope of this confirmed rule first.")
            if effects.supported(name, clause):
                require(not definitions_only, "Frame checking requires a standalone function.")
                raw = (db.root / name).read_bytes()
                require(len(raw) <= 4096 and digest(raw) == saved["sha256"], "Changed or oversized frame.")
                try:
                    from . import linked_return
                    if name.endswith(".py") and sequence.matches(raw, "python"):
                        fresh = sequence.prove(raw, symbol, claim, requires, None)
                    elif name.endswith(".py") and loop.matches(raw, "python") and claim in loop.OUTCOMES:
                        fresh = loop.prove(raw, "python", symbol, claim, requires, None)
                    elif name.endswith(".py") and linked_return.matches(raw, claim):
                        fresh = linked_return.prove(db.root, name, raw, symbol, unit, claim, requires)
                    elif name.endswith(".py"):
                        fresh = effects.prove(raw, symbol, claim, requires)
                    else:
                        from . import array_sum, native_frame, size_branch, two_guards
                        lang = verified.LANG[Path(name).suffix]
                        if array_sum.matches(raw, lang):
                            fresh = array_sum.prove(raw, lang, symbol, claim, requires, None)
                        elif loop.matches(raw, lang) and claim in loop.OUTCOMES:
                            fresh = loop.prove(raw, lang, symbol, claim, requires, None)
                        elif size_branch.matches(raw, lang):
                            fresh = size_branch.frame(raw, symbol, claim, requires)
                        elif two_guards.matches(raw, lang):
                            fresh = two_guards.prove(raw, lang, symbol, claim, requires, frame=True)
                        else:
                            fresh = native_frame.prove(raw, lang, symbol, claim, requires)
                except verified.z3.Z3Exception as exc:
                    raise ValueError("Unable to check frame inputs.") from exc
                examples.ensure_current(db, saved)
            else:
                require(claim not in loop.OUTCOMES, "Use the matching effects or raises clause for this claim.")
                fresh = verified.check(db, name, symbol, claim, requires, expected_record=expected_record)
            require(load(db, name, expected_record=expected_record) == saved and recipes.hash_file(db.root / name) == saved["sha256"],
                    "Source or contract changed during verification.")
            fresh["review_intent"] = "confirm intent" in clause["origin"]
            # Offer renewal only after a fresh proof of the identical obligation.
            # A changed module can retain the same signature and input domain.
            # Never replace a corrupt certificate still present on disk.
            old_module = prior.get("module_digest")
            marker = prior.get("fingerprint")
            recover = (prior.get("tool") == "lean-affine"
                       and ((marker == "certificate-replay-failed" and old_module == saved["sha256"])
                            or (marker == "stale-module" and isinstance(old_module, str)
                                and re.fullmatch("[0-9a-f]{64}", old_module) and old_module != saved["sha256"]))
                       and (prior.get("obligation_sha256") == obligation(unit, clause)
                            or (marker == "stale-module" and same_lean_intent(unit, clause, prior)))
                       and "certificate" not in prior and "witness" not in prior
                       and json.loads(file_for(db, name).read_bytes()) == saved)
            if (fresh.get("status") == "kernel_checked" and not definitions_only
                    and eligible_for_receipt(unit, clause, renew=recover)):
                fresh["save_args"] = dict(path=name, symbol=symbol, claim=claim, requires=list(inputs))
            return fresh
        evidence = clause.get("evidence") or {}
        if not evidence and name.endswith(".py") and not definitions_only:
            gaps = unresolved_outputs(db, unit)
            if gaps:
                first = gaps[0]
                answer.update(category="unresolved_dependency", unresolved_dependencies=gaps,
                              reason=f"Unproved helper output at {first['path']}:{first['symbol']}. "
                                     f"{first['reason']}. Checking call inputs cannot establish the returned value.")
                return answer
        require(evidence.get("fingerprint") == unit["fingerprint"] and
                evidence.get("obligation_sha256") == obligation(unit, clause),
                "Missing, stale or rejected evidence. Refresh the contract and review its scope.")
        require(not any(change["id"] == clause["id"] for change in scope_changes(unit)),
                "Review the changed scope of this confirmed rule first.")
        from . import kernel
        source = db.root / name
        raw = source.read_bytes()
        require(digest(raw) == saved["sha256"], "Source changed before kernel checking.")
        if (evidence.get("status") == "refuted" and evidence.get("tool") in ("z3-examples", "z3-compose")
                and "witness" in evidence):
            # load() independently reconstructed this witness and its diagnostic.
            inferred = "confirm intent" in clause["origin"]
            target = "inferred rule (review intent)" if inferred else "contract"
            detail = dict(counterexample=evidence["witness"], counterexample_check="source_replayed",
                          review_intent=inferred, sha256=saved["sha256"])
            if evidence["tool"] == "z3-examples":
                detail.update(counterexample_detail(raw, symbol, claim, requires, evidence["witness"]))
            examples.ensure_current(db, saved)
            require(load(db, name, expected_record=expected_record) == saved and recipes.hash_file(source) == saved["sha256"],
                    "Source or contract changed during counterexample checking.")
            answer.update(detail, reason=f"Counterexample to {target}. {evidence['note']}")
            return answer
        confidence = assurance(evidence, saved["sha256"], symbol, claim)
        from . import finite_certificate
        replayed = confidence.get("certificate") == "checked"
        if replayed:
            cert = evidence["certificate"]
        else:
            require(evidence.get("tool") == "z3-compose" and evidence.get("status") == "proved"
                    and evidence.get("module_digest") == saved["sha256"] and "certificate" not in evidence
                    and "kernel_request" in evidence and len(raw) <= 65536,
                    "No independent source certificate for this claim. Model results and tests are insufficient.")
            cert = evidence["kernel_request"]
        modules = None
        if len(cert.get("files", {})) > 1:
            # Derive the paths from the caller rather than following paths in a saved request.
            from .core import python_source
            bindings = kernel.import_bindings(ast.parse(python_source(raw)), name)
            from . import transitive
            require(cert["entry"] == name, "Changed caller in imported proof.")
            modules = transitive.discover(db.root, name, raw, cert["files"])
            require(modules[name] == raw and {k: digest(v) for k, v in modules.items()} == cert["files"],
                    "Imported helper changed. Refresh the contract.")
            declarations = finite_certificate.read_requirements(db.root, modules.items(), name)
            declared = {p + ":" + fn: list(rules) for p, fn, rules in declarations}
            require(all(declared.get(k) == v["requires"] for k, v in cert["calls"].items()),
                    "Imported helper requirements changed. Refresh the contract.")
        if definitions_only:
            require(modules is not None, "Definitions-only checking requires imported Python helpers.")
        if not replayed:
            if modules is None:
                declarations = finite_certificate.read_requirements(db.root, [(name, raw)], name)
            recorded = tuple(sorted((name, key, tuple(c["text"] for c in data["clauses"] if c["kind"] == "requires"))
                                    for key, data in saved["units"].items()))
            require(recorded == tuple(r for r in declarations if r[0] == name),
                    "Requirements changed during replay. Refresh and retry.")
            rebuilt = kernel.local_obligation(raw, name, symbol, declarations, modules, definitions_only=definitions_only)
            require(rebuilt == cert, "Helper requirements changed. Refresh the contract before certification.")
        source_link = None
        if modules is None:
            proof = kernel.check(raw, symbol, claim, requires, cert)
            if cert.get("format") == "anyproof-affine-v1":
                vc = verified.prove(raw, "python", symbol, claim, requires)
                require(vc["status"] == "kernel_checked", vc.get("reason", "Affine proof withheld."))
                proof["affine_vc"] = vc["proof"]
        else:
            proof = kernel.check(raw, symbol, claim, requires, cert, sources=modules, definitions_only=definitions_only)
            if not definitions_only:
                from . import linked_call
                try:
                    source_link = linked_call.check(modules, name, symbol, claim, requires, declared)
                except verified.z3.Z3Exception as exc:
                    raise ValueError("Imported source check inconclusive.") from exc
            current = finite_certificate.read_sources(db.root, modules)
            require(dict(current) == modules and finite_certificate.read_requirements(db.root, current, name) == declarations,
                    "Imported source or contract changed during kernel checking.")
            if definitions_only:
                assumption = ("Each named import must refer to the exact listed function definition. "
                              "Module initialization, import effects and runtime rebinding were not verified.")
                proof["trusted_boundary"] += ". " + assumption
            else:
                proof["trusted_boundary"] += ", fixed named imports bound to the listed files, no runtime import effects"
        examples.ensure_current(db, saved)
        require(recipes.hash_file(source) == saved["sha256"] and load(db, name, expected_record=expected_record) == saved,
                "Source or contract changed during kernel checking.")
        answer.update(status="kernel_checked", proof=proof, sha256=saved["sha256"],
                      scope=cert["scope"], certificate_format=cert["format"],
                      review_intent="confirm intent" in clause["origin"],
                      translation=confidence["translation"])
        if definitions_only:
            answer.update(status="conditional_kernel_checked", assumption=assumption,
                          scope="Selected function definitions only. " + cert["scope"],
                          module_initialization="unchecked")
        if modules is not None:
            answer["source_link"] = "kernel_checked" if source_link else "not established"
            if source_link:
                answer["source_link_proof"] = source_link
            answer["source_files"] = cert["files"]
            answer["import_bindings"] = {local: ":".join(pair) for local, pair in bindings.items()}
        if "source_cases" in confidence:
            answer["source_cases"] = confidence["source_cases"]
        if cert["format"] == kernel.LOCAL_FORMAT:
            answer["helper_requirements"] = {k: v["requires"] for k, v in cert["calls"].items()}
            answer["source_domain"] = "all exact integers satisfying the stated input requirements"
        elif "calls" in cert:
            answer["calls"] = cert["calls"]
    except (ValueError, KeyError, TypeError, AttributeError, IndexError, OSError, SyntaxError,
            RecursionError, OverflowError) as exc:
        answer.update(status="proof_withheld", reason=str(exc)[:240])
    return answer


def inference_changes(c, symbol):
    """Compare old guesses to a replayed, unrestricted affine rule. Never change evidence."""
    unit = c["units"][symbol]
    if state(unit) != "stale" or any(cl["kind"] == "requires" for cl in unit["clauses"]):
        return []
    from . import affine_certificate, examples
    earlier = [cl for cl in unit["clauses"] if cl["kind"] == "ensures" and cl["origin"] == examples.ORIGIN
               and cl.get("evidence") and cl["evidence"]["fingerprint"] != unit["fingerprint"]]
    if not earlier:
        return []
    for rule in unit["clauses"]:
        ev = rule.get("evidence") or {}
        if (rule["kind"] != "ensures" or ev.get("fingerprint") != unit["fingerprint"]
                or assurance(ev, c["sha256"], symbol, rule["text"]).get("translation") != "validated"):
            continue
        cert = ev["certificate"]
        if "coefficients" not in cert:
            continue
        names, current = cert["parameters"], cert["coefficients"]
        if cert.get("requires") or not 1 <= len(names) <= 3:
            continue
        changes = []
        for old in earlier:
            try:
                previous = affine_certificate.claim_form(old["text"], names)
            except (SyntaxError, ValueError, RecursionError):
                continue
            # Zero and twice each basis vector distinguish any two affine maps.
            for i in [*range(len(names)), -1]:
                before = previous[-1] + (2 * previous[i] if i >= 0 else 0)
                now = current[-1] + (2 * current[i] if i >= 0 else 0)
                if before == now:
                    continue
                inputs = {name: 2 if j == i else 0 for j, name in enumerate(names)}
                args = ", ".join(f"{key}={value}" for key, value in inputs.items())
                message = (f"For {symbol} with {args}, earlier inferred rule {old['id']} gives {before}. "
                           f"Current rule {rule['id']} gives {now}. Check which result callers need. "
                           "Restore the earlier behavior or have the owner retire the obsolete rule.")
                changes.append(dict(previous_id=old["id"], current_id=rule["id"], inputs=inputs,
                                    previous_result=before, current_result=now, message=message))
                break
        return changes
    return []


def removed_claims(c, missing=False):
    """Historical obligations only. Never export old proof or confirmation evidence."""
    units = dict(c.get("removed", {}))
    if missing:
        units.update(c["units"])
    return {symbol: [{key: cl[key] for key in ("id", "kind", "text", "origin")}
                     for cl in u["clauses"]] for symbol, u in units.items() if u.get("clauses")}


def doc_summary(report):
    if report.get("parse_error"):
        return "Docstring examples unchecked. Could not parse the transcript."
    return (f"Static docstring comparison against the integer model, no code executed. "
            f"{report['matched']} matched, {report['mismatched']} disagreed, {report['unchecked']} unchecked.")


def view(c, db=None, idx=None):
    reports = {}
    if db is not None and role(c["path"]) == "test" and c["path"].endswith(".py"):
        from . import examples
        reports = examples.assertion_reports(db, c, idx)
    out = dict(
        path=c["path"],
        language=c["language"],
        sha256=c["sha256"],
        units={},
        summary={},
    )
    for symbol, u in c["units"].items():
        s = state(u)
        if reports.get(symbol, {}).get("mismatched"):
            s = "refuted"
        out["summary"].setdefault(s, []).append(symbol)
        clauses = []
        for cl in u["clauses"]:
            e = cl.get("evidence")
            row = dict(id=cl["id"], kind=cl["kind"], text=cl["text"], origin=cl["origin"])
            if cl["kind"] == "requires":
                row["evidence"] = "assumed"
            elif not e:
                row["evidence"] = "unchecked"
            elif e["fingerprint"] != u["fingerprint"]:
                row["evidence"] = "stale (was %s by %s)" % (e["status"], e["tool"])
            else:
                row["evidence"] = "%s by %s" % (e["status"], e["tool"])
                if e.get("note"):
                    row["note"] = e["note"]
                if e["status"] == "refuted" and "witness" in e:
                    row["witness"] = e["witness"]
                if e["status"] == "proved" and (e["tool"].startswith("z3") or e["tool"] in ("integer-body", "lean-affine")):
                    row["assurance"] = assurance(e, c["sha256"], symbol, cl["text"])
                    if row["assurance"]["certificate"] == "checked":
                        row["certificate"] = e["certificate"]
                        if "source_rule" in row["assurance"]:
                            row["note"] = (row.get("note", "") + " Independent source replay checked "
                                           + row["assurance"]["source_rule"] + ".")
                        if "source_domain" in row["assurance"]:
                            row["note"] = (row.get("note", "") + " Independent replay matched the source, "
                                           f"claim and encoded equality for {row['assurance']['source_domain']}.")
                        if "source_cases" in row["assurance"]:
                            row["note"] = (row.get("note", "") + " Independent source check covered all "
                                           f"{row['assurance']['source_cases']} allowed inputs for this output.")
                            if row["assurance"].get("source_calls"):
                                row["note"] += (f" Checked declared requirements on "
                                                f"{row['assurance']['source_calls']} helper calls.")
            supplement = cl.get("secondary") or {}
            if (e and e.get("fingerprint") == u["fingerprint"]
                    and supplement.get("fingerprint") == u["fingerprint"]
                    and supplement.get("module_digest", c["sha256"]) == c["sha256"]
                    and supplement.get("tool") != e.get("tool")):
                extra = f'{supplement["status"]} by {supplement["tool"]}'
                if supplement.get("note"):
                    extra += " (" + supplement["note"] + ")"
                row["additional_evidence"] = extra
                row["note"] = (row.get("note", "") + " Additional evidence: " + extra).strip()
            clauses.append(row)
        out["units"][symbol] = dict(
            state=s,
            **({"inference_changes": diff} if (diff := inference_changes(c, symbol)) else {}),
            **({"confirmation_changes": changes} if (changes := scope_changes(u)) else {}),
            boundaries=u.get("boundaries", []),
            **({"translation_issue": u["translation_issue"]} if u.get("translation_issue") else {}),
            **({"assertion_check": reports[symbol]} if symbol in reports else {}),
            **({"docstring_check": u["docstring_check"]} if u.get("docstring_check") else {}),
            **({"example_conflict": u["example_conflict"]} if u.get("example_conflict") else {}),
            kind=u["kind"],
            signature=u["signature"],
            interface=(u.get("interface") or {}).get("text", ""),
            lines=u["lines"],
            derived=["%s: %s" % (d["kind"], d["text"]) for d in u["derived"]],
            clauses=clauses,
            **({"uses": [_use(x) for x in u["uses"]]} if u.get("uses") else {}),
            **({"waived": u["waived"]} if u.get("waived") else {}),
            **({"doc": u["doc"]} if u.get("doc") else {}),
        )
    if c.get("removed"):
        out["removed_contracts"] = removed_claims(c)
        out["removed_units_with_clauses"] = sorted(c["removed"])
        out["summary"]["removed"] = sorted(c["removed"])
    return out


def _use(x):
    row = dict(unit=x["unit"], path=x["path"], state=x["state"])
    if x.get("normal_return_sha"):
        row["origin"] = "normal return condition derived from the helper guard"
    if x.get("requires"):
        row["this_caller_must_establish"] = x["requires"]
    relied = [t for k in ("ensures", "effects", "raises") for t in x.get(k, [])]
    if x["state"] == "checked" and x.get("claim_results"):
        for text, status in x["claim_results"]:
            key = {"proved": "model_proved", "tests_passed": "tests_passed",
                   "no_counterexample_reported": "no_counterexample_reported"}.get(status)
            row.setdefault(key or "stated_but_not_checked", []).append(text)
    elif relied:
        row["stated_but_not_checked"] = relied
    return row


def dependents(db, name):
    out = []
    for other in paths(db):
        if other == name:
            continue
        try:
            c = load(db, other)
        except (OSError, ValueError, KeyError, TypeError):
            continue
        if c and any(x["path"] == name for u in c["units"].values() for x in u.get("uses", [])):
            out.append(other)
    return out


def propagate(db, name, limit=200):
    """After a contract changes, relink the code that uses it.

    Returns the callers whose obligations changed, as path:unit.
    """
    names = [n for n in paths(db) if n != name]
    if len(names) > limit:
        names = dependents(db, name)
    hit = []
    for other in names:
        try:
            if role(other) != "code" or not (db.root / other).is_file():
                continue
            _, ch = refresh(db, other)
        except (OSError, ValueError, KeyError, TypeError, RecursionError):
            continue
        hit += [f"{other}:{s}" for s in ch["context"]]
    return hit[:40]


def lookup(db, symbol):
    """Contracts for a name someone is about to use: NAME, Class.method or path:NAME."""
    want_path, _, want = symbol.rpartition(":")
    rows = []
    idx = index(db)
    for name, saved in idx.records.items():
        if want_path and name != want_path:
            continue
        try:
            # A changed source may introduce a symbol absent from the old index.
            if (not any(want in (key, _simple(key)) for key in saved["units"])
                    and recipes.hash_file(db.root / db.relative(name)) == saved["sha256"]):
                continue
            c, _ = refresh(db, name, write=False, idx=idx)
        except (OSError, ValueError, KeyError, TypeError):
            continue
        for s, u in (c or {}).get("units", {}).items():
            if want not in (s, _simple(s)):
                continue
            st = state(u)
            row = dict(path=name, unit=s, language=c["language"], state=st)
            row["interface"] = (u.get("interface") or {}).get("text", u["signature"])
            row["caller_must_establish"] = [cl["text"] for cl in u["clauses"] if cl["kind"] == "requires"]
            row["guarantees"] = []
            for cl in u["clauses"]:
                if cl["kind"] not in CHECKED:
                    continue
                tag = _tag(u, cl)
                item = dict(kind=cl["kind"], text=cl["text"], evidence=tag)
                if tag.startswith("proved by "):
                    item["assurance"] = assurance(cl["evidence"], c["sha256"], s, cl["text"])
                if tag.startswith("refuted by ") and cl["evidence"].get("witness"):
                    item["counterexample"] = cl["evidence"]["note"]
                if "confirm intent" in cl["origin"]:
                    item["review_intent"] = True
                row["guarantees"].append(item)
            row["observed"] = ["%s: %s" % (d["kind"], d["text"]) for d in u["derived"]]
            if u.get("uses"):
                row["relies_on"] = ["%s:%s [%s]" % (x["path"], x["unit"], x["state"]) for x in u["uses"]]
            if changes := scope_changes(u):
                row["confirmation_changes"] = changes
                row["advice"] = "Review the previously confirmed scope. " + changes[0]["reason"]
            elif not u["clauses"]:
                row["advice"] = "No contract yet. Only the observed facts are known; specify it before relying on it."
            elif st == "checked":
                row["advice"] = "Establish each precondition at the call site. Check the evidence for each guarantee and review inferred intent."
            else:
                row["advice"] = f"Contract is {st}. Guarantees without current evidence are claims, not facts."
            rows.append(row)
    rows.sort(key=lambda r: (not r["guarantees"], r["path"]))
    return dict(symbol=symbol, matches=rows[:20], catalogue=f".anyproof/{CATALOGUE}")


def catalogue(db):
    """Summarize current evidence without running a solver or changing contracts."""
    from . import automatic
    idx, live = index(db), {}
    issues = {name: automatic.unseen_change(db, name, record, idx, live)
              for name, record in idx.records.items()}
    out = [
        "# Proof contracts",
        "",
        "This snapshot can go out of date. Run `anyproof status` before relying on a result.",
        "Establish each `requires` condition at the call site. A model proof covers only the",
        "encoded property under its assumptions. Translation validation and independent",
        "certificate checks are shown separately. End-to-end verification is not established.",
        "Passing tests and bounded searches cover only the cases checked. Review inferred",
        "rules against the intended behavior. Stale entries describe earlier work.",
        "",
    ]
    count = 0
    for name, c in idx.records.items():
        issue = issues[name]
        body = []
        for symbol, u in c["units"].items():
            if not u.get("clauses"):
                continue
            count += 1
            body += ["### `%s`" % (u.get("interface") or {}).get("text", symbol), ""]
            if issue:
                body.append(f"- state: **stale**. {issue} Refresh the affected contracts.")
            else:
                body.append(f"- state: **{state(u)}** (lines {u['lines'][0]}-{u['lines'][1]})")
                if u.get("doc"):
                    body.append(f"- summary: {u['doc']}")
            for cl in u["clauses"]:
                label = "stale" if issue else _tag(u, cl)
                if label.startswith("proved by "):
                    ev = cl["evidence"]
                    detail = assurance(ev, c["sha256"], symbol, cl["text"])
                    label = ("Lean kernel checked" if detail.get("kernel") else "model " + label)
                    if detail.get("certificate") == "checked":
                        label += ", certificate checked"
                        if "source_cases" in detail:
                            label += f", source replayed on {detail['source_cases']} inputs"
                    label += ", translation " + detail["translation"]
                if label.startswith("refuted by ") and cl["evidence"].get("witness"):
                    label += ", " + cl["evidence"]["note"]
                if not issue and "confirm intent" in cl["origin"]:
                    label += ", inferred intent needs review"
                body.append(f"- {cl['kind']}: `{cl['text']}` [{label}]")
            if not issue:
                for d in u["derived"]:
                    body.append(f"- observed {d['kind']}: {d['text']}")
            for x in u.get("uses", []):
                target = idx.nodes.get((x["path"], x["unit"]))
                status = "stale" if issue or issues.get(x["path"]) else (
                    state(target) if target else "inferred" if x.get("normal_return_sha") else "stale")
                need = ""
                if status != "stale" and x.get("requires"):
                    need = "; must establish " + "; ".join(f"`{t}`" for t in x["requires"])
                body.append(f"- relies on: `{x['unit']}` in {x['path']} [{status}]{need}")
            body.append("")
        if body:
            out += [f"## {name} ({c['language']})", ""] + body
    f = db.store / CATALOGUE
    require(not f.is_symlink(), "unsafe catalogue path")
    text = "\n".join(out) + "\n"
    if count == 0:
        if f.is_file():
            f.unlink()
        return None
    if not f.exists() or f.read_text() != text:
        with tempfile.NamedTemporaryFile(dir=f.parent, mode="w", delete=False) as t:
            t.write(text)
        os.replace(t.name, f)
    return f


def open_units(c):
    pending = {s: state(u) for s, u in c["units"].items() if state(u) in OPEN}
    pending.update(dict.fromkeys(c.get("removed", {}), "removed"))
    return pending


def is_open(db, name):
    """True when a stored contract for this file still has work. No write."""
    try:
        c = load(db, name)
    except (OSError, ValueError, KeyError, TypeError):
        return True
    return bool(c and open_units(c))


def guard_message(row):
    """Explain the local call condition without proposing a narrower caller domain."""
    prefix = {"source_checked": " Source replay confirmed this call.",
              "model_only": " Model only. Source replay unavailable."}.get(row.get("replay"), "")
    hint = row.get("guard_hint")
    if row.get("status") != "refuted" or not isinstance(hint, dict):
        return prefix
    if (hint.get("applied") is not False or not isinstance(hint.get("caller"), str)
            or "condition" not in hint):
        return prefix
    if hint["condition"] is None:
        return prefix + " No input reaching this call satisfies the helper in the integer model. Check the arguments or branch."
    return prefix + (f" In the integer model this call needs {hint['condition']} in {hint['caller']}. "
            "Handle other inputs before calling the helper.")


def headline(c, changes=None):
    """A short line for hook feedback."""
    report = view(c)
    groups = report["summary"]
    parts = [f"{k}: {', '.join(v[:12])}{' ...' if len(v) > 12 else ''}" for k, v in groups.items() if k != "removed"]
    text = "Contract %s | %s" % (file_for_name(c["path"]), "; ".join(parts))
    problems, proofs, inferred = [], [], []
    for symbol, unit in c["units"].items():
        for diff in report["units"][symbol].get("inference_changes", [])[:1]:
            problems.append(diff["message"])
        for change in scope_changes(unit):
            problems.append(f"{symbol} needs intent review. " + change["reason"][:500])
        if unit.get("translation_issue"):
            problems.append(unit["translation_issue"])
        if unit.get("example_conflict"):
            problems.append(unit["example_conflict"])
        count = 0
        other = set()
        for clause in unit["clauses"]:
            evidence = clause.get("evidence") or {}
            if (evidence.get("tool") != "z3-compose"
                    or evidence.get("fingerprint") != unit["fingerprint"]
                    or evidence.get("module_digest") != c["sha256"]):
                continue
            if evidence["status"] == "proved":
                if clause["kind"] != "ensures":
                    other.add(clause["kind"])
                    continue
                count += 1
                if "confirm intent" in clause["origin"] and symbol not in inferred:
                    inferred.append(symbol)
            else:
                problems.append(f"{symbol} {evidence['status']} {clause['text'][:130]}. "
                                + evidence.get("note", "")[:220])
        if count:
            proofs.append(f"Integer model for {symbol} proved {count} return rule" + ("s" if count != 1 else ""))
        if other:
            kinds = ["side effects" if k == "effects" else "exceptions" for k in sorted(other)]
            proofs.append(f"Integer model for {symbol} proved rules about " + " and ".join(kinds))
    if problems:
        text += " | " + " | ".join(problems[:3])
    comparisons = [f"{symbol} {doc_summary(unit['docstring_check'])}"
                   for symbol, unit in c["units"].items() if unit.get("docstring_check")]
    if comparisons:
        text += " | " + " | ".join(comparisons[:3])
    if proofs:
        text += " | Integer composition model — " + ", ".join(proofs[:8])
    if inferred:
        text += " | Review inferred intent for " + ", ".join(inferred[:8]) + " with anyproof status FILE."
    for symbol, unit in c["units"].items():
        for row in unit.get("boundaries", []):
            text += f" | {symbol} -> {row['target']} requires {row['requirement']} [{row['status']}] {row['note']}" + guard_message(row)
    for symbol, delta in (changes or {}).get("drift", {}).items():
        text += f" | {symbol} changed behaviour: " + ", ".join(delta[:4])
    touched = set((changes or {}).get("new", [])) | set((changes or {}).get("changed", [])) | set((changes or {}).get("context", []))
    for symbol in sorted(touched):
        for x in c["units"].get(symbol, {}).get("uses", [])[:4]:
            text += f" | {symbol} uses contracted {x['unit']} ({x['path']}, {x['state']})"
            if x.get("requires"):
                text += "; this caller must establish: " + "; ".join(x["requires"][:4])
    if (changes or {}).get("context"):
        text += " | contracted code this file uses changed; evidence is stale for: " + ", ".join(changes["context"][:8])
    if c.get("removed"):
        text += " | removed units still carry clauses: " + ", ".join(sorted(c["removed"])[:8])
    if groups.get("unspecified"):
        text += " | Write ensures clauses from the request with specify_contract."
    return text[:2400]


def file_for_name(name):
    label = re.sub(r"[^A-Za-z0-9._-]", "_", name)[-80:]
    return f".anyproof/{FOLDER}/{label}.{digest(name.encode())[:10]}.json"


def _current(db, path, expected_sha256):
    c, _ = refresh(db, path)
    require(
        not expected_sha256 or c["sha256"] == expected_sha256,
        "source changed; read the contract again",
    )
    return c


def _clean(items):
    out = []
    for text in items or []:
        require(isinstance(text, str), "clauses are strings")
        text = " ".join(text.split())
        require(0 < len(text) <= 2000, "empty or oversized clause")
        if text not in out:
            out.append(text)
    return out


def add(unit, kind, text, origin):
    for cl in unit["clauses"]:
        if cl["kind"] == kind and cl["text"] == text:
            return cl
    cl = dict(id="c%d" % unit["next"], kind=kind, text=text, origin=origin)
    unit["next"] += 1
    unit["clauses"].append(cl)
    return cl


def attach(unit, clause, status, tool, note="", *, preserve=False):
    e = dict(status=status, tool=tool, fingerprint=unit["fingerprint"], at=int(time.time()),
             obligation_sha256=obligation(unit, clause))
    if note:
        e["note"] = note[:300]
    prior = clause.get("evidence") or {}
    if (preserve and prior.get("fingerprint") == unit["fingerprint"] and prior.get("tool") != tool
            and prior.get("status") in {"proved", "refuted", "finding"}):
        # A different checker can add evidence without erasing a current
        # counterexample or demoting a proof to a bounded search.
        if prior["status"] in {"refuted", "finding"} or status not in FAIL:
            clause["secondary"] = e
            return
        clause["secondary"] = prior
    clause["evidence"] = e


@solver_session
def specify(db, path, symbol, expected_sha256="", requires=(), ensures=(), effects=(), raises=()):
    """Add intent clauses to one unit. Clauses are only ever added here."""
    c = _current(db, path, expected_sha256)
    require(symbol in c["units"], "unknown unit; choose one of: " + ", ".join(list(c["units"])[:40]))
    unit = c["units"][symbol]
    given = dict(requires=_clean(requires), ensures=_clean(ensures), effects=_clean(effects), raises=_clean(raises))
    require(any(given.values()), "supply at least one clause")
    existing = {(cl["kind"], cl["text"]) for cl in unit["clauses"]}
    additions = {(kind, text) for kind, texts in given.items() for text in texts} - existing
    require(len(unit["clauses"]) + len(additions) <= 40, "over 40 clauses for one unit")
    fresh = [add(unit, kind, text, "agent") for kind in KINDS for text in given[kind]]
    invalidate_obligations(unit)
    unit.pop("waived", None)
    if c["path"].endswith(".py"):
        from . import batches, examples
        with (db.root / c["path"]).open("rb") as source:
            examples.infer(db, c, source.read(65537))
        if symbol in batches.NAMES:
            with (db.root / c["path"]).open("rb") as source:
                batches.infer(c, source.read(65537))
    notes = []
    assumed = any(cl["kind"] == "requires" for cl in unit["clauses"])
    for cl in fresh:
        if cl["kind"] != "ensures" or cl.get("evidence") or "." in symbol:
            continue
        if not any(a.supports(c["path"]) for a in planner.ADAPTERS):
            continue
        try:
            r = planner.run(db, c["path"], symbol, cl["text"], "auto", c["sha256"])
        except (ValueError, KeyError, TypeError, RecursionError, UnicodeDecodeError):
            continue
        if not r["attempts"]:
            continue
        a = r["attempts"][-1]
        if a["tool"] in ("z3-compose", "z3-batch"):
            # The in-memory requirements below supersede the saved planning snapshot.
            continue
        if assumed and a["status"] in FAIL:
            notes.append(f"{cl['id']}: built-in check ignores requires clauses; result {a['status']} not recorded")
            continue
        attach(unit, cl, a["status"], a["tool"], str(a.get("obligation", "")))
        if a["tool"] == "z3-examples" and a["status"] == "refuted" and "witness" in r["plan"]:
            cl["evidence"].update(witness=r["plan"]["witness"], module_digest=c["sha256"])
        witness = (a.get("evidence") or {}).get("witness")
        notes.append(f"{cl['id']}: {a['status']} by {a['tool']}" + (f" witness {witness}" if witness else ""))
    if c["path"].endswith(".py"):
        from . import composition
        with (db.root / c["path"]).open("rb") as stream:
            composition.inspect(db, c, stream.read(65537))
        examples.ensure_current(db, c)
        require(recipes.hash_file(db.root / db.relative(c["path"])) == c["sha256"],
                "Source changed during specification. Refresh the contract and retry.")
    # A helper can change the caller's proof obligation without changing
    # the file or the caller's own clauses. Persist the replay result now.
    if given["requires"] and any(
            isinstance(receipt := (cl.get(key) or {}).get("certificate"), LeanReceipt)
            and (receipt.get("helper") == _simple(symbol) or
                 (isinstance(receipt.get("helper"), list) and _simple(symbol) in receipt["helper"]))
            for other in c["units"].values() for cl in other["clauses"]
            for key in ("evidence", "secondary")):
        replay_saved(db, c["path"], c)
    store(db, c)
    callers = propagate(db, c["path"])
    if callers:
        notes.append("callers to recheck, their evidence is now stale: " + ", ".join(callers[:12]))
    return dict(contract=view(c, db)["units"][symbol], notes=notes, next=guidance(c, symbol))


def waive(db, path, symbols, reason, expected_sha256=""):
    """Record that units need no contract. A unit with clauses cannot be waived."""
    reason = " ".join(str(reason).split())
    require(12 <= len(reason) <= 400, "give a specific reason of 12 to 400 characters")
    c = _current(db, path, expected_sha256)
    require(symbols and all(s in c["units"] for s in symbols), "unknown unit")
    for s in symbols:
        require(not c["units"][s]["clauses"], s + " already has clauses; keep them")
        c["units"][s]["waived"] = reason
    store(db, c)
    return view(c)["summary"]


def drop(db, path, symbol, clause_id):
    """Human-run removal of a clause. Not exposed over MCP."""
    c, _ = refresh(db, path)
    pool = c["units"].get(symbol) or c.get("removed", {}).get(symbol)
    require(pool, "unknown unit")
    keep = [cl for cl in pool["clauses"] if cl["id"] != clause_id]
    require(len(keep) < len(pool["clauses"]), "unknown clause id")
    pool["clauses"] = keep
    invalidate_obligations(pool)
    if symbol in c.get("removed", {}) and not keep:
        del c["removed"][symbol]
        if not c["removed"]:
            del c["removed"]
    store(db, c)
    return view(c)


def verdicts(stdout):
    """Per-clause lines a harness may print: AP-CLAUSE <id> pass|fail|review <note>."""
    out = {}
    for line in (stdout or "").splitlines():
        m = re.match(r"AP-CLAUSE (c\d+) (pass|fail|review)\b ?(.*)", line)
        if m:
            cid, verdict, note = m.groups()
            if verdict == "pass" and note.startswith("Not confirmed"):
                verdict = "review"  # older generated harnesses
            ranks = {"pass": 0, "review": 1, "fail": 2}
            if cid not in out or ranks[verdict] > ranks[out[cid][0]]:
                out[cid] = (verdict, note)
    return out


def bind(db, plan, status, tool, clause_ids=(), note="", per=None):
    """Attach a real run's outcome to the clauses it checked."""
    name = plan["path"]
    if not enabled() or role(name) != "code" or not plan.get("symbol"):
        return []
    c, _ = refresh(db, name)
    if c["sha256"] != plan["sha256"]:
        return []
    if plan.get("origin") == "inferred" and plan.get("inferred_results"):
        # refresh already attached source-bound evidence. Generic binding would
        # discard the module digest and could overwrite a reviewed clause.
        return []
    unit = resolve(c, plan["symbol"])
    if not unit:
        return []
    if clause_ids and tool.startswith("recipe:"):
        step = next((s for s in plan.get("steps", []) if s["tool"] == tool), {})
        if (step.get("clauses") != list(clause_ids)
                or step.get("contract_scope") != recipe_scope(unit, clause_ids)):
            return []
    claim = " ".join(plan["claim"].split())
    if not clause_ids and tool.startswith("recipe:") and len(claim) <= 2000:
        add(unit, "ensures", claim, tool)
    hit = [
        cl
        for cl in unit["clauses"]
        if cl["kind"] in CHECKED
        and (cl["id"] in clause_ids if clause_ids else cl["text"] == claim)
    ]
    for cl in hit:
        verdict, detail = (per or {}).get(cl["id"], (None, ""))
        if verdict == "fail":
            attach(unit, cl, "refuted", tool, detail, preserve=True)
        elif verdict == "review":
            attach(unit, cl, "review_required", tool, detail, preserve=True)
        elif verdict == "pass" and status in PASS | FAIL:
            attach(unit, cl, status if status in PASS else "tests_passed", tool, detail, preserve=True)
        else:
            attach(unit, cl, status, tool, note, preserve=True)
    if hit:
        store(db, c)
    return [cl["id"] for cl in hit]


def resolve(c, symbol):
    """The unit a check is about. A whole-file contract accepts any symbol name."""
    return c["units"].get(symbol) or c["units"].get(units.FILE_UNIT)


def adopt(db, name, symbol, claim, origin):
    """Make the claim of a new check a clause of the unit it targets."""
    if not enabled() or role(name) != "code":
        return None
    c, _ = refresh(db, name)
    unit = resolve(c, symbol)
    claim = " ".join(claim.split())
    if not unit or not 0 < len(claim) <= 2000:
        return None
    cl = add(unit, "ensures", claim, origin)
    unit.pop("waived", None)
    store(db, c)
    return cl["id"]


def hypothesis(db, name, symbol, claim, status, tool):
    """Record a name-based guess and its built-in result as a clause to confirm."""
    c, _ = refresh(db, name)
    unit = c["units"].get(symbol)
    if not unit:
        return
    cl = add(unit, "ensures", claim, "name heuristic; confirm intent")
    attach(unit, cl, status, tool)
    store(db, c)


def guidance(c, symbol=None):
    todo = []
    for s, st in open_units(c).items():
        if symbol and s != symbol:
            continue
        if st == "stale" and (diff := inference_changes(c, s)):
            todo.append(diff[0]["message"])
        elif st == "removed":
            todo.append(f"{s}: review callers and restore the unit or ask its owner to retire the clauses")
        elif st == "unspecified":
            todo.append(f"{s}: state what the caller can rely on (ensures), plus requires, effects, raises")
        elif st == "refuted":
            todo.append(f"{s}: a clause failed. Fix the code or show the witness; do not weaken the clause")
        elif st == "failing":
            todo.append(f"{s}: its check exited nonzero. Read the log to tell a violated clause from a broken harness")
        else:
            todo.append(
                f"{s}: {st}. Rerun its recipe, call contract_check for Python expression clauses, "
                "or create_check with clauses=[ids] for a native harness"
            )
    return todo[:40]


def render(c, symbol=None):
    """Comment block for reviewers. Clauses are prose unless a tool checked them."""
    mark = COMMENT.get(Path(c["path"]).suffix.lower(), "//")
    out = []
    for s, u in c["units"].items():
        if symbol and s != symbol:
            continue
        out.append(f"{mark} contract {s}  [{state(u)}]")
        if u.get("waived"):
            out.append(f"{mark}   waived: {u['waived']}")
        for cl in u["clauses"]:
            e = cl.get("evidence")
            tag = "assumed" if cl["kind"] == "requires" else (
                "unchecked" if not e else e["status"] if e["fingerprint"] == u["fingerprint"] else "stale"
            )
            if tag == "proved":
                tag = "model proved"
            out.append(f"{mark}   @{cl['kind']} {cl['text']}  [{cl['id']} {tag}]")
        for d in u["derived"]:
            out.append(f"{mark}   observed {d['kind']}: {d['text']}")
    return "\n".join(out)


def coverage(db, names=None, write=True):
    """Refresh stored contracts and count unit states across the project."""
    total, files = {}, {}
    idx = index(db)
    for name in names if names is not None else paths(db):
        try:
            c, _ = refresh(db, name, write, idx)
        except (OSError, ValueError, KeyError, TypeError, RecursionError) as e:
            files[name] = dict(error=str(e)[:200])
            total["error"] = total.get("error", 0) + 1
            continue
        s = {k: len(v) for k, v in view(c)["summary"].items()}
        files[name] = s
        for k, v in s.items():
            total[k] = total.get(k, 0) + v
    return dict(units=total, files=files)


def cli(db, argv):
    import argparse

    from . import automatic

    if argv[0] == "certify":
        parser = argparse.ArgumentParser(prog="anyproof certify")
        parser.add_argument("--save", action="store_true", help="Save a freshly checked standalone claim for replay.")
        parser.add_argument("--definitions-only", action="store_true",
                            help="Check a stored Python caller assuming fixed imported definitions. Conditional success exits 4.")
        parser.add_argument("path")
        parser.add_argument("symbol", nargs="?")
        parser.add_argument("claim", nargs="?")
        parser.add_argument("--requires", type=json.loads, default=argparse.SUPPRESS)
        args = parser.parse_args(argv[1:])
        if args.save:
            if args.definitions_only or not args.symbol or not args.claim or not hasattr(args, "requires"):
                parser.error("--save requires one exact unconditional stored claim and --requires JSON.")
            result = save_proof(db, args.path, args.symbol, args.claim, args.requires)
        elif not args.definitions_only and args.symbol is None and not hasattr(args, "requires"):
            result = certify_file(db, args.path)
        elif args.symbol and args.claim and hasattr(args, "requires"):
            result = source_proof(db, args.path, args.symbol, args.claim, args.requires,
                                  definitions_only=args.definitions_only)
        else:
            parser.error("Supply FILE alone or FILE SYMBOL CLAIM --requires JSON.")
        print(json.dumps(public_result(result), indent=2))
        if result["status"] == "conditional_kernel_checked":
            return 4
        return 0 if result["status"] in ("kernel_checked", "all_claims_checked") else 2
    parser = argparse.ArgumentParser(prog="contract")
    parser.add_argument("action", choices=["contract", "contracts", "use", "catalogue"])
    parser.add_argument("path", nargs="?")
    parser.add_argument("--render", action="store_true", help="print a comment block")
    parser.add_argument("--drop", nargs=2, metavar=("UNIT", "CLAUSE_ID"))
    parser.add_argument("--all", action="store_true", help="contracts: also create drafts for every program file")
    args = parser.parse_args(argv)
    if args.action == "use":
        require(args.path, "use NAME | Class.method | path:NAME")
        result = lookup(db, args.path)
        print(json.dumps(public_result(result), indent=2))
        return 0 if result["matches"] else 2
    if args.action == "catalogue":
        coverage(db)
        f = catalogue(db)
        print(f.read_text() if f else "No contracts with clauses yet.")
        return 0
    if args.action == "contract":
        require(args.path, "contract FILE [--render] [--drop UNIT CLAUSE_ID]")
        if args.drop:
            result = drop(db, args.path, *args.drop)
            automatic.settle(db, db.relative(args.path))
        else:
            c, _ = refresh(db, args.path)
            if args.render:
                print(render(c))
                return 0
            result = view(c, db)
            result["next"] = guidance(c)
        groups = result["summary"]
        print(json.dumps(public_result(result), indent=2))
    else:
        names = None
        if args.all:
            seen = automatic.scan(db, time.monotonic() + 60)
            names = sorted(set(paths(db)) | {n for n in seen if role(n) == "code"})
        result = coverage(db, names)
        groups = result["units"]
        print(json.dumps(public_result(result), indent=2))
    if "refuted" in groups:
        return 3
    return 2 if set(groups) & (OPEN | {"error", "removed"}) else 0
