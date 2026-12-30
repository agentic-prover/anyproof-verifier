"""Proof records and the contract lock.

A record is what a reviewer reads instead of the code: for each function the contract, the
result in the tool's own words, what was explored, which invariants and callee contracts the
result rests on, and what is trusted. It is written from the stored result and adds nothing.

The lock holds the contracts a person approved. A later contract that asks more of the callers
or promises less than the approved one is reported as weakened, whatever the verdict under it."""
import json
import os
import re
from pathlib import Path

LOCK = Path(".anyproof") / "contracts.lock.json"


def clauses(spec):
    spec = spec or {}
    simple = spec.get("simple") or {}

    def full(c):        # a promise that names a simple version is about that version as it stands
        used = [g for g in sorted(simple) if re.search(r"\b%s\s*\(" % re.escape(g), c)]
        return c + "".join(" [%s as in %s]" % (g, simple[g]) for g in used)
    return {"requires": sorted(spec.get("requires", [])), "ensures": sorted(map(full, spec.get("ensures", []))),
            "raises": sorted("%s: %s" % (k.split(":", 1)[-1], v) for k, v in (spec.get("raises") or {}).items())}


def read_lock(root):
    try:
        return json.loads((Path(root) / LOCK).read_text())
    except (OSError, ValueError):
        return {}


def lock(root, reports):
    """Record the present contracts of these files as approved. Returns how many functions."""
    data = read_lock(root)
    count = 0
    for r in reports:
        entry = {}
        for name, spec in (r.get("specs") or {}).items():
            c = clauses(spec)
            if any(c.values()):
                entry[name] = c
                count += 1
        if entry:
            data[r["path"]] = entry
        else:
            data.pop(r["path"], None)
    file = Path(root) / LOCK
    file.parent.mkdir(parents=True, exist_ok=True)
    tmp = file.with_suffix(".tmp%d" % os.getpid())
    tmp.write_text(json.dumps(data, indent=1, sort_keys=True))
    os.replace(tmp, file)
    return count


def weakened(approved, now):
    """What the present contract gives up against the approved one: [text]. Dropping a requires
    clause or adding an ensures clause only strengthens it and is not listed."""
    out = []
    for c in now["requires"]:
        if c not in approved["requires"]:
            out.append("new requires clause '%s'" % c)
    for c in approved["ensures"]:
        if c not in now["ensures"]:
            out.append("ensures clause '%s' removed or changed" % c)
    for c in now["raises"]:
        if c not in approved["raises"]:
            out.append("new or changed raises clause '%s'" % c)
    return out


def apply_lock(root, report):
    """Mark functions whose contract is weaker than the approved one. The verdict found under the
    weaker contract is kept beside the mark and is never shown as the function's result."""
    approved = read_lock(root).get(report.get("path"), {})
    if not approved:
        return report
    specs = report.get("specs") or {}
    present = {f["name"] for f in report.get("functions", [])}
    for f in report.get("functions", []):
        if f["name"] not in approved:
            continue
        gone = weakened(approved[f["name"]], clauses(specs.get(f["name"])))
        if gone:
            f["under_weaker_contract"] = f["status"]
            f["status"] = "contract_weakened"
            f["reason"] = ("the contract is weaker than the one that was approved: %s. Restore the approved "
                           "contract, or ask the person who approved it" % "; ".join(gone))
            f["weakened"] = gone
    missing = sorted(set(approved) - present)
    if missing:
        report["approved_functions_missing"] = missing
    return report


def text(report, words):
    """The record of one file, as Markdown."""
    out = ["# Proof record: %s" % report.get("path"), ""]
    if report.get("error"):
        return "\n".join(out + ["Not analysed: %s" % report["error"], ""])
    out += ["Method: %s. Each function is run for real under a tracer, each run is replayed in a solver, and "
            "exploration continues until every branch outcome was run or shown impossible."
            % report.get("method", "traced execution"), ""]
    specs = report.get("specs") or {}
    for f in report.get("functions", []):
        u = f.get("universal") or {}
        c = clauses(specs.get(f["name"]))
        out += ["## %s (line %s)" % (f["name"], f.get("line") or "?"), ""]
        if any(c.values()):
            out += ["Contract:"] + ["- %s: %s" % (k, x) if k != "raises" else "- raises %s" % x
                                    for k in ("requires", "ensures", "raises") for x in c[k]] + [""]
        else:
            out += ["Contract: none. Only freedom from failures was checked.", ""]
        out += ["Result: **%s**" % words.get(f["status"], f["status"]), ""]
        if f.get("reason"):
            out += [f["reason"], ""]
        for item in u.get("failures", []) if f["status"] == "counterexample_confirmed" else []:
            out += ["Failing input: `%s` gives %s%s (%s)." % (
                json.dumps(item.get("inputs")), item.get("outcome"),
                ", breaking `%s`" % item["clause"] if item.get("clause") else "", item.get("evidence")), ""]
        facts = []
        if u.get("paths") is not None:
            facts.append("Runs of the real function: %d" % u["paths"])
        if u.get("invariants_found"):
            for line, ts in sorted(u["invariants_found"].items(), key=lambda kv: int(kv[0])):
                shown = re.sub(r"_ap_i\d+", "position", re.sub(r"_ap_n\d+", "bound", " and ".join(ts)))
                facts.append("Loop at line %s, invariant found automatically and then checked (position and "
                             "bound are the for loop's own counter and limit): `%s`" % (line, shown))
        elif u.get("loops_with_invariants"):
            facts.append("Loops with a written invariant, checked: lines %s"
                         % ", ".join(str(x) for x in u["loops_with_invariants"]))
        if u.get("relies_on_contracts"):
            facts.append("Calls covered by the callee's contract (each proved separately): %s"
                         % ", ".join(u["relies_on_contracts"]))
        if u.get("assumed_types"):
            facts.append("Parameter types taken from defaults, not declared: %s"
                         % ", ".join("%s: %s" % tuple(t) for t in u["assumed_types"]))
        if u.get("raises_explicitly"):
            facts.append("Raises on purpose (listed as behaviour, not as a failure): %s"
                         % ", ".join(u["raises_explicitly"]))
        b = f.get("backend") or {}
        if b.get("tool") and f["status"] in ("tool_proved", "potential_counterexample", "bounded_proof", "bounded_no_violation") \
                and f.get("engine_status"):
            facts.append("Decided by %s %s (%s). Traced execution alone: %s" % (
                b["tool"], b.get("version") or "", b.get("method") or "", words.get(f["engine_status"], f["engine_status"])))
            if b.get("translated_contract"):
                facts.append("Contract as given to %s: `%s`" % (b["tool"], b["translated_contract"]))
            if b.get("trust"):
                facts.append("Trusted: " + b["trust"])
        if u.get("cases") and f["status"] == "paths_proved":
            facts.append("What the code does, by case (a description of the code, not a contract): "
                         + "; ".join("`%s`" % c for c in u["cases"]))
        if f.get("disagreement"):
            facts.append("DISAGREEMENT: " + f["disagreement"])
        if f["status"] == "paths_proved":
            facts.append("Not claimed: that loops terminate")
        if u.get("trusted"):
            facts.append("Trusted: " + "; ".join(u["trusted"]))
        out += ["- " + x for x in facts] + ([""] if facts else [])
    return "\n".join(out)


def write(root, reports, words):
    """Write one record per file under .anyproof/records. Returns the paths written."""
    done = []
    for r in reports:
        file = Path(root) / ".anyproof" / "records" / (r["path"] + ".md")
        file.parent.mkdir(parents=True, exist_ok=True)
        ignore = Path(root) / ".anyproof" / "records" / ".gitignore"
        if not ignore.exists():
            ignore.write_text("*\n")        # records are local until someone chooses to share them
        file.write_text(text(r, words))
        done.append(str(file))
    return done
