"""Track external checks separately from the proved contract ledger."""

import json
import re

from . import planner
from .core import require


def directory(db):
    folder = db.store / "bindings"
    require(not folder.is_symlink(), "invalid binding directory")
    return folder


def binding(db, name, tool):
    p = planner.plan(db, name, tool=tool)
    require("plan_id" in p and len(p["steps"]) == 1, "choose one recipe:NAME")
    s = p["steps"][0]
    return p, dict(
        version=1,
        path=p["path"],
        tool=tool,
        claim=p["claim"],
        symbol=p["symbol"],
        kind=s["kind"],
        recipe_sha256=s["recipe_sha256"],
        fixed_inputs={k: v for k, v in s["inputs"].items() if k != p["path"]},
    )


def pin(db, path, tool):
    require(
        tool.startswith("recipe:")
        and re.fullmatch("[A-Za-z0-9][A-Za-z0-9._-]{0,99}", tool[7:]),
        "choose recipe:NAME",
    )
    p, b = binding(db, path, tool)
    folder = directory(db)
    folder.mkdir(parents=True, exist_ok=True)
    file = folder / (tool[7:] + ".json")
    require(not file.exists(), "binding exists; refusing to overwrite")
    r = planner.run(db, path, tool=tool, expected_plan=p["plan_id"], allow_project=True)
    require(
        r["status"] == "tests_passed"
        or (b["kind"] == "verification" and r["status"] == "review_required"),
        "baseline did not run successfully",
    )
    record = dict(binding=b, baseline_source=p["sha256"], baseline_status=r["status"])
    with file.open("x") as f:
        json.dump(record, f, sort_keys=True, indent=2)
    return r


def audit(db, execute=False):
    reports = []
    for file in sorted(directory(db).glob("*.json")):
        report = {"tool": "recipe:" + file.stem, "status": "incomplete"}
        try:
            require(
                not file.is_symlink()
                and file.is_file()
                and file.stat().st_size < 256000,
                "invalid binding",
            )
            row = json.loads(file.read_bytes())
            old = row["binding"]
            report["path"] = old["path"]
            require(old["tool"] == report["tool"], "invalid tool binding")
            p, b = binding(db, old["path"], old["tool"])
            report["source_changed"] = row["baseline_source"] != p["sha256"]
            report["claim"] = p["claim"]
            require(b == old, "contract, harness or dependency changed; review binding")
            require(p["order"], "executable unavailable")
            if execute:
                r = planner.run(
                    db,
                    p["path"],
                    tool=old["tool"],
                    expected_plan=p["plan_id"],
                    allow_project=True,
                )
                report.update(status=r["status"], attempts=r["attempts"])
            else:
                report["status"] = (
                    "pending_recheck"
                    if report["source_changed"]
                    else "inputs_unchanged"
                )
        except (OSError, ValueError, KeyError, TypeError) as e:
            report["error"] = str(e)
        reports.append(report)
    return reports
