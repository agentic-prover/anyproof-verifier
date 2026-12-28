"""Store a new, agent-authored harness and recipe without replacing an existing check."""

import json
import re
import tempfile
from pathlib import Path

from . import contracts, planner, recipes
from .core import Project, require


def create(
    db,
    path,
    symbol,
    claim,
    expected_sha256,
    name,
    extension,
    harness,
    argv,
    kind="test",
    pass_marker="",
    dependencies=None,
    clauses=None,
):
    source = db.relative(path)
    require(
        not source.startswith(".anyproof/"),
        "target a program, not a AnyProof artifact",
    )
    require(
        recipes.hash_file(db.root / source) == expected_sha256, "stale source; replan"
    )
    require(re.fullmatch(r"[A-Za-z0-9][a-zA-Z0-9_-]{0,60}", name), "invalid check name")
    require(
        re.fullmatch(r"[a-zA-Z0-9][A-Za-z0-9_.-]{0,24}", extension),
        "invalid harness extension",
    )
    require(
        0 < len(harness.encode()) <= 131072
        and harness.strip()
        and "\x00" not in harness,
        "invalid harness",
    )
    require("{harness}" in argv, "include a {harness} argument")
    h = f".anyproof/harnesses/{name}.{extension}"
    recipe = f".anyproof/recipes/{name}.json"
    data = dict(
        version=1,
        source=source,
        symbol=symbol,
        claim=claim,
        kind=kind,
        argv=argv,
        harness=h,
        dependencies=dependencies or [],
    )
    if clauses:
        known = contracts.resolve(contracts.refresh(db, source)[0], symbol) or {}
        ids = {c["id"] for c in known.get("clauses", [])}
        require(set(clauses) <= ids, "unknown clause id for this unit")
        data["clauses"] = list(clauses)
        data["contract_scope"] = contracts.recipe_scope(known, data["clauses"])
    if kind == "test":
        data["pass_marker"] = pass_marker
    raw = json.dumps(data, indent=2) + "\n"
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / recipe
        p.parent.mkdir(parents=True)
        p.write_text(raw)
        list(recipes.catalog(Project(tmp, {})))
    for dep in data["dependencies"]:
        require(
            dep == db.relative(dep) and (db.root / dep).is_file(),
            "missing or invalid dependency",
        )
    for dest in (recipe, h):
        f = db.root / db.relative(dest)
        require(not f.exists(), "check already exists; refusing to replace")
        f.parent.mkdir(parents=True, exist_ok=True)
    with (db.root / h).open("x", encoding="utf8") as out:
        out.write(harness)
    if not clauses:
        adopted = contracts.adopt(db, source, symbol, claim, "recipe:" + name)
        if adopted:
            data["clauses"] = [adopted]
            unit = contracts.resolve(contracts.load(db, source), symbol)
            data["contract_scope"] = contracts.recipe_scope(unit, [adopted])
            raw = json.dumps(data, indent=2) + "\n"
    with (db.root / recipe).open("x", encoding="utf8") as out:
        out.write(raw)
    return dict(
        recipe=recipe, harness=h, plan=planner.plan(db, source, tool="recipe:" + name)
    )
