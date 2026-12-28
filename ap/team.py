"""Versioned JSON rules, reviewable team contracts and explicit native checks."""
import json
from pathlib import Path
import os
import tempfile

from . import gate, contracts, automatic
from .core import require, digest

BASE = Path(__file__).resolve().parent
BUILTINS = BASE.parent / "rules"


def save(path, text, replace=False):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not replace:
        with path.open("x",encoding="utf8") as f:
            f.write(text)
    else:
        with tempfile.NamedTemporaryFile("w",dir=path.parent,delete=False,encoding="utf8") as f:
            f.write(text)
        os.replace(f.name,path)


def rules(db):
    out = {}
    for folder in (BUILTINS, gate.safe(db.root,".anyproof/rules")):
        for path in sorted(folder.glob("*.json")):
            obj = gate.rule(gate.read(path))
            require(path.stem == obj["id"] and path.stem not in out, "rule id conflict")
            out[path.stem] = obj
    return out


def pack(db, action, value):
    if action == "validate" or action == "install":
        require(value, "provide a JSON rule file")
        obj = gate.rule(gate.read(Path(value)))
        if action == "install":
            require(obj["id"] not in rules(db), "rule already exists")
            save(gate.safe(db.root, ".anyproof/rules/"+obj["id"]+".json"), gate.encode(obj)+"\n")
        print(action, obj["id"], len(obj["cases"]), "cases")
    elif action == "show":
        require(value in rules(db), "unknown rule")
        print(json.dumps(rules(db)[value],indent=2))
    else:
        for key, obj in rules(db).items():
            print(f"{key:15} {len(obj['cases']):3} cases   {obj['description']}")
    return 0


def protect(db, file, symbol, key):
    path = gate.safe(db.root,".anyproof/team.json")
    name = db.relative(file)
    require((db.root/name).is_file(), "source missing")
    obj = rules(db).get(key)
    require(obj, "unknown rule, try anyproof rules")
    data = gate.read(path) if path.exists() else {"version":1,"checks":[]}
    if path.exists():
        gate.validate(data)
    data["checks"].append(dict(file=name,symbol=symbol,rule=obj))
    gate.validate(data)
    text = json.dumps(data,indent=2)+"\n"
    require(len(text.encode())<=524288,"team manifest too large")
    save(path,text,replace=path.exists())
    print(f"Protected {name} · {symbol} with {key}. Review .anyproof/team.json and run anyproof verify --run.")
    return 0


def setup_ci(db):
    gate.validate(gate.read(gate.safe(db.root,".anyproof/team.json")))
    pairs = [(gate.safe(db.root,name),(BASE/source).read_text()) for name,source in
             [(".github/workflows/anyproof.yml","workflow.yml"),(".github/anyproof/check.py","gate.py")]]
    for path, text in pairs:
        require(not path.exists() or path.read_text()==text, f"existing file differs: {path}")
    for path, text in pairs:
        if not path.exists():
            save(path,text)
    print("Commit .anyproof/team.json, .github/anyproof/check.py and .github/workflows/anyproof.yml together.")
    print("The base branch must contain these files before PR checks run. Use GitHub-hosted runners only.")
    return 0


def verify(db, run):
    path = gate.safe(db.root,".anyproof/team.json")
    data = gate.read(path)
    checks = gate.validate(data)
    if not run:
        for item in checks:
            print(item["file"], item["symbol"], item["rule"]["id"], len(item["rule"]["cases"]), "cases")
        print("Dry run. Use anyproof verify --run only for trusted code.")
        return 0
    hashes = {item["file"]: digest(gate.safe(db.root,item["file"]).read_bytes())
              for item in checks if gate.safe(db.root,item["file"]).is_file()
              and (db.root/item["file"]).stat().st_size<=1048576}
    rows = gate.run(db.root,data)
    require(gate.read(path)==data,"team requirements changed during verification")
    for item, row in zip(checks,rows):
        name = item["file"]
        if name not in hashes:
            continue
        c,_ = contracts.refresh(db,name,write=False)
        require(c["sha256"]==hashes[name],"source changed during verification")
        unit = contracts.resolve(c,item["symbol"])
        if not unit:
            row.update(state="error",note="cannot identify function in source")
            continue
        origin = "team:"+item["rule"]["id"]+":"+item["symbol"]
        text = item["rule"]["description"]+" ["+item["rule"]["id"]+" / "+item["symbol"]+"]"
        cl = contracts.add(unit,"ensures",text,origin)
        require(cl["origin"]==origin, "existing clause conflicts with team check")
        unit.pop("waived",None)
        contracts.attach(unit,cl,"command_failed" if row["state"]=="failing" else row["state"],
                         gate.LANG[Path(name).suffix],row["note"])
        cl["evidence"].update(team_digest=digest(gate.encode(item).encode()),source_digest=hashes[name])
        contracts.store(db,c)
        automatic.settle(db,name)
    return gate.report(rows)


def integration(db, action, file):
    """Exchange recipe metadata only. Running the command remains explicit."""
    from . import recipes
    from .core import Project
    if action=="list":
        for r in recipes.catalog(db):
            print(r["id"],ascii(r["source"]),ascii(r["argv"]))
        return 0
    require(file,"provide a recipe JSON file")
    origin = Path(file)
    require(origin.suffix==".json","recipe must be a JSON file")
    obj=gate.read(origin)
    raw=gate.encode(obj)+"\n"
    require(isinstance(obj,dict) and isinstance(obj.get("argv"),list),"invalid integration")
    with tempfile.TemporaryDirectory() as tmp:
        staging=Project(tmp,{})
        save(staging.store/"recipes"/origin.name,raw)
        record=next(recipes.catalog(staging))
    for key in [record["source"],*record.get("dependencies",[]),record.get("harness")]:
        if key:
            require(gate.safe(db.root,key).is_file(),"missing local input: "+key)
    print("Review executable and inputs before running:",ascii(record["argv"]))
    if action=="install":
        save(gate.safe(db.root,".anyproof/recipes/"+origin.name),raw)
        print("Installed",record["id"],"without executing it.")
    return 0
