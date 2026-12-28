"""Standalone PR checker. Standard library only. Native cases run project code."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LANG = {".py": "python", ".js": "node", ".mjs": "node", ".cjs": "node",
        ".ts": "node", ".mts": "node", ".cts": "node", ".rb": "ruby"}
RUN = {
"python": """import json, runpy, sys
f = runpy.run_path(sys.argv[1])[sys.argv[2]]
print(json.dumps([f(*args) for args in json.load(sys.stdin)], allow_nan=False))
""",
"node": """const fs = require('node:fs');
(async () => {
 const mod = await import(require('node:url').pathToFileURL(process.argv[1]).href);
 const name = process.argv[2];
 const f = mod[name] ?? mod.default?.[name] ?? mod.default;
 if (typeof f !== 'function' || (f === mod.default && f.name !== name)) throw Error('Missing named export '+name);
 const result=[];
 const originalRandom=Math.random;
 for(const test of JSON.parse(fs.readFileSync(0,'utf8'))) {
   try {
     if(Object.hasOwn(test,'random')) Math.random=()=>test.random;
     const value=await f(...test.args);
     const encoded=JSON.stringify(value,(_,v)=>{
       if(typeof v==='undefined' || typeof v==='function' || typeof v==='symbol' ||
          (typeof v==='number' && !Number.isFinite(v))) throw Error(String(v));
       return v;
     });
     result.push({value:JSON.parse(encoded)});
   } catch (e) {
     result.push({failure:String(e?.message??e).slice(0,180)});
   } finally { Math.random=originalRandom; }
 }
 console.log(JSON.stringify(result));
})().catch(e=>{console.error(e.message);process.exit(1)});
""",
"ruby": """require 'json'
load ARGV[0]
f = method(ARGV[1])
puts JSON.generate(JSON.parse(STDIN.read).map { |args| f.call(*args) })
"""
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def safe(root, name):
    need(isinstance(name, str) and name and not Path(name).is_absolute(), "expected a relative path")
    p = root / name
    need(p.resolve() == p and p.is_relative_to(root) and p.relative_to(root).as_posix() == name,
         "unsafe path")
    return p


def read(path):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 524288,
         "missing, linked or oversized file: " + str(path))
    return json.loads(path.read_bytes())


def rule(obj):
    need(isinstance(obj, dict) and set(obj) == {"id", "version", "description", "cases"}
         and obj["version"] == 1, "expected a version 1 data-only rule")
    need(isinstance(obj["id"], str) and re.fullmatch("[a-z][a-z0-9-]{0,47}", obj["id"]), "invalid rule id")
    desc = obj["description"]
    need(isinstance(desc, str) and desc.strip() and desc.isprintable() and len(desc) <= 240, "invalid description")
    cases = obj["cases"]
    need(isinstance(cases, list) and 1 <= len(cases) <= 100, "expected 1 to 100 cases")
    for c in cases:
        need(isinstance(c, dict) and set(c) in ({"args", "expect"}, {"args","expect","random"}) and isinstance(c["args"], list),
             "each case needs args and expect")
        if "random" in c:
            need(type(c["random"]) in (int,float) and 0 <= c["random"] < 1,
                 "random must be a number from 0 inclusive to 1 exclusive")
    need(len(encode(obj)) <= 65536, "rule too large")
    return obj


def validate(data):
    need(isinstance(data, dict) and set(data) == {"version","checks"} and data["version"] == 1,
         "invalid team manifest")
    checks = data["checks"]
    need(isinstance(checks,list) and 1 <= len(checks) <= 100, "expected 1 to 100 protected functions")
    seen = set()
    for item in checks:
        need(isinstance(item,dict) and set(item)=={"file","symbol","rule"}, "invalid team check")
        name, symbol = item["file"], item["symbol"]
        need(isinstance(name,str) and name.isprintable() and Path(name).suffix in LANG and
             not Path(name).is_absolute() and ".." not in Path(name).parts and Path(name).as_posix()==name,
             "unsupported or unsafe source path")
        need(isinstance(symbol,str) and re.fullmatch("[A-Za-z_][A-Za-z0-9_]{0,99}",symbol), "invalid symbol")
        key = (name, symbol, rule(item["rule"])["id"])
        need(LANG[Path(name).suffix]=="node" or all("random" not in c for c in item["rule"]["cases"]),
             "fixed random draws require JavaScript or TypeScript")
        need(key not in seen, "check already protected")
        seen.add(key)
    need(len(encode(data)) <= 524288, "manifest too large")
    return checks


def differences(expected, actual, path="result"):
    """Yield only mismatching leaves instead of dumping an entire response."""
    if isinstance(expected,dict) and isinstance(actual,dict):
        for key in sorted(expected.keys() | actual.keys()):
            field = path+"."+key
            if key not in expected:
                yield field+" unexpected"
            elif key not in actual:
                yield field+" missing"
            else:
                yield from differences(expected[key],actual[key],field)
    elif isinstance(expected,list) and isinstance(actual,list):
        if len(expected)!=len(actual):
            yield f"{path}.length expected {len(expected)}, got {len(actual)}"
        for i,(x,y) in enumerate(zip(expected,actual)):
            yield from differences(x,y,f"{path}[{i}]")
    elif encode(actual)!=encode(expected):
        yield f"{path} expected {encode(expected)[:80]}, got {encode(actual)[:80]}"


def execute(root, item):
    p = safe(root,item["file"])
    need(p.is_file() and p.stat().st_size <= 1048576, "source missing or too large")
    before = hashlib.sha256(p.read_bytes()).hexdigest()
    lang = LANG[p.suffix]
    cmd = {"node":["node","-e"], "python":[sys.executable,"-I","-c"], "ruby":["ruby","-e"]}[lang]
    args = [x["args"] for x in item["rule"]["cases"]]
    payload = [{k:v for k,v in case.items() if k!="expect"} for case in item["rule"]["cases"]] if lang=="node" else args
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as output:
        env = dict(PATH=os.environ.get("PATH",os.defpath), HOME=tmp, LANG="en_US.UTF-8")
        proc = subprocess.run(cmd+[RUN[lang],str(p),item["symbol"]], input=encode(payload).encode(),
                              stdout=output, stderr=subprocess.STDOUT, cwd=tmp, env=env, timeout=10)
        output.seek(0)
        raw = output.read(1048577)
        need(proc.returncode == 0 and len(raw)<=1048576, "runtime failed: "+raw[:250].decode("utf8","replace"))
        values = json.loads(raw)
    need(isinstance(values,list) and len(values)==len(args), "unexpected result count")
    need(hashlib.sha256(p.read_bytes()).hexdigest()==before, "source changed during check")
    for i, (case,actual) in enumerate(zip(item["rule"]["cases"],values)):
        label = f"case {i+1}"
        if "random" in case:
            label += f" (random={case['random']})"
        if lang=="node":
            need(isinstance(actual,dict) and set(actual) in ({"value"},{"failure"}),"unexpected result envelope")
            if "failure" in actual:
                return "failing", f"{label}: expected {encode(case['expect'])[:80]}, got {actual['failure']} for {encode(case['args'])[:150]}"
            actual=actual["value"]
        if encode(actual)!=encode(case["expect"]):
            from itertools import islice
            details=", ".join(islice(differences(case["expect"],actual),3))
            return "failing", f"{label}: {details} for {encode(case['args'])[:140]}"
    return "tests_passed", f"{len(values)} cases passed with {lang}"


def run(root, data):
    rows = []
    for item in validate(data):
        try:
            state, note = execute(root, item)
        except (OSError, ValueError, subprocess.TimeoutExpired, RecursionError) as exc:
            state, note = "error", str(exc)
        rows.append(dict(path=item["file"],symbol=item["symbol"],rule=item["rule"]["id"],
                         state=state, note=note[:500]))
    return rows


def report(rows):
    for row in rows:
        print("AnyProof",row["state"],ascii(row["path"]),row["symbol"],row["rule"],ascii(row["note"]))
    return 3 if any(r["state"]=="failing" for r in rows) else 2 if any(r["state"]=="error" for r in rows) else 0


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("manifest",type=Path)
    parser.add_argument("root",type=Path)
    args=parser.parse_args()
    try:
        sys.exit(report(run(args.root.resolve(),read(args.manifest))))
    except (OSError,ValueError,TypeError,RecursionError) as exc:
        print("AnyProof could not verify rules",ascii(str(exc)))
        sys.exit(2)
