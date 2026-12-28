#!/bin/sh
# Walk through a proof contract without a model: draft, clauses, generated check, breaking edit.
set -eu
base=$(CDPATH='' cd "$(dirname "$0")" && pwd)
py="$base/.venv/bin/python"
[ -x "$py" ] || { echo "Run sh install.sh --crosshair first." >&2; exit 1; }
demo=$(mktemp -d "${TMPDIR:-/tmp}/anyproof-contract.XXXXXX")
cd "$demo"
export ANYPROOF_HOME="$demo/.cache"
cat > text.py <<'PY'
def dedupe(items: list[str]) -> list[str]:
    """Remove duplicate strings, keeping first occurrences in order."""
    seen = set()
    out = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out
PY
echo "1. Draft contract (what the hook writes after an edit)"
sh "$base/ap.sh" contract text.py --render || true
echo; echo "2. Clauses Claude would add with specify_contract, and a generated check"
"$py" -I - "$base" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
from ap import contract_harness, contracts
from ap.core import Project
db = Project(".", {})
contracts.specify(db, "text.py", "dedupe", ensures=[
    "len(set(result)) == len(result)",
    "set(result) == set(items)",
    "all(result.index(a) < result.index(b) for a in result for b in result if items.index(a) < items.index(b))",
], effects=["does not modify items"])
print(contract_harness.build(db, "text.py", "dedupe")["recipe"])
PY
sh "$base/ap.sh" auto text.py --tool recipe:contract_dedupe > run1.json || true
sh "$base/ap.sh" contract text.py --render | grep -v observed
echo; echo "3. A shorter rewrite that sorts its argument"
printf 'def dedupe(items: list[str]) -> list[str]:\n    items.sort()\n    return sorted(set(items))\n' > text.py
sh "$base/ap.sh" contract text.py --render | grep -v observed
sh "$base/ap.sh" auto text.py --tool recipe:contract_dedupe > run2.json || true
echo; echo "4. After rerunning the same check"
sh "$base/ap.sh" contract text.py | "$py" -c 'import json,sys
for c in json.load(sys.stdin)["units"]["dedupe"]["clauses"]: print(c["id"], c["evidence"], "|", c.get("note", ""))'
echo; echo "5. Using contracted code from another file, in another language"
printf 'package util\n\nfunc Clamp(v, lo, hi int) int {\n\tif v < lo {\n\t\treturn lo\n\t}\n\tif v > hi {\n\t\treturn hi\n\t}\n\treturn v\n}\n' > util.go
printf 'package util\n\nfunc Percent(v int) int { return Clamp(v, 0, 100) }\n' > main.go
"$py" -I - "$base" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from ap import contracts
from ap.core import Project
from ap.frontends import adapters
db = Project(Path(".").resolve(), adapters())
contracts.refresh(db, "util.go")
contracts.refresh(db, "main.go")
contracts.specify(db, "main.go", "Percent", ensures=["0 <= result <= 100"])
r = contracts.specify(db, "util.go", "Clamp", requires=["lo <= hi"], ensures=["lo <= result <= hi"])
print(*r["notes"], sep="\n")
PY
sh "$base/ap.sh" use Clamp | "$py" -c 'import json,sys
m = json.load(sys.stdin)["matches"][0]
print(m["interface"], "| caller must establish:", m["caller_must_establish"], "|", m["advice"])'
echo; echo "6. The published catalogue"
sed -n "/^## main.go/,\$p" .anyproof/CONTRACTS.md
echo; echo "Project left in $demo"
