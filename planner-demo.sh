#!/bin/sh
set -eu
ap=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
demo=$(mktemp -d "${TMPDIR:-/tmp}/anyproof-plan.XXXXXX")
cd "$demo"
cp "$ap/examples/maximum.py" "$ap/examples/branch.py" .
sed 's/a < b/a > b/' branch.py > repaired.py
echo "Saving full plans and evidence in $(pwd -P)"
for name in maximum branch repaired; do
    rc=0
    sh "$ap/ap.sh" auto "$name.py" > "$name.json" || rc=$?
    "$ap/.venv/bin/python" -I - "$name" "$rc" <<'PY'
import json,sys
name,code=sys.argv[1:]
with open(name+'.json') as f:
    report=json.load(f)
plan=report['plan']
if not plan['order']:
    sys.exit("CrossHair is required for this demo. Re-run sh install.sh --crosshair in the plugin folder.")
print(name+'.py',plan['order'][0],report['status'])
if name=='branch':
    print(plan['steps'][0]['harness'])
    print(report['attempts'][0]['stdout'])
expected={'maximum':('model_proved','4'),'branch':('finding','3'),'repaired':('no_counterexample_reported','4')}
if (report['status'],code)!=expected[name]:
    sys.exit('Unexpected outcome. Inspect '+name+'.json.')
PY
done
printf '\nPlanner demo passed. Launch Claude Code in this temporary project with\ncd "%s"\nclaude --plugin-dir "%s"\n' "$(pwd -P)" "$ap"
