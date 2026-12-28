#!/bin/sh
set -eu
pl=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
demo=$(mktemp -d "${TMPDIR:-/tmp}/anyproof-languages.XXXXXX")
cp -R "$ap/examples/polyglot/." "$demo/"
cd "$demo"
review() {
    rc=0
    sh "$ap/ap.sh" "$@" > result.json || rc=$?
    if [ "$rc" -ne 4 ]; then cat result.json; return 1; fi
    "$ap/.venv/bin/python" -I - <<'PY'
import json
with open('result.json') as f:
    r=json.load(f)
if isinstance(r,list):
    for e in r: print(e["tool"],e["status"])
else:
    for a in r['attempts']: print(a['tool'],a['status'],a['stdout'].strip())
PY
}
review auto order.smt2
if command -v node >/dev/null; then
    review pin unique.cjs --tool recipe:unique
    printf 'module.exports = values => values;\n' > unique.cjs
    rc=0
    sh "$ap/ap.sh" audit --run-recipes --json > failed-check.json || rc=$?
    [ "$rc" -eq 2 ] && grep -q command_failed failed-check.json || exit 1
    echo 'The unchanged harness rejected the deliberately broken implementation.'
    cp "$ap/examples/polyglot/unique.cjs" .
    review audit --run-recipes --json
else
    echo 'Node is unavailable. Skipping the JavaScript example.'
fi
printf 'Demo complete. Try a new project-local check in Claude Code with\ncd "%s"\nclaude --plugin-dir "%s"\n' "$(pwd -P)" "$pl"
