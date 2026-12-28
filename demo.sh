#!/bin/sh
set -eu
pl=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
demo=$(mktemp -d "${TMPDIR:-/tmp}/anyproof-demo.XXXXXX")
cd "$demo"
cp "$ap/examples/maximum.c" "$ap/examples/maximum.py" .
for f in maximum.py maximum.c; do
    sh "$ap/ap.sh" pin "$f" --ensure maximum 'result >= arg0 and result >= arg1'
    sed 's/ > / < /g' "$ap/examples/$f" > "$f"
    code=0
    sh "$ap/ap.sh" audit || code=$?
    if [ "$code" -ne 3 ]; then echo 'Expected a regression' >&2; exit 1; fi
    sed 's/ > / >= /g' "$ap/examples/$f" > "$f"
    sh "$ap/ap.sh" audit
done
printf '\nDemo passed. To try Claude Code in this project run\ncd "%s"\nclaude --plugin-dir "%s"\n' "$(pwd -P)" "$pl"
