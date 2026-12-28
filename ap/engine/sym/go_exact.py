"""Runs a built Go harness. The harness evaluates clauses in checked 64-bit arithmetic; an input on
which a clause leaves 64 bits is printed with its values and settled here with exact integers.

usage: go_exact.py ROOT BINARY SOURCE. Output and exit code are the harness's own unless every such
input could be settled."""
import ast
import json
import subprocess
import sys

LATE, META = "AP_LATE ", "//ap-clauses: "


def main(root, binary, source):
    sys.path.insert(0, root)
    r = subprocess.run([binary], capture_output=True, text=True, stdin=subprocess.DEVNULL)
    late = [x for x in r.stdout.split("\n") if x.startswith(LATE)]
    with open(source, encoding="utf-8") as fh:
        meta = [x for x in fh.read().split("\n") if x.startswith(META)]

    def as_it_was():
        sys.stdout.write("\n".join(x for x in r.stdout.split("\n") if not x.startswith(LATE)))
        sys.stderr.write(r.stderr)
        return r.returncode if 0 <= r.returncode < 256 else 1
    if r.returncode != 1 or not late or not meta:
        return as_it_was()
    from ap.engine import langtest                                  # noqa: F401  (first: the plug-ins import it)
    from ap.engine.langplugins.lua import NoValue, evaluate, truth
    meta, late = json.loads(meta[-1][len(META):]), json.loads(late[-1][len(LATE):])
    trees = [ast.parse(c, mode="eval").body for c in meta["clauses"]]
    for row in late["rows"]:
        env = {"old": dict(zip(meta["params"], row["before"])), "now": dict(zip(meta["params"], row["after"]))}
        if meta["result"]:
            env["result"] = row["result"]
        for j, tree in enumerate(trees):
            try:
                held = truth(evaluate(tree, env))
            except (NoValue, RecursionError):
                return as_it_was()
            if not held:
                shown = json.dumps(row["result"] if meta["result"] else row["after"])
                print(json.dumps({"ran": late["ran"], "failure": {"case": row["case"], "clause": j, "outcome": shown}}))
                return 0
    if not late["complete"]:
        return as_it_was()
    print(json.dumps({"ran": late["ran"] + len(late["rows"]), "failure": None}))
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
