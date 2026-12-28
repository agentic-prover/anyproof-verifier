"""Command line: python -m ap.engine FILE [--spec SPEC.json] [--function NAME]..."""
import argparse
import json
import sys

from .api import verify_file


def main(argv=None):
    ap = argparse.ArgumentParser(prog="anyproof general", description=__doc__)
    ap.add_argument("file")
    ap.add_argument("--spec", help="JSON file mapping function names to requires/ensures/raises clauses")
    ap.add_argument("--function", action="append")
    ap.add_argument("--timeout-ms", type=int, default=4000)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    specs = json.load(open(a.spec, encoding="utf-8")) if a.spec else {}
    report = verify_file(a.file, specs, a.function, a.timeout_ms)
    if a.json:
        print(json.dumps(report, indent=2))
    else:
        if "error" in report:
            print("error:", report["error"])
        for f in report["functions"]:
            print("%s: %s%s" % (f["name"], f["status"], "  (" + f["reason"] + ")" if f.get("reason") else ""))
            for p in f.get("properties", []):
                print("  %-14s %-26s %s" % (p["id"], p["status"], p["claim"]))
                for item in ([p] if p.get("inputs") else []) + p.get("failures", []):
                    if item.get("inputs") is not None:
                        print("      inputs %s -> %s%s  [%s]" % (json.dumps(item["inputs"]), item.get("outcome") or item.get("what"),
                              " at line %s" % item["line"] if item.get("line") else "", item.get("evidence") or item.get("reason", "")))
                    elif item.get("reason"):
                        print("      %s: %s" % (item.get("what", ""), item["reason"]))
        print("\nmodel_proved is a solver result over AnyProof's model of the source, not a kernel-checked proof.")
    bad = {"counterexample_confirmed": 3}
    codes = [bad.get(f["status"], 0 if f["status"] == "model_proved" else 2) for f in report["functions"]]
    return max(codes) if codes else 2


if __name__ == "__main__":
    sys.exit(main())
