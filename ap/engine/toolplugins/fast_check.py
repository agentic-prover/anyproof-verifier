"""fast-check: property-based testing for TypeScript and JavaScript, with shrinking.

The harness is the user's source as it is, then one property for the written contract: inputs come
from fast-check arbitraries made from the parameter types, `requires` is the precondition
(`fc.pre`), the real function is called, and every `ensures` clause is evaluated. The signature
reader, the type kinds, the printing of clauses as JavaScript and the refusal patterns are those of
ap.engine.langtest (classes TypeScript and JavaScript).

This is testing. A passing run is "tested_no_violation" with the number of inputs; a failing run is
a proposed input ("potential_counterexample"), shrunk by fast-check, which AnyProof runs on the real
function again before calling it a failure.
"""
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile

from .. import procs, backends, langtest


class FastCheck(backends.Backend):
    name, langs, method, adapter = "fast-check", ("typescript", "javascript"), backends.TESTING, True
    executes_code = True
    trust = ("fast-check's generators and node running the real function on generated inputs: a test of the "
             "inputs that were generated, never a proof; a `number` parameter is given 32-bit integers only; "
             "the contract as printed in JavaScript by AnyProof")
    install = "npm install fast-check, under ~/.anyproof/tools/node (node 22.12 or later on the PATH)"
    SEED, RUNS, SECONDS = 20261228, 2000, 60

    # --- finding the tool --------------------------------------------------------------
    @staticmethod
    def packages():
        """(fast-check's folder, the folders of the packages it imports), or None."""
        home = os.path.expanduser("~")
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(home, ".anyproof", "tools")]):
            mods = os.path.realpath(os.path.join(base, "node", "node_modules"))
            pkg = os.path.join(mods, "fast-check")
            if not os.path.isfile(os.path.join(pkg, "package.json")):
                continue
            try:
                with open(os.path.join(pkg, "package.json"), encoding="utf-8") as fh:
                    meta = json.load(fh)
            except (OSError, ValueError):
                continue
            entry = meta.get("exports", {}).get(".") if isinstance(meta.get("exports"), dict) else None
            entry = entry if isinstance(entry, str) else meta.get("module") or meta.get("main") or "lib/fast-check.js"
            entry = os.path.join(pkg, entry)
            needs = [os.path.join(mods, d) for d in sorted(meta.get("dependencies") or {})]
            if os.path.isfile(entry) and all(os.path.isdir(d) for d in needs):
                return {"folder": pkg, "entry": entry, "needs": needs, "version": str(meta.get("version", "?"))}
        return None

    def detect(self):
        found = self.packages()
        if not found or not shutil.which("node"):
            return None
        node = backends._version(["node", "--version"])
        return node and "fast-check %s (node %s)" % (found["version"], node)

    # --- the harness -------------------------------------------------------------------
    def arbitrary(self, kind):
        if kind == "int":
            return "ap_fc.integer({min: -2147483648, max: 2147483647})"
        if kind == "bool":
            return "ap_fc.boolean()"
        if kind == "str":
            return "ap_fc.string()"
        if kind == "float":
            return "ap_fc.double({noNaN: true})"
        if kind and kind.startswith("list:"):
            return "ap_fc.array(%s, { maxLength: 12, size: 'max' })" % self.arbitrary(kind[5:])
        raise langtest.Unreadable("no arbitrary for %s" % kind)

    def harness(self, text, lang, func, spec, entry):
        """(program text, parameter names, language plug-in); Unreadable when the written contract
        cannot be stated exactly."""
        L = langtest.LANGUAGES[lang]
        whole, text = text, L.alone(text, func)
        for pattern in L.refuse_part:
            m = re.search(pattern, text, re.M)
            if m:
                raise langtest.Unreadable("the file reaches outside the function: %s" % m.group(0).strip()[:40])
        if re.search(r"\bap_\w+", text):
            raise langtest.Unreadable("the file uses a name of the harness")
        fn = next((f for f in L.functions(whole) if f["name"] == func), None)
        if fn is None:
            raise langtest.Unreadable("the function was not found by the signature reader")
        if spec.get("raises"):
            raise langtest.Unreadable("a raises clause")
        kinds = [L.kind(t) if t else None for _, t in fn["params"]]
        if any(k is None for k in kinds):
            raise langtest.Unreadable("a parameter no values can be made for")
        params = [p for p, _ in fn["params"]]
        if len(set(params)) != len(params) or any(p == "result" or p.startswith("old_") for p in params):
            raise langtest.Unreadable("a parameter name the harness uses")
        req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", [])
               if not re.match(r"^\s*separate\(", c)]          # generated inputs are always separate objects
        ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
        if not ens:
            raise langtest.Unreadable("no ensures clause to test")
        take = "".join("    const %s = ap_clone(ap_args[%d]); const %s = ap_clone(ap_args[%d]);\n"
                       % (p, i, L.old_name(p), i) for i, p in enumerate(params))
        checks = "".join(
            "    try { ap_c = (%s) ? 1 : 0; } catch (e) { ap_c = -1; }\n"
            "    if (ap_c >= 0) { ap_seen[%d] = 1; if (ap_count) ap_evaluated[%d]++; }\n"
            "    if (ap_c === 0 && ap_bad === null) ap_bad = {clause: %d, outcome: ap_json(result) ?? 'undefined'};\n"
            % (L.typed(c, fn), j, j, j) for j, c in enumerate(ens))
        program = """%s
%s
import * as ap_fc from %s;
let ap_ran = 0;
let ap_count = true;
const ap_evaluated = [%s];
// One run of the real function on one input: {skip}, {fail: {clause, outcome}} or {seen: [...]}.
function ap_run(ap_args) {
%s    try { if (!(%s)) return {skip: true}; } catch (e) { return {skip: true}; }
    if (ap_count) ap_ran++;
    let result;
    try { result = %s(%s); } catch (e) {
        // an error the engine raises is a failure; one the function throws itself is its own decision
        return ap_wrong(e) ? {fail: {clause: -1, outcome: ap_text(e)}} : {threw: true};
    }
    try { result = ap_value(result); } catch (e) { return {threw: true}; }
    let ap_bad = null, ap_c = 0;
    const ap_seen = [%s];
%s    return ap_bad === null ? {seen: ap_seen} : {fail: ap_bad};
}
let ap_failed = false;
const ap_property = ap_fc.property(%s(...ap_given) => {
    // runs made while shrinking a failure are not counted as test runs
    if (ap_failed) ap_count = false;
    // fast-check 5 passes an execution context after the generated values
    const ap_r = ap_run(ap_given.slice(0, %d));
    ap_fc.pre(!ap_r.skip);
    if (ap_r.fail) { ap_failed = true; return false; }
    return true;
});
// fast-check 5 has no `check`: `assert` runs the property (and shrinks a failure, since endOnFailure
// is false) and hands the run details to a plug-in; what it throws on failure is not used
let ap_out = null;
try {
    await ap_fc.assert(ap_property, {seed: %d, numRuns: %d, endOnFailure: false,
                                     plugins: [() => ({onAllRunsComplete: (ap_d) => { ap_out = ap_d; }})]});
} catch (e) { if (ap_out === null) throw e; }
ap_count = false;
let ap_report = {ran: ap_ran, evaluated: ap_evaluated, failed: ap_out.failed, skips: ap_out.numSkips,
                 shrinks: ap_out.numShrinks, seed: ap_out.seed, failure: null, counterexample: null};
if (ap_out.failed && ap_out.counterexample) {
    // the shrunk input is run once more, so that what is reported is what this input does
    const ap_again = ap_run(ap_out.counterexample);
    if (ap_again.fail) {
        ap_report.failure = ap_again.fail;
        ap_report.counterexample = ap_out.counterexample;
    } else {
        ap_report.unstable = true;
    }
}
if (ap_changed()) { ap_err("error: the file changes the language's own objects"); ap_exit(3); }
ap_log(ap_json(ap_report));
""" % (L.PRELUDE, text, json.dumps(pathlib.Path(entry).as_uri()), ", ".join("0" for _ in ens), take,
       " && ".join(req) or "true", fn["name"], ", ".join(params), ", ".join("0" for _ in ens), checks,
       "".join(self.arbitrary(k) + ", " for k in kinds), len(kinds), self.SEED, self.RUNS)
        return program, params, L

    def command(self, path, work, found):
        # node's permission model: no writes, no child processes, no workers, no addons; reads only in
        # the work folder, fast-check's folder and the folders of the packages fast-check imports
        allow = [work, found["folder"]] + found["needs"]
        return ["node", "--permission"] + ["--allow-fs-read=" + os.path.realpath(d) for d in allow] + [
            "--no-warnings", path]

    def check(self, text, lang, func, spec, options):
        if lang not in self.langs or lang not in langtest.LANGUAGES:
            return None
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        found = self.packages()
        if not found:
            return None
        try:
            program, params, L = self.harness(text, lang, func, spec, found["entry"])
        except (langtest.Unreadable, KeyError, SyntaxError, ValueError, AttributeError):
            return None          # never check a different claim from the one written
        limit = options.get("timeout", self.SECONDS)
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            path = os.path.join(work, L.file)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(program)
            try:
                r = procs.call(self.command(path, work, found), capture_output=True, text=True, timeout=limit,
                                   cwd=work, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "fast-check did not finish in %d seconds" % limit}
            except OSError as e:
                return {"status": "inconclusive", "reason": "node could not run: %s" % e}
        rows = [x for x in (r.stdout or "").strip().split("\n") if x.startswith('{"ran":')]
        if r.returncode != 0 or not rows:
            tail = [x for x in (r.stderr or r.stdout).strip().split("\n") if x.strip()]
            first = [x for x in tail if "error" in x.lower()] or tail[-1:]
            return {"status": "inconclusive", "reason": "the fast-check program could not be run: %s" % (
                first[0].strip()[:200] if first else "no output")}
        try:
            got = json.loads(rows[-1])
            ran, evaluated = int(got["ran"]), list(got["evaluated"])
        except (ValueError, KeyError, TypeError):
            return {"status": "inconclusive", "reason": "the fast-check program printed no readable result"}
        how = "fast-check %s, seed %d" % (found["version"], self.SEED)
        if got.get("failed"):
            f, case = got.get("failure"), got.get("counterexample")
            if not f or not isinstance(case, list) or len(case) != len(params):
                if got.get("unstable"):
                    return {"status": "inconclusive", "reason": "fast-check reported a failing input that did not "
                            "fail when run again (%s)" % how}
                return {"status": "inconclusive", "reason": "fast-check gave up: only %d of its generated inputs "
                        "satisfied the requires clauses (%s)" % (ran, how)}
            j = f.get("clause", -1)
            what = ("ensures clause violated: %s" % spec["ensures"][j]) if j >= 0 else "the function failed: %s" % f.get("outcome")
            outcome = ("returns %s" % f.get("outcome")) if j >= 0 else str(f.get("outcome"))
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what, "line": None, "inputs": dict(zip(params, case)),
                "outcome": outcome, "shrinks": got.get("shrinks"),
                "reason": "found and shrunk (%s steps) by %s; not replayed by AnyProof" % (got.get("shrinks"), how)}],
                "reason": "%s on an input found by %s" % (what, how)}
        if ran <= 0:
            return {"status": "inconclusive", "reason": "no input generated by fast-check satisfied the requires clauses"}
        never = [spec["ensures"][j] for j, n in enumerate(evaluated) if not n]
        if never or len(evaluated) != len(spec.get("ensures", [])):
            return {"status": "inconclusive", "reason": "%d inputs were run by fast-check and none failed, but a clause "
                    "could not be evaluated on any of them (%s), so the contract was not tested" % (ran, "; ".join(never))}
        return {"status": "tested_no_violation", "runs": ran, "evaluated": evaluated, "seed": self.SEED, "reason": (
            "%d inputs generated by fast-check that satisfy the requires clauses were run on the real function; "
            "none failed and every ensures clause held wherever it could be evaluated (each on at least %d inputs; "
            "%s; numbers are 32-bit integers). This is a test, not a proof" % (ran, min(evaluated), how))}


BACKEND = FastCheck()
