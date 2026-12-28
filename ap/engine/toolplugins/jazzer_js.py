"""Jazzer.js: coverage-guided fuzzing (libFuzzer for node) of a JavaScript or TypeScript function against its written contract.

What an input, a clause, an exception and a refused file mean is taken from the language plug-in and from fast_check.py: the
clauses are the plug-in's, a TypeError, RangeError or ReferenceError of the function is a failure, anything else it throws is
its own decision, and a `number` is a 32-bit integer.

One node process. The user's file (types stripped by node itself) is instrumented by Jazzer.js's own instrumentor, so that new
branches and comparisons that come closer guide the fuzzer, and loaded as a module of its own; the clauses are evaluated in the
driver, outside that module, and are not instrumented. Jazzer.js's bug detectors are not loaded: they judge other things than
the contract. Before the file is loaded, the objects the clauses use (JSON, Math, Array, String, Number and what they hand
down) are frozen, so the file cannot change what a clause means; a file that tries, or that looks at stack traces or at the
fuzzer's own names to learn that it is being run by a test, is refused.

libFuzzer's bytes are decoded to small integers, 32-bit integers, literals of the file and the ends of the range. A function
with a loop, or one that calls itself, gets integers between -1000 and 1000 and the literals: a call cannot be interrupted.
A failure is repeated at once, made smaller by simple steps, each of which must fail again, and reported.
"""
import json
import os
import re
import secrets
import shutil
import subprocess
import tempfile
import types

from .. import backends, langtest, procs

NEEDS = ("fuzzer", "instrumentor", "hooking")
REFUSE = re.compile(
    r"\bap_\w+|\b(?:Fuzzer|HookManager|JazzerJS|__\w+)\b|\bprototype\b|\bdefinePropert(?:y|ies)\b|\bsetPrototypeOf\b|\bReflect\b|\bProxy\b|"
    r"\bSymbol\b|\btoJSON\b|\bvalueOf\b|(?<!\.)\btoString\b|\.stack\b|\bcaptureStackTrace\b|\bprepareStackTrace\b|\bconstructor\s*[.\[(]\s*(?!\w*\)?\s*\{)|"
    r"\bimport\s*[.(]|\bperformance\b|\bcrypto\b|\bnavigator\b|\bWebAssembly\b|\bnode:|\bglobal\b|\bconsole\b|\bqueueMicrotask\b|\bsetImmediate\b|"
    r"\b(?:JSON|Math|Array|Object|String|Number|structuredClone)\s*(?:\.\s*\w+\s*)?=(?![=>])|"
    r"\b(?:type|interface|class|enum|namespace)\s+(?:number|string|boolean|ReadonlyArray|Readonly)\b|"
    r"\b(?:function|class|const|let|var|enum|namespace)\s+(?:JSON|Math|Array|Object|String|Number|RangeError|TypeError|ReferenceError|structuredClone)\b")

DRIVER = r"""'use strict';
const ap_mods = @MODS@, ap_token = @TOKEN@;
const ap_fuzzer = require(ap_mods + "/fuzzer").fuzzer;
const { Instrumentor, MemorySyncIdStrategy } = require(ap_mods + "/instrumentor");
const { FuzzedDataProvider } = require(ap_mods + "/core/dist/FuzzedDataProvider.js");
const ap_fs = require("node:fs"), ap_now = Date.now.bind(Date);
globalThis.Fuzzer = ap_fuzzer;
@PRELUDE@
// takes the place of the plug-in's comparison of JSON texts, for which null, NaN and the infinities are one value and the
// length of a number equals the length of any other number: a comparison of nothing with nothing has no value
function ap_eq(a, b) {
    if (a === undefined && b === undefined || typeof a === "number" && typeof b === "number" && !Number.isFinite(a) && !Number.isFinite(b))
        throw new RangeError("a comparison without a value");
    if (!Array.isArray(a) || !Array.isArray(b)) return a === b;
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (!ap_eq(a[i], b[i])) return false;
    return true;
}
const ap_kinds = @KINDS@, ap_pool = @POOL@, ap_wide = @WIDE@;
const ap_end = ap_now() + @SECONDS@ * 1000;
const ap_seen = new Set(), ap_held = @ZEROS@;
let ap_target = null, ap_new = 0, ap_tried = 0, ap_unmet = 0, ap_declined = 0, ap_partial = 0;

function ap_finish(out) {
    ap_fs.writeSync(1, "\n" + ap_token + JSON.stringify(Object.assign({tried: ap_tried, unmet: ap_unmet, declined: ap_declined,
        partial: ap_partial, full: ap_seen.size, held: ap_held, late: ap_now() > ap_end}, out)) + "\n");
    process.reallyExit(0);
}

// one run of the real function: {skip}, {threw}, {fail: {clause, outcome}} or {seen: [...]}
function ap_run(ap_args) {
@TAKE@    try { if (!(@REQUIRES@)) return {skip: true}; } catch (e) { return {skip: true}; }
    let result;
    try { result = ap_target(@PARAMS@); } catch (e) {
        if (e instanceof TypeError || e instanceof RangeError || e instanceof ReferenceError) return {fail: {clause: -1, outcome: String(e)}};
        return {threw: true};
    }
    let ap_bad = null, ap_c = 0;
    const ap_was = @ZEROS@;
@CHECKS@    return ap_bad === null ? {seen: ap_was} : {fail: ap_bad};
}

function ap_int(p) {
    const how = p.consumeIntegralInRange(0, 7);
    if (how < 3) return p.consumeIntegralInRange(-20, 20);
    if (how < 5) return ap_pool[p.consumeIntegralInRange(0, ap_pool.length - 1)];
    return ap_wide && how > 5 ? p.consumeIntegralInRange(-2147483648, 2147483647) : p.consumeIntegralInRange(-1000, 1000);
}
function ap_make(p, kind) {
    if (kind === "int") return ap_int(p);
    if (kind === "bool") return p.consumeBoolean();
    if (kind === "str") {
        if (p.consumeBoolean()) return p.consumeString(12, "utf-8").toWellFormed();
        let s = "";
        for (let n = p.consumeIntegralInRange(0, 12); n > 0; n--) s += String.fromCharCode(p.consumeIntegralInRange(32, 126));
        return s;
    }
    const out = [];
    for (let n = p.consumeIntegralInRange(0, 14); n > 0; n--) out.push(ap_make(p, kind.slice(5)));
    return out;
}
// simpler values of the same type, simplest first
function ap_less(v) {
    if (v === true) return [false];
    if (typeof v === "number") return [0, Math.trunc(v / 2), v - Math.sign(v)].filter((x) => Math.abs(x) < Math.abs(v)).concat(v < 0 && -v <= 2147483647 ? [-v] : []).map((x) => x + 0);
    if (typeof v !== "string" && !Array.isArray(v)) return [];
    const half = v.length >> 1, out = v.length > 1 ? [v.slice(0, 0), v.slice(0, half), v.slice(half)] : [];
    for (let i = 0; i < v.length; i++) out.push(v.slice(0, i).concat(v.slice(i + 1)));
    if (Array.isArray(v)) for (let i = 0; i < v.length; i++) for (const x of ap_less(v[i])) out.push([...v.slice(0, i), x, ...v.slice(i + 1)]);
    return typeof v === "string" ? out.map((x) => x.toWellFormed()) : out;
}

function ap_one(data) {
    // the last: a small set of possible inputs (two booleans, integers kept small) is used up
    if (ap_seen.size >= @WANTED@ || ap_now() > ap_end || ap_tried - ap_new > 200000) ap_finish({});
    const p = new FuzzedDataProvider(data);
    let args = ap_kinds.map((k) => ap_make(p, k));
    ap_tried++;
    const r = ap_run(args);
    if (r.skip) { ap_unmet++; return; }
    if (r.threw) { ap_declined++; return; }
    if (r.seen) {
        r.seen.forEach((n, j) => { ap_held[j] += n; });
        if (!r.seen.every((n) => n === 1)) { ap_partial++; return; }
        const n = ap_seen.size;
        if (ap_seen.add(JSON.stringify(args)).size > n) ap_new = ap_tried;
        return;
    }
    let bad = ap_run(args).fail;
    if (!bad || bad.clause !== r.fail.clause) ap_finish({flaky: true});
    const stop = ap_now() + 3000;
    for (let moved = true; moved;) {
        moved = false;
        for (let i = 0; i < args.length && !moved; i++) for (const x of ap_less(args[i])) {
            if (ap_now() > stop) break;
            const next = args.map((a, j) => j === i ? x : a), f = ap_run(next).fail;
            if (f) { args = next; bad = f; moved = true; break; }
        }
    }
    ap_finish({failure: {inputs: args, clause: bad.clause, outcome: bad.outcome}});
}

(async () => {
    let code = ap_fs.readFileSync(@UNIT@, "utf8");
    if (@TYPED@) code = require("node:module").stripTypeScriptTypes(code);
    const tool = new Instrumentor(["unit"], ["node_modules"], [], false, false, new MemorySyncIdStrategy());
    // Babel would look for configuration files in every folder above, which the permission model does not allow
    tool.asInputSourceOption = () => ({configFile: false, babelrc: false, browserslistConfigFile: false});
    const made = tool.instrument(code, @UNIT@);
    if (!made || !made.code.includes("Fuzzer.")) throw new Error("the file could not be instrumented");
    for (const o of [JSON, Math, Object, Array, Array.prototype, String, String.prototype, Number, Number.prototype]) Object.freeze(o);
    Object.preventExtensions(Object.prototype);
    for (const name of ["JSON", "Math", "Object", "Array", "String", "Number", "RangeError", "TypeError", "ReferenceError", "structuredClone", "Fuzzer"])
        Object.defineProperty(globalThis, name, {value: globalThis[name], writable: false, configurable: false});
    ap_target = (await import("data:text/javascript," + encodeURIComponent(made.code.replace(/\n\/\/# sourceMappingURL=.*$/, "")))).ap_target;
    ap_fuzzer.startFuzzing(ap_one, ["-seed=@SEED@", "-runs=-1", "-max_len=512", "-len_control=0", "-verbosity=0", "-use_value_profile=1",
        "-timeout=@EACH@", "-rss_limit_mb=0"], () => {});
})().catch((e) => ap_finish({error: String(e).slice(0, 300)}));
"""


class JazzerJs(backends.Backend):
    name, langs, method, adapter = "jazzer-js", ("javascript", "typescript"), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: libFuzzer's bytes decoded to values of the declared parameter types (a `number` is given 32-bit "
             "integers), guided by the branches and comparisons the function executed, the requires clauses used as a filter, and the "
             "contract as printed in JavaScript by AnyProof; a passing run says nothing about other inputs")
    install = "npm install @jazzer.js/core, under ~/.anyproof/tools/jazzerjs (node 22.13 or later on the PATH)"
    SEED, WANTED, SECONDS, EACH = 20261228, 40000, 20, 10

    @staticmethod
    def packages():
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            mods = os.path.realpath(os.path.join(base, "jazzerjs", "node_modules"))
            if all(os.path.isfile(os.path.join(mods, "@jazzer.js", p, "package.json")) for p in NEEDS + ("core",)):
                return mods
        return None

    def detect(self):
        mods = self.packages()
        node = mods and shutil.which("node") and backends._version(["node", "--version"])
        if not node or tuple(int(x) for x in re.findall(r"\d+", node)[:2]) < (22, 13):
            return None
        with open(os.path.join(mods, "@jazzer.js", "core", "package.json"), encoding="utf-8") as fh:
            return "Jazzer.js %s (node %s)" % (json.load(fh).get("version", "?"), node)

    def program(self, text, lang, func, spec, work, token, wanted, seconds):
        """(the user's file with the function exported, the driver, {parameters, small}); Unreadable when the contract cannot be
        stated exactly."""
        L = langtest.LANGUAGES[lang]
        whole, text = text, L.alone(text, func)
        for pattern in L.refuse_part:
            if re.search(pattern, text, re.M):
                raise langtest.Unreadable("the file reaches outside the function")
        if REFUSE.search(text):
            raise langtest.Unreadable("the file could change what a clause means, or could tell that it is being tested")
        found = [f for f in L.functions(whole) if f["name"] == func]
        if len(found) != 1 or any(v for k, v in spec.items() if k not in ("requires", "ensures")):
            raise langtest.Unreadable("the function was not found once, or the contract has other clauses")
        fn = found[0]
        kinds, params = [L.kind(t) if t else None for _, t in fn["params"]], [p for p, _ in fn["params"]]
        if not kinds or any(k is None or "float" in k or "js:" in k for k in kinds):
            raise langtest.Unreadable("a parameter no values can be made for")
        if len(set(params)) != len(params) or any(p == "result" or p.startswith("old_") for p in params):
            raise langtest.Unreadable("a parameter name the harness uses")
        req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
        ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
        if not ens:
            raise langtest.Unreadable("no ensures clause to test")
        # the core's own test for a loop or a recursion, asked as if every parameter were a 64-bit integer
        as64 = types.SimpleNamespace(name="go", functions=L.functions, int_range=L.int_range)
        wide = langtest.at_the_limits(as64, text, dict(fn, params=[(p, "int") for p in params]), ["int"] * len(params), self.SEED, 1) is not None
        near = {int(x) + d for x in re.findall(r"(?<![\w.])\d{1,10}(?![\w.])", text.replace("_", "")) for d in (-1, 0, 1)}
        near |= {-v for v in near} | {0, 1, -1} | ({2 ** 31 - 1, 2 ** 31 - 2, -2 ** 31, -2 ** 31 + 1} if wide else set())
        pool = [v for v in sorted(near, key=lambda v: (abs(v), v)) if -2 ** 31 <= v < 2 ** 31]
        take = "".join("    const %s = structuredClone(ap_args[%d]); const %s = structuredClone(ap_args[%d]);\n"
                       % (p, i, L.old_name(p), i) for i, p in enumerate(params))
        checks = "".join(
            "    try { ap_c = (%s) ? 1 : 0; ap_was[%d] = 1; } catch (e) { ap_c = -1; }\n"
            "    if (ap_c === 0 && ap_bad === null) ap_bad = {clause: %d, outcome: JSON.stringify(result) ?? 'undefined'};\n"
            % (c, j, j) for j, c in enumerate(ens))
        table = {"MODS": json.dumps(os.path.join(self.packages(), "@jazzer.js")), "TOKEN": json.dumps(token), "PRELUDE": L.PRELUDE,
                 "KINDS": json.dumps(kinds), "POOL": json.dumps(pool), "WIDE": "true" if wide else "false", "SECONDS": str(seconds),
                 "ZEROS": json.dumps([0] * len(ens)), "TAKE": take, "REQUIRES": " && ".join(req) or "true", "PARAMS": ", ".join(params),
                 "CHECKS": checks, "WANTED": str(wanted), "TYPED": "true" if lang == "typescript" else "false", "SEED": str(self.SEED),
                 "EACH": str(self.EACH), "UNIT": json.dumps(os.path.join(work, "unit.mjs"))}
        return ("%s\nexport { %s as ap_target };\n" % (text, func), re.sub(r"@([A-Z]+)@", lambda m: table[m.group(1)], DRIVER),
                {"params": params, "small": not wide and any("int" in k for k in kinds)})

    def check(self, text, lang, func, spec, options):
        mods = self.packages()
        if lang not in self.langs or not mods or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        wanted, seconds, token = int(options.get("cases", self.WANTED)), int(options.get("seconds", self.SECONDS)), secrets.token_hex(12) + " "
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                unit, driver, made = self.program(text, lang, func, spec, work, token, wanted, seconds)
            except (langtest.Unreadable, KeyError, SyntaxError, ValueError, AttributeError):
                return None             # never check a different claim from the one written
            for name, body in (("unit.mjs", unit), ("driver.cjs", driver)):
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            # node's permission model: no writes, no child processes, no workers; the fuzzer itself is a native addon
            argv = ["node", "--permission", "--allow-addons", "--allow-fs-read=" + work, "--allow-fs-read=" + mods, "--no-warnings",
                    os.path.join(work, "driver.cjs")]
            env = {k: v for k, v in os.environ.items() if not k.startswith(("NODE_", "JAZZER", "BABEL"))}
            try:
                r = procs.run(argv, seconds + self.EACH + 30, work, env)
            except subprocess.TimeoutExpired as e:
                return self.open("the run did not finish in %d seconds" % e.timeout)
            except (OSError, UnicodeDecodeError) as e:
                return self.open("node could not run: %s" % str(e)[:140])
        rows = [x[len(token):] for x in r.stdout.split("\n") if x.startswith(token)]
        if not rows:
            said = [x.strip() for x in r.stderr.split("\n") if x.strip()]
            if any("timeout" in x or "ALARM" in x for x in said):
                return self.open("one call ran longer than %d seconds" % self.EACH)
            first = [x for x in said if "error" in x.lower()] or said[-1:]
            return self.open("the run ended without a result (exit status %s): %s" % (r.returncode, first[0][:200] if first else "no message"))
        return self.verdict(json.loads(rows[-1]), spec, made, wanted, seconds)

    @staticmethod
    def open(why):
        return {"status": "inconclusive", "reason": "Jazzer.js: %s" % why}

    def verdict(self, got, spec, made, wanted, seconds):
        ens, f = spec["ensures"], got.get("failure")
        if got.get("error"):
            return self.open("the test program could not run: %s" % got["error"])
        if got.get("flaky"):
            return self.open("a failure was seen that did not happen again on the same input")
        if f:
            j = f["clause"]
            what = "ensures clause violated: %s (returns %s)" % (ens[j], f["outcome"]) if j >= 0 else "the function failed: %s" % f["outcome"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what[:300], "line": None, "inputs": dict(zip(made["params"], f["inputs"])),
                "outcome": f["outcome"], "reason": "found by Jazzer.js after %d other inputs and made smaller by AnyProof's driver, each step "
                "failing again; not replayed by AnyProof" % (got["tried"] - 1)}]}
        never = [c for c, n in zip(ens, got["held"]) if not n]
        if got["full"] + got["partial"] == 0:
            return self.open("%d inputs were made and none was both accepted by the requires clauses and answered by the function (%d declined)"
                             % (got["tried"], got["declined"]))
        if never or not got["full"]:
            return self.open("a clause could not be evaluated on any input: %s" % "; ".join(never or ens))
        extra = "".join("; %d %s" % (n, w) for n, w in ((got["declined"], "more were declined by the function"), (
            got["partial"], "more were run on which some clause had no value")) if n)
        if made["small"]:
            extra += "; integers were literals of the file or between -1000 and 1000, because the function has a loop or calls itself"
        return {"status": "tested_no_violation", "examples": got["full"], "declined": got["declined"], "not_evaluated": got["partial"],
                "reason": "Jazzer.js ran the real function on %d distinct inputs that satisfy the requires clauses, of %d it made guided by coverage%s, and "
                          "every ensures clause held on each%s. Numbers are 32-bit integers. This is a test, not a proof" % (
                              got["full"], got["tried"], " (the time limit of %d seconds ended the run)" % seconds if got["late"] and got["full"] < wanted else "", extra)}


BACKEND = JazzerJs()
