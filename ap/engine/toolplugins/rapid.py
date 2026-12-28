"""rapid (pgregory.net/rapid): property-based testing with shrinking, for Go. A test, never a proof.

The unit under test is the one of go_fuzz.py: the user's file as the Go language plug-in prepares it for its own tester,
with the plug-in's `ap_requires`, `ap_call` and `ap_ensures`. So a clause, a panic and an error result mean here what they
mean there. rapid makes the arguments and shrinks a failing input; the last failing input it runs is the smallest one.

Integers are rapid's own over the whole type, small ones, literals of the file, and the ends of the type. A function with
a loop, or one that calls itself, gets integers up to 1000 and the literals only: counting to 2^63 does not end. Strings are
rapid's own (valid UTF-8) or short ASCII ones; floats are finite.

The module is taken from the folder it was installed in; nothing is fetched. The seed is fixed.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import go as plug
from . import go_fuzz

LINE = "ANYPROOF-RAPID "

TEST_FILE = r"""package ap_unit

import (
	ap_rp_json "encoding/json"
	ap_rp_fmt "fmt"
	ap_rp_os "os"
	ap_rp_testing "testing"

	ap_rapid "pgregory.net/rapid"
)

type ap_rp_bad struct {
	Clause  int    `json:"clause"`
	Outcome string `json:"outcome"`
	Args    ap_row `json:"args"`
}

type ap_rp_end struct {
	Ran         int        `json:"ran"`
	Distinct    int        `json:"distinct"`
	Declined    int        `json:"declined"`
	Unevaluated int        `json:"unevaluated"`
	Failure     *ap_rp_bad `json:"failure"`
}

var ap_rp_out ap_rp_end
var ap_rp_seen = map[string]bool{}

func ap_fz_show(v any) string { return ap_show(v) }

func ap_rp_int(lo, hi int64, wide bool, pool []int64) *ap_rapid.Generator[int64] {
	low, high := max(lo, -1000), min(hi, 1000)
	small := ap_rapid.Int64Range(max(lo, -20), min(hi, 20))
	if !wide {
		return ap_rapid.OneOf(small, small, ap_rapid.Int64Range(low, high), ap_rapid.SampledFrom(pool))
	}
	return ap_rapid.OneOf(small, small, ap_rapid.Int64Range(lo, hi), ap_rapid.SampledFrom(append([]int64{lo, hi}, pool...)))
}

func ap_rp_text() *ap_rapid.Generator[string] {
	return ap_rapid.OneOf(ap_rapid.StringOfN(ap_rapid.RuneFrom([]rune(" abcxyzABZ019.,-_/")), 0, 12, -1), ap_rapid.String())
}

var _ = ap_rp_int
var _ = ap_rp_text

func ap_rp_fail(t *ap_rapid.T, clause int, outcome string, row ap_row) {
	ap_rp_out.Failure = &ap_rp_bad{clause, outcome, row}
	t.Fatalf("contract")
}

func TestMain(m *ap_rp_testing.M) {
	m.Run()
	b, err := ap_rp_json.Marshal(ap_rp_out)
	if err != nil {
		ap_rp_os.Exit(3)
	}
	ap_rp_fmt.Println("\n%(line)s" + string(b))
	ap_rp_os.Exit(0)
}

func TestContract(ap_tt *ap_rp_testing.T) {
	ap_rapid.Check(ap_tt, func(t *ap_rapid.T) {
		if ap_rp_out.Failure == nil && len(ap_rp_seen) >= %(wanted)d {
			return
		}
%(draw)s		ap_c := ap_row{%(row)s}
		if !ap_requires(ap_c) {
			return
		}
%(make)s		ap_res, ap_state, ap_msg := ap_call(%(actual)s)
		if ap_state == 2 {
			ap_rp_fail(t, -1, ap_msg, ap_c)
		}
		if ap_state == 1 {
			ap_rp_out.Declined++
			return
		}
		ap_j, ap_out, ap_e := ap_ensures(ap_c%(passed)s, ap_res)
		if ap_e != "" {
			ap_rp_out.Unevaluated++
			return
		}
		if ap_j >= 0 {
			ap_rp_fail(t, ap_j, ap_out, ap_c)
		}
		if ap_rp_out.Failure == nil {
			ap_rp_out.Ran++
			if b, err := ap_rp_json.Marshal(ap_c); err == nil {
				ap_rp_seen[string(b)] = true
			}
			ap_rp_out.Distinct = len(ap_rp_seen)
		}
	})
}
"""


class Rapid(backends.Backend):
    name, langs, method, adapter = "rapid", ("go",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: rapid's generators for the parameter types, the requires clauses used as a filter, and "
             "the contract as printed in Go by AnyProof, with integers in clauses as checked 64-bit values; a passing run "
             "says nothing about other inputs")
    install = ("the Go toolchain, and the module pgregory.net/rapid (go mod download) copied to ~/.anyproof/tools/rapid/src")
    SEED, WANTED, SECONDS = 20261228, 500, 40

    def source(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            d = os.path.join(base, "rapid", "src")
            if os.path.exists(os.path.join(d, "engine.go")) and os.path.exists(os.path.join(d, "go.mod")):
                return d
        return None

    def detect(self):
        d, go = self.source(), backends._version(["go", "version"]) if backends.find_tool("go") else None
        if not d or not go:
            return None
        try:
            with open(os.path.join(os.path.dirname(d), "VERSION"), encoding="utf-8") as fh:
                return "rapid %s with %s" % (fh.read().strip()[:20], go)
        except OSError:
            return "rapid (version not recorded) with %s" % go

    def program(self, text, func, spec, wanted):
        """(the plan of go_fuzz.py, the test file), or None when the contract cannot be stated exactly."""
        if re.search(r"^[ \t]*func\s+(?:TestMain|TestContract)\s*\(", plug.blank(text), re.M):
            return None
        made = go_fuzz.BACKEND.plan(text, func, spec)
        if made is None:
            return None
        L, types, kinds = plug.LANGUAGE, made["types"], made["kinds"]
        # the core's own test for a loop or a recursion, asked as if every parameter were a 64-bit integer
        fn = dict(made["fn"], params=[(p, "int") for p in made["params"]])
        wide = langtest.at_the_limits(L, text, fn, ["int"] * len(types), self.SEED, 1) is not None
        found = {int(x) for x in re.findall(r"(?<![\w.])\d{1,18}(?![\w.])", plug.blank(text))}
        literals = {v + k for v in found for k in (-1, 0, 1)} | {0, 1, -1}

        def ints(t):
            lo, hi = go_fuzz.BOUNDS[t]
            return "ap_rp_int(%s, %d, %s, []int64{%s})" % (
                "-9223372036854775808" if lo == -(2 ** 63) else lo, hi, "true" if wide else "false",
                ", ".join(str(v) for v in sorted(literals, key=abs)[:60] if lo <= v <= hi))
        draw, row, make = [], [], []
        for i, (t, k) in enumerate(zip(types, kinds)):
            gen = {"int": lambda: ints(t), "bool": lambda: "ap_rapid.Bool()", "str": lambda: "ap_rp_text()",
                   "float": lambda: "ap_rapid.OneOf(ap_rapid.Float64Range(-100, 100), ap_rapid.Float64())",
                   "list:int": lambda: "ap_rapid.SliceOfN(%s, 0, 12)" % ints(t[2:])}[k]()
            draw.append('\t\tap_d%d := %s.Draw(t, "a%d")\n' % (i, gen, i))
            row.append("P%d: ap_d%d" % (i, i))
            make.append("\t\tap_a%d := %s\n" % (i, L.from_canon("ap_c.P%d" % i, t, k)))
        count = range(len(types))
        return made, TEST_FILE % {
            "line": LINE, "wanted": wanted, "draw": "".join(draw), "row": ", ".join(row), "make": "".join(make),
            "actual": ", ".join("ap_a%d" % i for i in count), "passed": "".join(", ap_a%d" % i for i in count)}

    def check(self, text, lang, func, spec, options):
        if lang != "go" or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        wanted = int(options.get("cases") or self.WANTED)
        ready = self.program(text, func, spec, wanted)
        if ready is None:
            return None                 # never check a different claim from the one written
        made, test = ready
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            files = {"unit.go": made["unit"], "unit_test.go": test,
                     "go.mod": "module ap_unit\n\ngo 1.23\n\nrequire pgregory.net/rapid v0.0.0\n\nreplace pgregory.net/rapid => %s\n"
                               % json.dumps(self.source())}
            for name, body in files.items():
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            env, binary = plug.LANGUAGE.environment(d), os.path.join(d, "unit.test")
            run = lambda argv, limit: procs.call(argv, capture_output=True, text=True, errors="replace", timeout=limit,
                                                     cwd=d, stdin=subprocess.DEVNULL, env=env)
            try:
                r = run(["go", "test", "-c", "-vet=off", "-o", binary, "."], 300)
                if r.returncode != 0 or not os.path.isfile(binary):
                    rows = [x.strip() for x in (r.stderr or r.stdout).split("\n") if x.strip() and not x.startswith("#")]
                    return {"status": "inconclusive", "reason": "rapid: the test program could not be built: %s" % (
                        rows[0][:200] if rows else "no message")}
                r = run([binary, "-test.run=^TestContract$", "-rapid.checks=%d" % (wanted * 4), "-rapid.seed=%d" % self.SEED,
                         "-rapid.nofailfile", "-rapid.shrinktime=5s"], self.SECONDS)
            except subprocess.TimeoutExpired as e:
                return {"status": "inconclusive", "reason": "rapid: %s did not finish in %d seconds" % (
                    os.path.basename(str(e.cmd[0])), e.timeout)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "rapid could not run: %s" % str(e)[:140]}
        return self.verdict(r, made, spec, wanted)

    def verdict(self, r, made, spec, wanted):
        rows = [x[len(LINE):] for x in r.stdout.split("\n") if x.startswith(LINE)]
        try:
            got = json.loads(rows[-1])
        except (IndexError, ValueError):
            tail = [x.strip() for x in (r.stderr + r.stdout).split("\n") if x.strip()]
            return {"status": "inconclusive", "reason": "rapid: the test program ended without a result: %s" % (tail[0][:200] if tail else "")}
        f, ens = got["failure"], spec.get("ensures", [])
        if f:
            j = f["clause"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": made["fn"]["line"],
                "inputs": {p: f["args"]["P%d" % i] if k != "float" else float(f["args"]["P%d" % i])
                           for i, (p, k) in enumerate(zip(made["params"], made["kinds"]))},
                "what": ("ensures clause violated: %s (returns %s)" % (ens[j], f["outcome"]) if j >= 0 else str(f["outcome"]))[:300],
                "reason": "found by rapid after %d passing inputs and shrunk by it; not replayed by AnyProof" % got["ran"]}]}
        if not re.search(r"^PASS\s*$", r.stdout, re.M):
            tail = [x.strip() for x in r.stdout.split("\n") if x.strip()]
            return {"status": "inconclusive", "reason": "rapid did not pass and named no failing input: %s" % (tail[0][:200] if tail else "")}
        extra = "".join("; %d %s" % (n, w) for n, w in (
            (got["declined"], "more were declined by the function"),
            (got["unevaluated"], "more were run but not judged, because an ensures clause could not be evaluated on them")) if n)
        if not got["distinct"]:
            return {"status": "inconclusive", "reason": "rapid: no generated input satisfied the requires clauses and was judged%s" % extra}
        return {"status": "tested_no_violation", "examples": got["distinct"], "declined": got["declined"],
                "not_evaluated": got["unevaluated"],
                "reason": "rapid ran the real function on %d distinct generated inputs that satisfy the requires clauses%s and every "
                          "ensures clause held on each%s. This is a test, not a proof" % (
                              got["distinct"], " (%d were asked for)" % wanted if got["distinct"] < wanted else "", extra)}


BACKEND = Rapid()
