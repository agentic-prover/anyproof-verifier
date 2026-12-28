"""testing/quick, the property tester of Go's standard library. A test, never a proof.

The unit under test is the one of go_fuzz.py: the user's file as the Go language plug-in prepares it for its own tester,
with the plug-in's `ap_requires`, `ap_call` and `ap_ensures`. So a clause, a panic and an error result mean here what they
mean there. `quick.Check` runs the property; its arguments are `quick.Value`s (any value of the type) mixed with small
values, literals of the file and the ends of the type. quick does not shrink: the first failing input is reported.

A function with a loop, or one that calls itself, gets integers between -1000 and 1000 and the literals only: counting to
2^63 does not end. Floats are finite. The seed is fixed. gopter.py uses this module with another driver.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import backends, langtest, procs
from ..langplugins import go as plug
from . import go_fuzz

LINE = "ANYPROOF-GO-PROPERTY "

TEST_FILE = r"""package ap_unit

import (
	ap_gp_json "encoding/json"
	ap_gp_fmt "fmt"
	ap_gp_rand "math/rand"
	ap_gp_os "os"
	ap_gp_testing "testing"
%(imports)s)

type ap_gp_bad struct {
	Clause  int    `json:"clause"`
	Outcome string `json:"outcome"`
	Args    ap_row `json:"args"`
}

type ap_gp_end struct {
	Ran         int        `json:"ran"`
	Distinct    int        `json:"distinct"`
	Declined    int        `json:"declined"`
	Unevaluated int        `json:"unevaluated"`
	Trouble     string     `json:"trouble"`
	Failure     *ap_gp_bad `json:"failure"`
}

var ap_gp_out ap_gp_end
var ap_gp_seen = map[string]bool{}

func ap_fz_show(v any) string { return ap_show(v) }

func ap_gp_fail(clause int, outcome string, row ap_row) bool {
	ap_gp_out.Failure = &ap_gp_bad{clause, outcome, row}
	return false
}

// any: a value of the library's own generator; `wide` is false where a large integer may make a loop run for ever
func ap_gp_int(r *ap_gp_rand.Rand, lo, hi int64, wide bool, pool []int64, any func() int64) int64 {
	switch k := r.Intn(8); {
	case k < 3:
		return max(lo, min(hi, int64(r.Intn(41)-20)))
	case k < 5:
		return pool[r.Intn(len(pool))]
	case k < 6 || !wide:
		return max(lo, min(hi, int64(r.Intn(2001)-1000)))
	case k < 7:
		return []int64{lo, hi, lo + 1, hi - 1}[r.Intn(4)]
	}
	if v := any(); lo <= v && v <= hi {
		return v
	} else {
		return int64(int32(v))
	}
}

func ap_gp_text(r *ap_gp_rand.Rand, any func() string) string {
	if r.Intn(3) == 0 {
		return any()
	}
	b := make([]byte, r.Intn(9))
	for i := range b {
		b[i] = " abcxyzABZ019.,-_/"[r.Intn(18)]
	}
	return string(b)
}

var _ = ap_gp_int
var _ = ap_gp_text

// whether the contract held on one input, or said nothing about it
func ap_gp_one(%(formal)s) bool {
	if ap_gp_out.Failure == nil && len(ap_gp_seen) >= %(wanted)d {
		return true
	}
	ap_c := ap_row{%(row)s}
	if !ap_requires(ap_c) {
		return true
	}
%(make)s	ap_res, ap_state, ap_msg := ap_call(%(actual)s)
	if ap_state == 2 {
		return ap_gp_fail(-1, ap_msg, ap_c)
	}
	if ap_state == 1 {
		ap_gp_out.Declined++
		return true
	}
	ap_j, ap_out, ap_e := ap_ensures(ap_c%(passed)s, ap_res)
	if ap_e != "" {
		ap_gp_out.Unevaluated++
		return true
	}
	if ap_j >= 0 {
		return ap_gp_fail(ap_j, ap_out, ap_c)
	}
	if ap_gp_out.Failure == nil {
		ap_gp_out.Ran++
		if b, err := ap_gp_json.Marshal(ap_c); err == nil {
			ap_gp_seen[string(b)] = true
		}
		ap_gp_out.Distinct = len(ap_gp_seen)
	}
	return true
}

func TestMain(m *ap_gp_testing.M) {
	m.Run()
	b, err := ap_gp_json.Marshal(ap_gp_out)
	if err != nil {
		ap_gp_os.Exit(3)
	}
	ap_gp_fmt.Println("\n%(line)s" + string(b))
	ap_gp_os.Exit(0)
}

%(drive)s"""

QUICK = r"""func ap_gp_any[T any](r *ap_gp_rand.Rand) T {
	var z T
	v, ok := ap_quick.Value(ap_gp_reflect.TypeOf(z), r)
	if !ok {
		panic("testing/quick makes no value of this type")
	}
	return v.Interface().(T)
}

var _ = ap_gp_any[int64]

func TestContract(t *ap_gp_testing.T) {
	err := ap_quick.Check(ap_gp_one, &ap_quick.Config{MaxCount: %(tries)d, Rand: ap_gp_rand.New(ap_gp_rand.NewSource(%(seed)d)),
		Values: func(in []ap_gp_reflect.Value, r *ap_gp_rand.Rand) {
%(gens)s		}})
	if (err != nil) != (ap_gp_out.Failure != nil) {
		ap_gp_out.Trouble = ap_gp_fmt.Sprint("the library and the test program do not agree on whether a call failed: ", err)
	}
}
"""


class TestingQuick(backends.Backend):
    name, langs, method, adapter = "testing-quick", ("go",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: values of testing/quick for the parameter types mixed with small and extreme ones, the "
             "requires clauses used as a filter, and the contract as printed in Go by AnyProof, with integers in clauses as "
             "checked 64-bit values; a passing run says nothing about other inputs")
    install = "the Go toolchain from go.dev/dl (testing/quick is part of its standard library)"
    TOOL, SHRUNK = "testing/quick", ""
    SEED, WANTED, SECONDS = 20261228, 500, 40
    IMPORTS = '\tap_gp_reflect "reflect"\n\tap_quick "testing/quick"\n'
    DRIVE, GEN = QUICK, "\t\t\tin[%(i)d] = ap_gp_reflect.ValueOf(%(value)s)\n"
    # what makes one value of each kind; `r` is the random source
    ANY = {"int": "func() int64 { return ap_gp_any[int64](r) }", "str": "func() string { return ap_gp_any[string](r) }",
           "bool": "ap_gp_any[bool](r)", "float": "ap_gp_any[float64](r)"}

    def detect(self):
        return backends._version(["go", "version"]) if backends.find_tool("go") else None

    # --- the test program ----------------------------------------------------------------
    def value(self, t, k, wide, pool):
        """A Go expression for a new value of the parameter type t (integers as int64)."""
        if k == "int":
            lo, hi = go_fuzz.BOUNDS[t]
            return "ap_gp_int(r, %d, %d, %s, []int64{%s}, %s)" % (
                lo, hi, "true" if wide else "false", ", ".join(str(v) for v in pool if lo <= v <= hi), self.ANY["int"])
        if k == "str":
            return "ap_gp_text(r, %s)" % self.ANY["str"]
        if k == "float":
            return ("func() float64 { if r.Intn(2) == 0 { return float64(r.Intn(1601)-800) / 8 }; return %s }()" % self.ANY["float"])
        if k == "bool":
            return self.ANY["bool"]
        return ("func() []int64 { xs := make([]int64, r.Intn(15)); for i := range xs { xs[i] = %s }; return xs }()"
                % self.value(t[2:], "int", wide, pool))

    def generator(self, i, t, k, wide, pool):
        return self.GEN % {"i": i, "value": self.value(t, k, wide, pool)}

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
        pool = sorted({v + k for v in found for k in (-1, 0, 1)} | {0, 1, -1}, key=lambda v: (abs(v), v))[:60]
        go_type = {"int": "int64", "bool": "bool", "str": "string", "float": "float64", "list:int": "[]int64"}
        table = {"wanted": wanted, "seed": self.SEED, "tries": wanted * 6, "line": LINE, "imports": self.IMPORTS,
                 "formal": ", ".join("ap_d%d %s" % (i, go_type[k]) for i, k in enumerate(kinds)),
                 "row": ", ".join("P%d: ap_d%d" % (i, i) for i in range(len(kinds))),
                 "make": "".join("\tap_a%d := %s\n" % (i, L.from_canon("ap_c.P%d" % i, t, k)) for i, (t, k) in enumerate(zip(types, kinds))),
                 "actual": ", ".join("ap_a%d" % i for i in range(len(kinds))),
                 "passed": "".join(", ap_a%d" % i for i in range(len(kinds))),
                 "gens": "".join(self.generator(i, t, k, wide, pool) for i, (t, k) in enumerate(zip(types, kinds)))}
        table["drive"] = self.DRIVE % table
        made["small"] = not wide and any(k in ("int", "list:int") for k in kinds)
        return made, TEST_FILE % table

    def module(self, folder):
        """The go.mod of the test program; `folder` is where it is written."""
        return "module ap_unit\n\ngo 1.23\n"

    # --- running -------------------------------------------------------------------------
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
            for name, body in {"unit.go": made["unit"], "unit_test.go": test, "go.mod": self.module(d)}.items():
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            env, binary = plug.LANGUAGE.environment(d), os.path.join(d, "unit.test")
            try:
                r = procs.run(["go", "test", "-c", "-vet=off", "-o", binary, "."], 300, d, env)
                if r.returncode != 0 or not os.path.isfile(binary):
                    rows = [x.strip() for x in (r.stderr or r.stdout).split("\n") if x.strip() and not x.startswith("#")]
                    return self.open("the test program could not be built: %s" % (rows[0][:200] if rows else "no message"))
                r = procs.run([binary, "-test.run=^TestContract$"], self.SECONDS, d, env)
            except subprocess.TimeoutExpired as e:
                return self.open("%s did not finish in %d seconds" % (os.path.basename(str(e.cmd[0])), e.timeout))
            except (OSError, UnicodeDecodeError) as e:
                return self.open("the test program could not be run or read: %s" % str(e)[:140])
        return self.verdict(r, made, spec, wanted)

    def open(self, why):
        return {"status": "inconclusive", "reason": "%s: %s" % (self.TOOL, why)}

    def verdict(self, r, made, spec, wanted):
        rows = [x[len(LINE):] for x in r.stdout.split("\n") if x.startswith(LINE)]
        try:
            got = json.loads(rows[-1])
        except (IndexError, ValueError):
            tail = [x.strip() for x in (r.stderr + r.stdout).split("\n") if x.strip()]
            return self.open("the test program ended without a result: %s" % (tail[0][:200] if tail else ""))
        if got["trouble"]:
            return self.open(got["trouble"][:300])
        f, ens = got["failure"], spec.get("ensures", [])
        if f:
            j = f["clause"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": made["fn"]["line"],
                "inputs": {p: f["args"]["P%d" % i] if k != "float" else float(f["args"]["P%d" % i])
                           for i, (p, k) in enumerate(zip(made["params"], made["kinds"]))},
                "what": ("ensures clause violated: %s (returns %s)" % (ens[j], f["outcome"]) if j >= 0 else str(f["outcome"]))[:300],
                "reason": "found by %s after %d passing inputs%s; not replayed by AnyProof" % (self.TOOL, got["ran"], self.SHRUNK)}]}
        if not re.search(r"^PASS\s*$", r.stdout, re.M):
            tail = [x.strip() for x in r.stdout.split("\n") if x.strip()]
            return self.open("did not pass and named no failing input: %s" % (tail[0][:200] if tail else ""))
        extra = "".join("; %d %s" % (n, w) for n, w in (
            (got["declined"], "more were declined by the function"),
            (got["unevaluated"], "more were run but not judged, because an ensures clause could not be evaluated on them")) if n)
        if made["small"]:
            extra += "; integers were literals of the file or between -1000 and 1000, because the function has a loop or calls itself"
        if not got["distinct"]:
            return self.open("no generated input satisfied the requires clauses and was judged%s" % extra)
        return {"status": "tested_no_violation", "examples": got["distinct"], "declined": got["declined"],
                "not_evaluated": got["unevaluated"],
                "reason": "%s ran the real function on %d distinct generated inputs that satisfy the requires clauses%s and every "
                          "ensures clause held on each%s. This is a test, not a proof" % (
                              self.TOOL, got["distinct"], " (%d were asked for)" % wanted if got["distinct"] < wanted else "", extra)}


BACKEND = TestingQuick()
