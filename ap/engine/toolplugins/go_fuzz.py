"""Go's built-in fuzzer (`go test -fuzz`): coverage-guided testing of a Go function against its contract.

The harness is a temporary module with two files and no dependency:

  unit.go        the user's file as the Go language plug-in prepares it for its own tester (the same
                 `ap_requires`, `ap_call` and `ap_ensures`, so a clause means here exactly what it means
                 there: integers as int64 with arithmetic that stops when 64 bits would wrap), with the
                 plug-in's `main` cut off and the package renamed;
  unit_test.go   `func FuzzContract(f *testing.F)` and a `TestMain` that writes the counters.

Fuzz arguments. Go allows only basic types. A parameter of type int, int32, int64, bool, string or
float64 is a fuzz argument of that type. A parameter of type []int, []int32 or []int64 is decoded from
a `[]byte` argument: the bytes are read as consecutive signed varints (`encoding/binary.Varint`, the
zigzag base-128 form) until the bytes end or an encoding is incomplete or longer than 64 bits; each
value is converted to the element type (an int32 element keeps the low 32 bits). Every list of the
element type is the decoding of some byte string.

Inputs that are skipped (`t.Skip()`), never counted as passing: a float that is not finite (it cannot
be handed back to AnyProof to run again), an input on which `requires` is false or cannot be evaluated,
an input the function declines (a panic with a value of its own, a non-nil error), and an input that
was run but on which an `ensures` clause cannot be evaluated (an index outside a list, a number that
leaves 64 bits). The last two kinds are counted separately and reported.

Strings. A Go string holds any bytes and the fuzzer produces them, so the function is run on strings
that are not valid UTF-8 too and these executions count. (Filtering them before the call was tried: the
check itself, being instrumented, gave the fuzzer so many "new coverage" inputs that it no longer found
a 4-byte constant compared byte by byte.) A failure on such a string cannot be handed back to AnyProof,
whose inputs are text: it is not `t.Fatalf` but is counted, its first occurrence is written down, and
fuzzing goes on in search of a failure that can be handed back. If none is found the result is
`potential_counterexample` without inputs: a failure seen by this harness, not reproduced by AnyProof.

A failure is `t.Fatalf` with one line `ANYPROOF-FUZZ {"clause": j, "outcome": ..., "args": {...}}`;
clause -1 is a panic of the Go runtime in the function. The inputs returned are read from the file Go
writes under testdata/fuzz/FuzzContract/, the test binary is run once more on that file alone, and the
arguments it prints must equal the ones decoded here. AnyProof then runs the real function itself.

The test binary is built with `go test -c -fuzz=FuzzContract` (coverage instrumentation on) and run
directly, so that the fuzzer's corpus cache is a folder of this run and not one kept between runs.
"""
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import go as plug

LINE = "ANYPROOF-FUZZ "
BOUNDS = {"int": (-(2 ** 63), 2 ** 63 - 1), "int64": (-(2 ** 63), 2 ** 63 - 1), "int32": (-(2 ** 31), 2 ** 31 - 1)}
TIME = re.compile(r"^[1-9]\d{0,8}(?:x|ms|s|m)$")
ESCAPES = {"a": 7, "b": 8, "f": 12, "n": 10, "r": 13, "t": 9, "v": 11, "\\": 92, "'": 39, '"': 34}

TEST_FILE = r"""package ap_unit

import (
	ap_fz_binary "encoding/binary"
	ap_fz_fmt "fmt"
	ap_fz_json "encoding/json"
	ap_fz_math "math"
	ap_fz_os "os"
	ap_fz_strconv "strconv"
	ap_fz_atomic "sync/atomic"
	ap_fz_testing "testing"
	ap_fz_utf8 "unicode/utf8"
)

var ap_fz_held, ap_fz_declined, ap_fz_unevaluated, ap_fz_unreportable int64
var ap_fz_verbose = ap_fz_os.Getenv("ANYPROOF_FUZZ_SHOW") != ""
var ap_fz_dir = ap_fz_os.Getenv("ANYPROOF_FUZZ_COUNTS")

var _ = ap_fz_math.IsNaN
var _ = ap_fz_utf8.ValidString
var _ = ap_fz_ints

// consecutive signed varints; the rest after an incomplete or too long encoding is ignored
func ap_fz_ints(b []byte) []int64 {
	out := []int64{}
	for len(b) > 0 {
		v, n := ap_fz_binary.Varint(b)
		if n <= 0 {
			break
		}
		out = append(out, v)
		b = b[n:]
	}
	return out
}

func ap_fz_show(v any) string {
	if !ap_fz_verbose {
		return ""
	}
	return ap_show(v)
}

// a failure on an input AnyProof cannot be given: counted, and the first one of this process written down
func ap_fz_keep(clause int, outcome string, row ap_row) {
	if ap_fz_atomic.AddInt64(&ap_fz_unreportable, 1) == 1 && ap_fz_dir != "" {
		b, _ := ap_fz_json.Marshal(struct {
			Clause  int    `json:"clause"`
			Outcome string `json:"outcome"`
			Row     string `json:"row"`
		}{clause, outcome, ap_fz_fmt.Sprintf("%%#v", row)})
		ap_fz_os.WriteFile(ap_fz_dir+"/"+ap_fz_strconv.Itoa(ap_fz_os.Getpid())+".seen", b, 0o644)
	}
}

var _ = ap_fz_keep

var _ = ap_fz_show

func ap_fz_line(clause int, outcome string, row ap_row) string {
	b, err := ap_fz_json.Marshal(struct {
		Clause  int    `json:"clause"`
		Outcome string `json:"outcome"`
		Args    ap_row `json:"args"`
	}{clause, outcome, row})
	if err != nil {
		return "%(line)s{}"
	}
	return "%(line)s" + string(b)
}

func TestMain(m *ap_fz_testing.M) {
	code := m.Run()
	// the fuzzer runs the target in worker processes: each process leaves its own counters
	if d := ap_fz_dir; d != "" {
		b, _ := ap_fz_json.Marshal([]int64{ap_fz_atomic.LoadInt64(&ap_fz_held), ap_fz_atomic.LoadInt64(&ap_fz_declined),
			ap_fz_atomic.LoadInt64(&ap_fz_unevaluated), ap_fz_atomic.LoadInt64(&ap_fz_unreportable)})
		ap_fz_os.WriteFile(d+"/"+ap_fz_strconv.Itoa(ap_fz_os.Getpid())+".json", b, 0o644)
	}
	ap_fz_os.Exit(code)
}

func FuzzContract(f *ap_fz_testing.F) {
%(seeds)s	f.Fuzz(func(t *ap_fz_testing.T%(formal)s) {
%(guards)s		ap_c := ap_row{%(row)s}
		if !ap_requires(ap_c) {
			t.Skip()
		}
%(make)s		ap_res, ap_state, ap_msg := ap_call(%(actual)s)
		if ap_state == 2 {
%(unfit_panic)s			t.Fatalf("%%s", ap_fz_line(-1, ap_msg, ap_c))
		}
		if ap_state == 1 {
			ap_fz_atomic.AddInt64(&ap_fz_declined, 1)
			t.Skip()
		}
		ap_j, ap_out, ap_e := ap_ensures(ap_c%(passed)s, ap_res)
		if ap_e != "" {
			ap_fz_atomic.AddInt64(&ap_fz_unevaluated, 1)
			t.Skip()
		}
		if ap_j >= 0 {
%(unfit_clause)s			t.Fatalf("%%s", ap_fz_line(ap_j, ap_out, ap_c))
		}
		ap_fz_atomic.AddInt64(&ap_fz_held, 1)
	})
}
"""


class Unparsed(Exception):
    pass


def varints(data):
    """The decoding of a []byte argument, as `ap_fz_ints` in the harness does it."""
    out, i = [], 0
    while i < len(data):
        x, shift, n = 0, 0, 0
        for k, b in enumerate(data[i:]):
            if k == 10:
                n = -1
                break
            if b < 0x80:
                if k == 9 and b > 1:
                    n = -1
                    break
                x |= b << shift
                n = k + 1
                break
            x |= (b & 0x7F) << shift
            shift += 7
        if n <= 0:
            break
        out.append(~(x >> 1) if x & 1 else x >> 1)
        i += n
    return out


def encode(values):
    """The bytes that decode to a list of 64-bit integers."""
    out = bytearray()
    for v in values:
        u = ((v << 1) ^ (v >> 63)) & (2 ** 64 - 1)
        while u >= 0x80:
            out.append((u & 0x7F) | 0x80)
            u >>= 7
        out.append(u)
    return bytes(out)


def wrap(v, t):
    """The value of Go's conversion of an int64 to the integer type t."""
    if t == "int32":
        v &= 2 ** 32 - 1
        return v - 2 ** 32 if v >= 2 ** 31 else v
    return v


def unquote(text):
    """The bytes of a Go interpreted string or rune literal, quotes included in `text`."""
    if len(text) < 2 or text[0] not in "\"'" or text[-1] != text[0]:
        raise Unparsed("not a quoted literal: %s" % text[:40])
    body, out, i = text[1:-1], bytearray(), 0
    while i < len(body):
        c = body[i]
        if c != "\\":
            out += c.encode("utf-8")
            i += 1
            continue
        e = body[i + 1:i + 2]
        if e in ESCAPES:
            out.append(ESCAPES[e])
            i += 2
        elif e in ("x", "u", "U"):
            n = {"x": 2, "u": 4, "U": 8}[e]
            digits = body[i + 2:i + 2 + n]
            if len(digits) != n or not re.fullmatch(r"[0-9a-fA-F]+", digits):
                raise Unparsed("an escape in %s" % text[:40])
            v = int(digits, 16)
            if e == "x":
                out.append(v)
            else:
                if 0xD800 <= v <= 0xDFFF or v > 0x10FFFF:
                    raise Unparsed("an escape in %s" % text[:40])
                out += chr(v).encode("utf-8")
            i += 2 + n
        elif re.fullmatch(r"[0-7]{3}", body[i + 1:i + 4]) and int(body[i + 1:i + 4], 8) < 256:
            out.append(int(body[i + 1:i + 4], 8))
            i += 4
        else:
            raise Unparsed("an escape in %s" % text[:40])
    return bytes(out)


def corpus(text):
    """The values of a file of Go's fuzzing corpus (`go test fuzz v1`), one per line:
    int, bool, float, str (a string argument) or bytes (a []byte argument)."""
    rows = text.split("\n")
    if not rows or rows[0].strip() != "go test fuzz v1":
        raise Unparsed("not a corpus file of version 1")
    out = []
    for row in (r.strip() for r in rows[1:]):
        if not row:
            continue
        m = re.fullmatch(r"(\[\]byte|math\.Float64frombits|[a-z]+\d*)\((.*)\)", row, re.S)
        if not m:
            raise Unparsed("the line %s" % row[:40])
        t, v = m.group(1), m.group(2)
        try:
            if t in ("int", "int64", "int32"):
                out.append(int(v))
            elif t == "rune":            # how Go writes an int32 that is a valid code point
                out.append(ord(unquote(v).decode("utf-8")))
            elif t == "bool" and v in ("true", "false"):
                out.append(v == "true")
            elif t == "string":
                out.append(unquote(v).decode("utf-8"))
            elif t == "[]byte":
                out.append(unquote(v))
            elif t == "float64":
                out.append(float(v))
            elif t == "math.Float64frombits":
                out.append(struct.unpack("<d", struct.pack("<Q", int(v, 0)))[0])
            else:
                raise Unparsed("the type %s" % t)
        except UnicodeError:
            raise                        # a string that is not text: the caller reports it as such
        except (ValueError, TypeError, struct.error) as e:
            raise Unparsed("the line %s (%s)" % (row[:40], e))
    return out


class GoFuzz(backends.Backend):
    name, langs, method, adapter = "go-fuzz", ("go",), backends.TESTING, True
    executes_code = True
    trust = ("the Go toolchain and its built-in fuzzer running the real function on generated inputs for a "
             "limited time; the inputs differ from run to run; a passing run is a test, never a proof; the "
             "contract as printed in Go by AnyProof, with integers in clauses as checked 64-bit values")
    install = "the Go toolchain from go.dev/dl (go test -fuzz is part of it)"
    # Go spends up to the minimising time on every input with new coverage, not only on a failing one:
    # with 2s a list bug three branches deep took 13 to 29 s to find, with 200ms about 6 s (3 runs each)
    FUZZTIME, PARALLEL, MINIMIZE = "10s", 2, "200ms"

    def detect(self):
        return backends._version(["go", "version"]) if shutil.which("go") else None

    # --- the harness ---------------------------------------------------------------------
    def plan(self, text, func, spec):
        """Everything needed to write the module, or None when the written contract cannot be
        stated exactly for this harness."""
        L = plug.LANGUAGE
        if spec.get("raises"):
            return None
        if any(re.search(pat, text, re.M) for pat in L.refuse):
            return None                  # the file reaches outside the function, or uses a harness name
        if re.search(r"^[ \t]*func\s+(?:TestMain|FuzzContract)\s*\(", plug.blank(text), re.M):
            return None                  # code of the file that would run outside the function under test
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        if fn is None or not fn["params"] or L.gate(text, fn):
            return None                  # Go's fuzzer needs at least one argument
        types = ["".join(t.split()) if t else None for _, t in fn["params"]]
        kinds = [L.kind(t) if t else None for t in types]
        for t, k in zip(types, kinds):
            if k not in ("int", "bool", "str", "float", "list:int") or (
                    k in ("int", "list:int") and t[2 if k != "int" else 0:] not in BOUNDS):
                return None
        params = [p for p, _ in fn["params"]]
        if len(set(params)) != len(params):
            return None
        try:
            # generated lists are separate objects, so `separate(...)` holds on every input
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", [])
                   if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            unit = L.harness(text, fn, [], kinds, req, ens)
            (start, _), _ = plug.header(text)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        cut = unit.rfind("\nfunc main() {\n")
        if unit.startswith(plug.MARK) or cut < 0 or unit[start:start + 5] != "main;":
            return None
        unit = unit[:start] + "ap_unit;" + unit[start + 5:cut] + "\nvar _ = ap_os.Exit\n"
        # The text of the result is needed only for a failure that is reported. Printing it on every
        # execution (encoding/json is instrumented) floods the fuzzer's coverage signal and hides the
        # function's own branches, so it is printed only in the second run of a failing input.
        at = unit.rfind("\nfunc ap_ensures(")
        if at >= 0:
            unit = unit[:at] + unit[at:].replace("ap_show(", "ap_fz_show(")
        seeds = self.seeds(text, types, kinds)
        formal, guards, row, make, lits, texts = [], [], [], [], [], []
        for i, (t, k) in enumerate(zip(types, kinds)):
            a = "ap_f%d" % i
            formal.append(", %s %s" % (a, "[]byte" if k == "list:int" else {"str": "string", "float": "float64"}.get(k, t)))
            if k == "str":
                texts.append("!ap_fz_utf8.ValidString(%s)" % a)
            elif k == "float":
                guards.append("\t\tif ap_fz_math.IsNaN(%s) || ap_fz_math.IsInf(%s, 0) {\n\t\t\tt.Skip()\n\t\t}\n" % (a, a))
            row.append("P%d: %s" % (i, "int64(%s)" % a if k == "int" else a if k != "list:int" else
                                    "ap_map(ap_fz_ints(%s), func(ap_v int64) int64 { return int64(%s(ap_v)) })" % (a, t[2:])))
            make.append("\t\tap_a%d := %s\n" % (i, L.from_canon("ap_c.P%d" % i, t, k)))
        for case in seeds:
            lits.append("\tf.Add(%s)\n" % ", ".join(self.seed_literal(v, t, k) for v, t, k in zip(case, types, kinds)))
        unfit = "\t\t\tif %s {\n\t\t\t\tap_fz_keep(%%s, ap_c)\n\t\t\t\tt.Skip()\n\t\t\t}\n" % " || ".join(texts) if texts else "%.0s"
        test = TEST_FILE % {
            "unfit_panic": unfit % "-1, ap_msg", "unfit_clause": unfit % "ap_j, ap_out",
            "line": LINE, "seeds": "".join(lits), "formal": "".join(formal), "guards": "".join(guards),
            "row": ", ".join(row), "make": "".join(make), "actual": ", ".join("ap_a%d" % i for i in range(len(types))),
            "passed": "".join(", ap_a%d" % i for i in range(len(types)))}
        return {"fn": fn, "params": params, "types": types, "kinds": kinds, "unit": unit, "test": test, "seeds": seeds}

    @staticmethod
    def seeds(text, types, kinds):
        """The fixed seed corpus: boundary values of each type and the integer literals of the file,
        combined position by position and once more shifted by one per parameter."""
        found = sorted({int(x) for x in re.findall(r"(?<![\w.])\d{1,18}(?![\w.])", plug.blank(text))})[:12]
        columns = []
        for t, k in zip(types, kinds):
            if k == "int":
                lo, hi = BOUNDS[t]
                columns.append([0, 1, -1, hi, lo] + [v for v in found if lo <= v <= hi and v > 1])
            elif k == "bool":
                columns.append([False, True])
            elif k == "str":
                columns.append(["", "a", "0", " ", "ab"])
            elif k == "float":
                columns.append([0.0, 1.0, -1.0, 0.5, 2.5])
            else:
                lo, hi = BOUNDS[t[2:]]
                columns.append([[], [0], [1, -1], [1, 2, 3], [3, 1, 2], [hi], [lo, hi], [0, 0]])
        n, out = min(16, max(len(c) for c in columns)), []
        for shift in (0, 1):
            for i in range(n):
                case = [c[(i + shift * j) % len(c)] for j, c in enumerate(columns)]
                if case not in out:
                    out.append(case)
        return out

    @staticmethod
    def seed_literal(v, t, k):
        if k == "int":
            return "%s(%d)" % (t, v)
        if k == "list:int":
            return "[]byte{%s}" % ", ".join("0x%02x" % b for b in encode(v))
        if k == "float":
            return "float64(%r)" % v
        return plug.LANGUAGE.literal(v, k)

    def inputs(self, made, values):
        """{parameter: value} from the values of a corpus file, decoded as the harness decodes them."""
        if len(values) != len(made["params"]):
            raise Unparsed("%d values for %d parameters" % (len(values), len(made["params"])))
        out = {}
        for p, t, k, v in zip(made["params"], made["types"], made["kinds"], values):
            want = {"int": int, "bool": bool, "str": str, "float": float, "list:int": bytes}[k]
            if type(v) is not want:
                raise Unparsed("the value for %s is not of the type of the fuzz argument" % p)
            out[p] = [wrap(x, t[2:]) for x in varints(v)] if k == "list:int" else v
        return out

    # --- running -------------------------------------------------------------------------
    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        made = self.plan(text, func, spec)
        if made is None:
            return None          # never check a different claim from the one written
        budget = str(options.get("fuzztime") or os.environ.get("ANYPROOF_GO_FUZZTIME") or self.FUZZTIME)
        if not TIME.match(budget):
            return {"status": "inconclusive", "reason": "the fuzzing budget %r is not a time (10s) or a count (5000x)" % budget[:20]}
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            try:
                return self.run(made, spec, d, budget)
            except subprocess.TimeoutExpired as e:
                return {"status": "inconclusive", "reason": "go test -fuzz: %s did not finish in %d seconds" % (
                    os.path.basename(str(e.cmd[0])), e.timeout)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "go test -fuzz could not run: %s" % str(e)[:140]}

    def run(self, made, spec, d, budget):
        env = plug.LANGUAGE.environment(d)
        counts, cache, binary = os.path.join(d, "counts"), os.path.join(d, "cache"), os.path.join(d, "unit.test")
        os.mkdir(counts), os.mkdir(cache)
        env["ANYPROOF_FUZZ_COUNTS"] = counts
        for name, body in (("unit.go", made["unit"]), ("unit_test.go", made["test"])):
            with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                fh.write(body)

        def go(argv, limit, more=None):
            return procs.call(argv, capture_output=True, text=True, errors="replace", timeout=limit, cwd=d,
                                  stdin=subprocess.DEVNULL, env=dict(env, **(more or {})))
        r = go(["go", "mod", "init", "ap_unit"], 60)
        if r.returncode == 0:
            # the first build on a machine compiles the standard library with coverage instrumentation
            r = go(["go", "test", "-c", "-fuzz=FuzzContract", "-o", binary, "."], 600)
        if r.returncode != 0 or not os.path.isfile(binary):
            rows = [x.strip() for x in (r.stderr or r.stdout).split("\n") if x.strip() and not x.startswith("#")]
            return {"status": "inconclusive", "reason": "the fuzzing harness could not be built: %s" % (
                rows[0][:200] if rows else "no message")}
        count = int(re.sub(r"\D", "", budget))
        seconds = 600 if budget.endswith("x") else 1 if budget.endswith("ms") else count * (60 if budget.endswith("m") else 1)
        argv = [binary, "-test.run=^$", "-test.fuzz=^FuzzContract$", "-test.fuzztime=" + budget,
                "-test.parallel=%d" % self.PARALLEL, "-test.fuzzminimizetime=" + self.MINIMIZE,
                "-test.fuzzcachedir=" + cache]
        r = go(argv, seconds + 90)
        out = r.stdout + r.stderr
        how = "go test -fuzz for %s with %d workers from a fixed seed corpus of %d inputs" % (
            budget if not budget.endswith("x") else budget[:-1] + " executions", self.PARALLEL, len(made["seeds"]))
        folder = os.path.join(d, "testdata", "fuzz", "FuzzContract")
        files = sorted(os.listdir(folder)) if os.path.isdir(folder) else []
        seed = re.search(r"failure while testing seed corpus entry: FuzzContract/seed#(\d+)", out)
        if files or seed:
            return self.failure(made, spec, how, go, binary, folder, files, seed)
        if r.returncode != 0 or not re.search(r"^PASS\s*$", out, re.M):
            rows = [x.strip() for x in out.split("\n") if x.strip() and not x.startswith("fuzz: elapsed")]
            return {"status": "inconclusive", "reason": "go test -fuzz ended without a result and without a failing "
                    "input: %s" % (rows[-1][:160] if rows else "no output")}
        held = declined = unevaluated = unfit = 0
        seen = None
        for name in sorted(os.listdir(counts)):
            try:
                with open(os.path.join(counts, name), encoding="utf-8") as fh:
                    got = json.load(fh)
            except (OSError, ValueError):
                continue
            if name.endswith(".seen"):
                seen = seen or got
            else:
                held, declined, unevaluated, unfit = held + got[0], declined + got[1], unevaluated + got[2], unfit + got[3]
        if unfit or seen:
            # the harness saw the real function fail, on a string that is not text: AnyProof cannot be
            # given this input, so nothing can confirm it and it is reported as a possible failure
            j = (seen or {}).get("clause", -1)
            what = ("ensures clause violated: %s" % spec["ensures"][j] if isinstance(j, int) and 0 <= j < len(
                spec.get("ensures", [])) else str((seen or {}).get("outcome") or "a failure"))
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": made["fn"]["line"],
                "what": ("%s, on an input with a string that is not valid UTF-8: %s" % (what, (seen or {}).get("row", "")))[:400],
                "reason": "seen %d times by the harness of %s; the input cannot be handed to AnyProof to run again, "
                          "and no failure on an input that can was found" % (max(unfit, 1), how)}]}
        total = [int(x) for x in re.findall(r"execs: (\d+)", out)]
        told = ("; the fuzzer's last progress line reports %d executions, which include skipped inputs and leave out "
                "the runs it makes to minimise inputs" % total[-1]) if total else ""
        extra = "".join(", %d %s" % (n, w) for n, w in (
            (declined, "more were declined by the function"),
            (unevaluated, "more were run but not checked because an ensures clause could not be evaluated "
                          "on them (an index outside a list or a number outside 64 bits)")) if n)
        if not held:
            return {"status": "inconclusive", "reason": "%s: no execution satisfied the requires clauses and had every "
                    "ensures clause evaluated%s%s" % (how, extra, told)}
        return {"status": "tested_no_violation", "executions": held, "declined": declined,
                "not_evaluated": unevaluated, "fuzzer_executions": total[-1] if total else None, "budget": budget,
                "reason": "%s: %d executions of the real function satisfied the requires clauses and every ensures "
                          "clause held on each (counted by the harness; the same input can be run more than once)%s%s. "
                          "Go's fuzzer is not deterministic: another run tries other inputs. This is a test, not a proof"
                          % (how, held, extra, told)}

    def failure(self, made, spec, how, go, binary, folder, files, seed):
        """The failing input, read from the file Go wrote (or the seed Go names), and run once more."""
        try:
            if files:
                with open(os.path.join(folder, files[0]), encoding="utf-8", errors="surrogateescape") as fh:
                    inputs = self.inputs(made, corpus(fh.read()))
                entry = files[0]
            else:
                inputs = self.seed_inputs(made, int(seed.group(1)))
                entry = "seed#%s" % seed.group(1)
        except UnicodeError:
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": made["fn"]["line"],
                "what": "the fuzzing process stopped on an input with a string that is not valid UTF-8",
                "reason": "found by %s; the input cannot be handed to AnyProof to run again" % how}]}
        except (Unparsed, OSError, IndexError) as e:
            return {"status": "inconclusive", "reason": "%s reported a failure, but its failing input could not be "
                    "read: %s" % (how, str(e)[:120])}
        r = go([binary, "-test.run=^FuzzContract$/^%s$" % re.escape(entry)], 60, {"ANYPROOF_FUZZ_SHOW": "1"})
        out = r.stdout + r.stderr
        m = re.search(re.escape(LINE) + r"(\{.*\})\s*$", out, re.M)
        what = "the fuzzing process stopped on this input (a fatal error of the Go runtime, or the process ended)"
        if m:
            try:
                got = json.loads(m.group(1))
                shown = [got["args"]["P%d" % i] for i in range(len(made["params"]))]
            except (ValueError, KeyError, TypeError):
                return {"status": "inconclusive", "reason": "%s reported a failure, but the harness's line could not be read" % how}
            if shown != [inputs[p] for p in made["params"]]:
                return {"status": "inconclusive", "reason": "%s reported a failure, but the arguments the harness printed "
                        "are not the ones decoded from Go's failing input file" % how}
            j = got.get("clause", -1)
            what = ("ensures clause violated: %s (returns %s)" % (spec["ensures"][j], got.get("outcome"))
                    if isinstance(j, int) and 0 <= j < len(spec.get("ensures", [])) else str(got.get("outcome")))
        elif r.returncode == 0:
            return {"status": "inconclusive", "reason": "%s reported a failure that a second run of the same input "
                    "did not show" % how}
        return {"status": "potential_counterexample", "failures": [{
            "status": "potential_counterexample", "what": what[:300], "line": made["fn"]["line"], "inputs": inputs,
            "reason": "found by %s (input %s); not replayed by AnyProof" % (how, "minimised by the fuzzer" if files else "of the seed corpus")}]}

    def seed_inputs(self, made, index):
        case = made["seeds"][index]
        return {p: ([wrap(x, t[2:]) for x in v] if k == "list:int" else v)
                for p, t, k, v in zip(made["params"], made["types"], made["kinds"], case)}


BACKEND = GoFuzz()
