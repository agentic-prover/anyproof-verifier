"""libFuzzer: coverage-guided fuzzing of one C++ (or scalar C) function against its written contract.

The harness is the source file as it is, the clause helpers of the C++ language plug-in, and an
`LLVMFuzzerTestOneInput` that decodes the fuzzer's bytes into the arguments, keeps the inputs that
satisfy `requires`, calls the real function and evaluates every `ensures` clause. It is built with
the address and undefined-behaviour sanitizers, so an out-of-bounds access, a signed overflow or a
division by zero inside the function stops the run as well.

This is testing. A passing run is `tested_no_violation` with the number of executions that met
`requires`; a stopped run is a proposed input, which AnyProof runs on the real function again."""
import json
import os
import re
import shutil
import subprocess
import tempfile

from .. import procs, langtest
from ..backends import Backend, TESTING, _version
from ..langplugins import cpp as plug

L = plug.LANGUAGE
VECTOR = re.compile(r"^(?:std::)?vector<\s*(.+?)\s*>$")
PROBE = ('#include <fuzzer/FuzzedDataProvider.h>\nextern "C" int LLVMFuzzerTestOneInput(const uint8_t* d, size_t n) '
         "{ FuzzedDataProvider p(d, n); return p.ConsumeBool() ? 0 : 0; }\n")
SANITIZE = "address,undefined"

HELPERS = r"""
#include <fuzzer/FuzzedDataProvider.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <exception>
static const bool ap_showing = getenv("AP_SHOW") != nullptr;
// integers: four bytes as they lie in the input, so a constant the function compares with can be
// placed by the fuzzer; a 64-bit parameter gets a value of the 32-bit range
template <class T> void ap_take(FuzzedDataProvider& p, T& x) {
    if constexpr (std::is_same_v<T, bool>) x = p.ConsumeBool();
    else if constexpr (std::is_integral_v<T>) {
        unsigned char b[4] = {0, 0, 0, 0}; p.ConsumeData(b, 4);
        int32_t v; memcpy(&v, b, 4); x = (T)v;
    } else if constexpr (std::is_floating_point_v<T>)
        x = p.ConsumeBool() ? (T)(p.ConsumeIntegralInRange<int>(-4000, 4000) / 4.0) : p.ConsumeFloatingPoint<T>();
    else {
        x = p.ConsumeRandomLengthString(AP_STRING);
        for (auto& c : x) { unsigned char u = (unsigned char)c; if (u < 32 || u > 126) c = (char)(32 + u % 95); }
    }
}
template <class T> void ap_take(FuzzedDataProvider& p, std::vector<T>& x) {
    size_t n = p.ConsumeIntegralInRange<size_t>(0, AP_LENGTH);
    x.clear();
    for (size_t i = 0; i < n; i++) { T e{}; ap_take(p, e); x.push_back(std::move(e)); }
}
template <class T> std::string ap_j(const std::vector<T>& v);
template <class T> std::string ap_j(const T& x) {
    if constexpr (std::is_same_v<T, bool>) return x ? "true" : "false";
    else if constexpr (std::is_integral_v<T>) return std::to_string((long long)x);
    else if constexpr (std::is_floating_point_v<T>) { char b[64]; snprintf(b, sizeof b, "%.17g", (double)x); return b; }
    else { std::string s = "\""; for (char c : x) { if (c == '"' || c == '\\') s += '\\'; s += c; } return s + "\""; }
}
template <class T> std::string ap_j(const std::vector<T>& v) {
    std::string s = "["; for (size_t i = 0; i < v.size(); i++) { if (i) s += ", "; s += ap_j(v[i]); } return s + "]"; }
"""


class LibFuzzer(Backend):
    name, langs, method, adapter = "libfuzzer", ("c", "cpp"), TESTING, True
    executes_code = True
    trust = ("the function was run on inputs chosen by libFuzzer's coverage-guided search, built with the address "
             "and undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not generated "
             "were not tested, so absence of a failure is not a proof")
    install = "an LLVM clang that ships libFuzzer (brew install llvm)"
    # executions, seconds in all, seconds for one input. A chain of three byte comparisons is reached
    # after 20000 to 200000 executions (six seeds), so 200000 would be too few to rely on.
    RUNS, SECONDS, PER_INPUT = 1000000, 10, 5
    LENGTH, STRING, BYTES = 16, 32, 512            # list elements, string characters, most input bytes
    _found = False

    # ---- the compiler: one that can link -fsanitize=fuzzer (Apple's clang cannot)
    def compiler(self):
        if self._found is False:
            LibFuzzer._found = self.search()
        return self._found

    def search(self):
        seen = []
        for cand in (os.environ.get("ANYPROOF_LIBFUZZER_CXX"), shutil.which("clang++"),
                     "/opt/homebrew/opt/llvm/bin/clang++", "/usr/local/opt/llvm/bin/clang++"):
            if not cand or not os.path.isfile(cand) or not os.access(cand, os.X_OK):
                continue
            real = os.path.realpath(cand)
            if real in seen:
                continue
            seen.append(real)
            if self.links(cand, real):
                return cand
        return None

    @staticmethod
    def links(cand, real):
        """True when this compiler builds a fuzz target. The answer is kept per compiler binary."""
        try:
            st = os.stat(real)
            note = os.path.join(tempfile.gettempdir(), "anyproof-libfuzzer-%d.json" % os.getuid())
            stamp = "%s:%d:%d" % (real, st.st_mtime_ns, st.st_size)
        except (OSError, AttributeError):
            return False
        known = {}
        try:
            with open(note, encoding="utf-8") as fh:
                known = json.load(fh)
            if isinstance(known, dict) and isinstance(known.get(stamp), bool):
                return known[stamp]
        except (OSError, ValueError):
            pass
        ok = False
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "probe.cpp"), "w", encoding="utf-8") as fh:
                fh.write(PROBE)
            try:
                r = procs.call([cand, "-std=c++17", "-w", "-fsanitize=fuzzer," + SANITIZE, "probe.cpp", "-o", "probe"],
                                   capture_output=True, text=True, timeout=120, cwd=d)
                ok = r.returncode == 0 and os.path.isfile(os.path.join(d, "probe"))
            except (OSError, subprocess.TimeoutExpired):
                ok = False
        try:
            known = known if isinstance(known, dict) else {}
            known[stamp] = ok
            with open(note, "w", encoding="utf-8") as fh:
                json.dump(known, fh)
        except OSError:
            pass
        return ok

    def detect(self):
        cxx = self.compiler()
        v = cxx and _version([cxx, "--version"])
        return ("libFuzzer of " + v)[:80] if v else None

    # ---- the harness
    def harness(self, text, lang, func, spec):
        """(program, fn, kinds, ensures texts, wide parameters) or None when the contract cannot be stated
        exactly, or the source must not be run."""
        if any(re.search(pat, text, re.M) for pat in L.refuse):
            return None                      # the file reaches outside the function: not run
        if spec.get("raises"):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        if fn is None or fn["ret"] is None:
            return None
        kinds = [L.kind(t) if t else None for _, t in fn["params"]]
        void = L.bare(fn["ret"]) == "void"
        if any(k is None for k in kinds) or not (void or L.kind(fn["ret"])):
            return None
        params = [p for p, _ in fn["params"]]
        types = [L.ctype(t) for _, t in fn["params"]]
        if any(p.startswith("ap_") or p == "result" for p in params):
            return None
        if lang == "c":
            # the C file is built as C beside the harness: scalars only, and the function must be linkable
            if any(k not in ("int", "bool", "float") for k in kinds) or not (void or L.kind(fn["ret"]) in ("int", "bool", "float")):
                return None
            if re.search(r"\b(?:static|inline)\b[^;{}()]*\b%s\s*\(" % re.escape(func), text):
                return None
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", [])
                   if not re.match(r"^\s*separate\(", c)]         # decoded arguments are always separate objects
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
        except langtest.Unreadable:
            return None                      # never check a different claim from the one written
        n = len(ens)
        shown = lambda names: ' + ", " + '.join('std::string("\\"%s\\": ") + ap_j(%s)' % (p, q) for p, q in zip(params, names)) or '""'
        rows = ["static unsigned long long ap_ran = 0, ap_held[%d] = {0};" % max(n, 1),
                "static void ap_done() {",
                '    fprintf(stderr, "AP_RAN %llu", ap_ran);',
                '    for (int j = 0; j < %d; j++) fprintf(stderr, " %%llu", ap_held[j]);' % n,
                '    fprintf(stderr, "\\n");', "}",
                "static const int ap_registered = atexit(ap_done);",
                'extern "C" int LLVMFuzzerTestOneInput(const uint8_t* ap_data, size_t ap_size) {',
                "    FuzzedDataProvider ap_p(ap_data, ap_size);"]
        rows += ["    %s %s{}; ap_take(ap_p, %s);" % (t, p, p) for p, t in zip(params, types)]
        rows += ["    bool ap_ok = false;",
                 "    try { ap_ok = (%s); } catch (const ap_noclause&) { ap_ok = false; }" % (" && ".join(req) or "true"),
                 "    if (!ap_ok) return -1;              // not an input of the contract: not kept",
                 "    ap_ran++;",
                 '    if (ap_showing) fprintf(stderr, "AP_INPUT {%%s}\\n", (%s).c_str());' % shown(params)]
        rows += ["    auto %s = %s;" % (L.old_name(p), p) for p in params]
        rows += ["    bool ap_returned = false;", "    try {",
                 "        %s%s(%s);" % ("" if void else "auto result = ", func, ", ".join(params)),
                 "        ap_returned = true;",
                 '        if (ap_showing) fprintf(stderr, "AP_RETURNED\\n");',
                 "        int ap_bad = -1;"]
        rows += ["        try { if (%s) ap_held[%d]++; else if (ap_bad < 0) ap_bad = %d; } catch (const ap_noclause&) { }"
                 % (c, j, j) for j, c in enumerate(ens)]
        rows += ['        if (ap_bad >= 0) { fprintf(stderr, "AP_FAIL %%d {%%s}\\n", ap_bad, (%s).c_str()); abort(); }'
                 % shown([L.old_name(p) for p in params]),
                 "    } catch (const std::invalid_argument&) { return 0;       // the function declined the input",
                 "    } catch (const std::domain_error&) { return 0;",
                 "    } catch (const std::runtime_error&) { return 0;",
                 "    } catch (const std::exception& ap_e) {",
                 '        if (!ap_returned) { fprintf(stderr, "AP_THROWN %s\\n", ap_e.what()); abort(); }',
                 "    }", "    return 0;", "}"]
        if lang == "c":
            head = 'extern "C" %s %s(%s);\n' % (L.bare(fn["ret"]), func, ", ".join(types))
        else:
            head = text + "\n"
        limits = "#define AP_LENGTH %d\n#define AP_STRING %d\n" % (self.LENGTH, self.STRING)
        wide = [p for p, t in zip(params, types) if any(re.search(r"\b%s\b" % re.escape(w), t) for w in L.WIDE)]
        return head + L.PRELUDE + limits + HELPERS + "\n".join(rows) + "\n", fn, kinds, list(spec.get("ensures", [])), wide

    def need(self, kind):
        """Input bytes that decode to one value of this kind."""
        if kind.startswith("list:"):
            return 1 + self.LENGTH * self.need(kind[5:])
        return {"int": 4, "bool": 1, "float": 9}.get(kind, self.STRING + 2)

    def build(self, d, text, lang, program):
        """None when built, or the reason it could not be."""
        cxx = self.compiler()
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all"]
        steps = []
        if lang == "c":
            cc = os.path.join(os.path.dirname(cxx), "clang")
            with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
                fh.write(text)
            steps.append([cc if os.path.isfile(cc) else "clang", "-c"] + flags + [
                "-fsanitize=fuzzer-no-link," + SANITIZE, "unit.c", "-o", "unit.o"])
        with open(os.path.join(d, "fuzz.cpp"), "w", encoding="utf-8") as fh:
            fh.write(program)
        steps.append([cxx, "-std=c++17"] + flags + ["-fsanitize=fuzzer," + SANITIZE, "fuzz.cpp"] + (
            ["unit.o"] if lang == "c" else []) + ["-o", "fuzz"])
        for argv in steps:
            try:
                r = procs.call(argv, capture_output=True, text=True, timeout=180, cwd=d, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return "the compiler did not finish"
            except OSError as e:
                return str(e)
            if r.returncode != 0:
                rows = [x for x in r.stderr.split("\n") if "error" in x.lower()] or r.stderr.strip().split("\n")[-1:]
                return rows[0].strip()[:200] if rows else "the compiler failed"
        return None

    @staticmethod
    def environment(show=False):
        env = dict(os.environ)
        env["ASAN_OPTIONS"] = "detect_leaks=0:symbolize=0"        # no symbolizer process: reports are read by kind
        env["UBSAN_OPTIONS"] = "halt_on_error=1:symbolize=0"
        env.pop("AP_SHOW", None)
        if show:
            env["AP_SHOW"] = "1"
        return env

    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        if lang not in self.langs or not self.compiler():
            return None
        try:
            made = self.harness(text, lang, func, spec)
        except (KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            made = None
        if made is None:
            return None
        program, fn, kinds, ensures, wide = made
        runs, seconds = int(options.get("runs", self.RUNS)), int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            why = self.build(d, text, lang, program)
            if why:
                return {"status": "inconclusive", "reason": "the fuzz target could not be built: %s" % why}
            found = os.path.join(d, "found")
            os.mkdir(found)
            argv = [os.path.join(d, "fuzz"), "-seed=1", "-runs=%d" % runs, "-max_total_time=%d" % seconds,
                    "-artifact_prefix=%s/" % found, "-max_len=%d" % max(16, min(self.BYTES, 8 + sum(self.need(k) for k in kinds))),
                    "-len_control=0", "-use_value_profile=1",
                    "-timeout=%d" % self.PER_INPUT, "-rss_limit_mb=2048", "-detect_leaks=0", "-print_final_stats=0"]
            try:
                r = procs.call(argv, capture_output=True, text=True, errors="replace", cwd=d, stdin=subprocess.DEVNULL,
                                   timeout=seconds + 60 + self.PER_INPUT, env=self.environment())
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "libFuzzer did not finish"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "the fuzz target could not be run: %s" % e}
            log = r.stderr or ""
            kept = sorted(os.listdir(found))
            if r.returncode == 0 and not kept:
                return self.passed(log, ensures, wide, seconds)
            if not kept:
                tail = [x for x in log.strip().split("\n") if x.strip()][-1:]
                return {"status": "inconclusive", "reason": "libFuzzer stopped without a result (exit %d): %s" % (
                    r.returncode, tail[0][:160] if tail else "")}
            # the run stopped on an input. The same binary runs that one input again and says what the
            # arguments were, and how far it got.
            try:
                again = procs.call([os.path.join(d, "fuzz"), "-timeout=%d" % self.PER_INPUT, "-detect_leaks=0",
                                        os.path.join(found, kept[0])], capture_output=True, text=True, errors="replace",
                                       cwd=d, stdin=subprocess.DEVNULL, timeout=self.PER_INPUT + 60,
                                       env=self.environment(show=True))
            except (subprocess.TimeoutExpired, OSError):
                return {"status": "inconclusive", "reason": "libFuzzer stopped on an input that could not be run again"}
        return self.stopped(kept[0], again, fn, kinds, ensures)

    def scope(self, wide):
        return "lists of at most %d elements, strings of at most %d printable ASCII characters%s" % (
            self.LENGTH, self.STRING, ", 64-bit integers (%s) drawn from the 32-bit range" % ", ".join(wide) if wide else "")

    def passed(self, log, ensures, wide, seconds):
        done = re.search(r"^Done (\d+) runs", log, re.M)
        count = re.findall(r"^AP_RAN((?: \d+)+)\s*$", log, re.M)
        if not done or not count:
            return {"status": "inconclusive", "reason": "libFuzzer's output was not understood"}
        nums = [int(x) for x in count[-1].split()]
        ran, held = nums[0], nums[1:]
        total = int(done.group(1))
        if not ran:
            return {"status": "inconclusive", "reason": "none of libFuzzer's %d inputs satisfied the requires clauses" % total}
        never = [c for c, h in zip(ensures, held) if not h] if len(held) == len(ensures) else list(ensures)
        if ensures and len(never) == len(ensures):
            return {"status": "inconclusive", "reason": "libFuzzer ran %d inputs that satisfy the requires clauses and "
                    "the function did not stop, but no ensures clause could be evaluated on any of them, so the "
                    "contract was not tested" % ran}
        return {"status": "tested_no_violation", "ran": ran, "executions": total, "reason": (
            "libFuzzer (coverage-guided, seed 1, %d executions, at most %d seconds) ran the real function on %d "
            "inputs that satisfy the requires clauses, built with the address and undefined-behaviour sanitizers "
            "(%s); none failed and every clause that could be evaluated held%s. This is a test, not a proof"
            % (total, seconds, ran, self.scope(wide),
               " (not evaluated on any input: %s)" % "; ".join(never) if never else ""))}

    def stopped(self, artifact, again, fn, kinds, ensures):
        log = again.stderr or ""
        shown = re.findall(r"^AP_INPUT (\{.*\})\s*$", log, re.M)
        failed = re.findall(r"^AP_FAIL (\d+) (\{.*\})\s*$", log, re.M)
        thrown = re.findall(r"^AP_THROWN (.*)$", log, re.M)
        at = log.rfind("AP_INPUT ")
        returned = at >= 0 and "AP_RETURNED" in log[at:]
        try:
            inputs = json.loads((failed[-1][1] if failed else shown[-1]) if (failed or shown) else "null")
        except ValueError:
            inputs = None
        kind = artifact.split("-")[0]
        if again.returncode == 0:
            return {"status": "inconclusive", "reason": "libFuzzer stopped on an input, but running that input again "
                    "did not stop: nothing is concluded"}
        if not isinstance(inputs, dict):
            return {"status": "inconclusive", "reason": "libFuzzer stopped before the function was called (while the "
                    "arguments were made or a requires clause was evaluated): nothing is concluded"}
        if kind in ("timeout", "oom"):
            return {"status": "inconclusive", "reason": "on the input %s the function %s; this is not reported as a "
                    "failure of the contract" % (json.dumps(inputs), "ran for more than %d seconds" % self.PER_INPUT
                                                 if kind == "timeout" else "used more than 2 GB of memory")}
        if failed:
            what = "ensures clause violated: " + ensures[int(failed[-1][0])]
        elif returned:
            # the function returned and the run died while a clause was evaluated (arithmetic of the
            # clause left the 64-bit range): this says nothing about the function
            return {"status": "inconclusive", "reason": "on the input %s the function returned, and evaluating a clause "
                    "of the contract itself overflowed: nothing is concluded" % json.dumps(inputs)}
        elif thrown:
            what = "throws an exception of the standard library (%s)" % thrown[-1].strip()[:80]
        else:
            told = re.search(r"runtime error: (.+)", log) or re.search(r"ERROR: AddressSanitizer: ([\w-]+)", log)
            what = "stops with undefined behaviour or a crash inside the function%s" % (
                " (%s)" % told.group(1).strip()[:100] if told else "")
        return {"status": "potential_counterexample", "failures": [{
            "status": "potential_counterexample", "what": what, "line": None, "inputs": inputs,
            "reason": "found by libFuzzer on the real function built with sanitizers; not replayed by AnyProof"}]}


BACKEND = LibFuzzer()
