"""AFL++: coverage-guided fuzzing of one C++ (or scalar C) function against its written contract.

The program is the one the libFuzzer adapter makes (same decoding of the input, same printed clauses, same
rules for a declined input), so every fuzzer judges a contract the same way. `Shared` below holds what AFL++,
honggfuzz, RapidCheck and FuzzTest need besides: counters in a mapped file, because these tools run the
function in processes whose output is lost; the smallest and largest value of each integer type; and more
reasons not to run a file.

This is testing: `tested_no_violation` with the number of inputs run, or a proposed input."""
import json
import os
import re
import shutil
import signal
import struct
import subprocess
import tempfile
import time

from . import libfuzzer
from ..backends import _version, find_tool
from ..langplugins import cpp as plug
from .. import procs

L = plug.LANGUAGE
CPP_WORDS = set("""alignas alignof and asm auto bool break case catch char class const constexpr const_cast continue
decltype default delete do double dynamic_cast else enum explicit extern false float for friend goto if inline int long
mutable namespace new noexcept not nullptr operator or private protected public register reinterpret_cast return short
signed sizeof static static_assert static_cast struct switch template this throw true try typedef typeid typename
union unsigned using virtual void volatile while""".split())
# names by which code can tell that a fuzzer or a sanitizer built it, and then behave differently
AWARE = re.compile(r"\b(?:__AFL\w*|FUZZING_BUILD\w*|FUZZTEST\w*|HFUZZ\w*|HFND\w*|LLVMFuzzer\w*|__has_feature|"
                   r"__SANITIZE\w*|\w*ADDRESS_SANITIZER|__(?:a|ub|l|m|t)san_\w+|__sanitizer_\w+|__NO_STRING_INLINES)\b")

COUNTERS = r"""
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <exception>
#include <limits>
#include <fcntl.h>
#include <sys/mman.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
// counters in a file that the adapter maps too: the tool may end this process at any moment
static const size_t ap_table_size = 131072, ap_text_at = 65536;
static unsigned long long* ap_table() {
#ifdef __linux__
    prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);          // a stopped input must not start the system's crash handler
#endif
    const char* f = getenv("AP_TABLE");
    int fd = f ? open(f, O_RDWR) : -1;
    void* m = fd < 0 ? MAP_FAILED : mmap(nullptr, ap_table_size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (m == MAP_FAILED) { fprintf(stderr, "AP_NOTABLE\n"); _exit(98); }
    close(fd);
    return (unsigned long long*)m;
}
static unsigned long long* const ap_t = ap_table();
static unsigned long long &ap_execs = ap_t[0], &ap_ran = ap_t[1], &ap_stops = ap_t[2], &ap_open = ap_t[3],
                          &ap_lost = ap_t[4], &ap_back = ap_t[5];
static unsigned long long* const ap_held = ap_t + 16;
static const bool ap_ends = getenv("AP_ENDS") != nullptr;
struct ap_leave { ~ap_leave() { ap_open = 0; } };
"""
TAKE = "int32_t v; memcpy(&v, b, 4); x = (T)v;"
TAKE_ENDS = TAKE + """
        if constexpr (sizeof(T) > 4) if (ap_ends) {
            if (v == INT32_MIN) x = std::numeric_limits<T>::min();
            if (v == INT32_MAX) x = std::numeric_limits<T>::max(); }"""
MARK = 'extern "C" int LLVMFuzzerTestOneInput('


class Unfit(ValueError):
    """The generated program does not have the expected form: the function is not sent."""


def swap(text, old, new, count=1):
    if text.count(old) != count:
        raise Unfit(old)
    return text.replace(old, new)


def scrub(env):
    """Without the user's own settings for the tools."""
    return {k: v for k, v in env.items() if not re.match(
        r"(?:AFL_|AP_|HFUZZ|RC_PARAMS|FUZZTEST_|CENTIPEDE_|GTEST_|TEST_|(?:A|UB|L|M|T)SAN_OPTIONS)", k)}


class Shared(libfuzzer.LibFuzzer):
    """What the fuzzers that are not libFuzzer have in common."""
    title = ""
    TABLE, TEXT_AT = 131072, 65536

    def compiler(self):
        raise NotImplementedError

    def fit(self, text, lang, tail):
        """False when the file could make the harness, or the function under the harness, mean something else."""
        plain = re.sub(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|//[^\n]*|/\*.*?\*/',
                       lambda m: m.group(0) if m.group(0)[0] in "\"'" else " ", text.replace("\\\n", ""), flags=re.S)
        if AWARE.search(plain) or re.search(r"\bap_\w+|\bstd\s*::\s*(?:_?exit|abort|quick_exit)\b|^\s*#\s*pragma\b(?!\s+once)",
                                            plain, re.M):
            return False
        for m in re.finditer(r"^[ \t]*#[ \t]*(if|ifdef|ifndef|elif)\b[ \t]*(.*)$", plain, re.M):
            guard = re.match(r"(\w+)\s*$", m.group(2))
            if guard and guard.group(1) == "__cplusplus":
                continue
            if m.group(1) == "ifndef" and guard and re.match(
                    r"\s*#[ \t]*define[ \t]+%s[ \t]*(?:\n|$)" % guard.group(1), plain[m.end():]):
                continue
            return False                     # which branch is compiled depends on the build
        if lang == "c":
            return True                      # compiled on its own: its macros and operators do not reach the harness
        if re.search(r"\boperator\b(?!\s*(?:\(\s*\)|\[\s*\]))|\bnamespace\s+std\b", plain):
            return False                     # a clause compares with ==, <, + and may pick up the file's own
        used = set(re.findall(r"[A-Za-z_]\w*", tail)) | CPP_WORDS
        return not any(x in used or x.startswith("_") for x in self.macros(plain)) and not re.search(
            r"^[ \t]*#[ \t]*undef\b", plain, re.M)

    @staticmethod
    def macros(text):
        return list(dict.fromkeys(re.findall(r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)", text.replace("\\\n", ""), re.M)))

    def harness(self, text, lang, func, spec):
        made = super().harness(text, lang, func, spec)
        if made is None:
            return None
        program, fn, kinds, ensures, wide = made
        at = program.rindex(L.PRELUDE)
        head, tail = program[:at], program[at:]
        tail = swap(tail, "static unsigned long long ap_ran = 0, ap_held[%d] = {0};" % max(len(ensures), 1), "")
        tail = swap(tail, libfuzzer.HELPERS, COUNTERS + libfuzzer.HELPERS)
        tail = swap(tail, TAKE, TAKE_ENDS)
        tail = swap(tail, "    bool ap_ok = false;\n",
                    "    ap_execs++; if (ap_open) ap_lost++;\n    ap_open = 1; ap_leave ap_l; ap_back = 0; ap_t[6] = (unsigned long long)time(nullptr);\n    bool ap_ok = false;\n")
        tail = swap(tail, "        ap_returned = true;\n", "        ap_returned = true; ap_back = 1;\n")
        for what in ('fprintf(stderr, "AP_FAIL ', 'fprintf(stderr, "AP_THROWN '):
            tail = swap(tail, what, "ap_stops++; " + what)
        tail = swap(tail, "return -1;  ", "return 0;  ")
        tail = self.adapt(tail, [L.ctype(t) for _, t in fn["params"]], [p for p, _ in fn["params"]])
        if tail is None or not self.fit(text, lang, tail):
            return None
        shapes = [k + "/%d" % (8 if p in wide else 4) for k, (p, _) in zip(kinds, fn["params"])]
        if lang != "c":                      # the function is compiled; its macros must not reach what follows
            head += "".join("#undef %s\n" % x for x in self.macros(text))
        return head + tail, fn, kinds, ensures, wide, shapes

    def adapt(self, tail, types, params):
        return tail

    # ---- running
    def compile(self, d, steps):
        for argv in steps:
            try:
                r = procs.call(argv, capture_output=True, text=True, errors="replace", timeout=300, cwd=d,
                                   stdin=subprocess.DEVNULL, env=self.build_environment(d))
            except subprocess.TimeoutExpired:
                return "the compiler did not finish"
            except OSError as e:
                return str(e)
            if r.returncode != 0:
                rows = [x for x in r.stderr.split("\n") if "error" in x.lower()] or r.stderr.strip().split("\n")[-1:]
                return rows[0].strip()[:200] if rows else "the compiler failed"
        return None

    def build_environment(self, d):
        return dict(scrub(os.environ), TMPDIR=d)

    def write(self, d, text, lang, program):
        for name, body in [("fuzz.cpp", program)] + ([("unit.c", text)] if lang == "c" else []):
            with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                fh.write(body)

    def run_environment(self, d, ends, show=False):
        env = dict(scrub(os.environ), AP_TABLE=os.path.join(d, "table"), TMPDIR=d, HOME=d)
        env["ASAN_OPTIONS"] = "abort_on_error=1:detect_leaks=0:symbolize=0:hard_rss_limit_mb=2048"
        env["UBSAN_OPTIONS"] = "halt_on_error=1:abort_on_error=1:symbolize=0"
        if ends:
            env["AP_ENDS"] = "1"
        if show:
            env["AP_SHOW"] = "1"
        return env

    def launch(self, argv, d, env, limit):
        """(exit code or None after the time limit, output). Nothing of the run is left behind."""
        with open(os.path.join(d, "log"), "w+b") as log:
            p = procs.Popen(argv, cwd=d, env=env, stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                 start_new_session=True)
            try:
                code = p.wait(timeout=limit)
            except subprocess.TimeoutExpired:
                code = None
                p.send_signal(signal.SIGTERM)        # lets the tool end the processes it started
                try:
                    p.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    pass
            finally:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                p.wait()
            self._ended = time.time()
            size = log.seek(0, 2)
            log.seek(max(0, size - 4000000))
            return code, log.read().decode("utf-8", "replace")

    def clear(self, d):
        with open(os.path.join(d, "table"), "wb") as fh:
            fh.write(bytes(self.TABLE))

    def table(self, d, clauses):
        with open(os.path.join(d, "table"), "rb") as fh:
            raw = fh.read()
        n = struct.unpack_from("=%dQ" % (16 + clauses), raw)
        text = raw[self.TEXT_AT:].split(b"\0", 1)[0].decode("utf-8", "replace")
        return {"executions": n[0], "ran": n[1], "stops": n[2], "lost": n[4],
                "open": n[3], "since": n[6], "back": n[5], "held": n[16:], "input": text}

    def seeds(self, shapes):
        """Inputs that hold 0, 1, -1 and both ends of the integer types in every position, in the
        layout that ap_take reads: numbers and characters from the front, lengths and choices from the back."""
        words = [struct.pack("=i", v) for v in (0, 1, -1, -2 ** 31, 2 ** 31 - 1)]
        flat = all(re.match(r"(?:int|bool)/", s) for s in shapes)
        out = []
        for i, w in enumerate(words):
            for other in ([w] if flat and len(shapes) < 2 else [w, words[(i + 1) % 5], words[7 - i if i > 2 else i]]):
                body = (w + other) * 9
                out += [body] if flat else [body + bytes([n]) * 4 for n in (0, 1, 2, 16)]
        out += [b"\0", bytes(range(48, 112))]
        return list(dict.fromkeys(out))

    def scope(self, wide):
        text = super().scope(wide)
        return text.replace("drawn from the 32-bit range", "drawn from the 32-bit range and the two ends of their type"
                            ) if self._ends else text
    _ends, _ended = False, 0.0

    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")) or lang not in self.langs:
            return None
        if not self.compiler():
            return None
        try:
            made = self.harness(text, lang, func, spec)
        except (KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            made = None
        if made is None:
            return None
        program, fn, kinds, ensures, wide, shapes = made
        seconds = max(1, int(options.get("seconds", self.SECONDS)))
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            self.write(d, text, lang, program)
            why = self.build(d, lang)
            if why:
                return {"status": "inconclusive", "reason": "the fuzz target could not be built: %s" % why}
            # with the two ends of a 64-bit type a clause such as `result == x + 1` can itself overflow;
            # then nothing is known, and the search is made once more without them
            for ends in ([True, False] if wide else [False]):
                self._ends = ends
                self.clear(d)
                try:
                    got = self.campaign(d, ends, seconds, options, fn, kinds, ensures, wide, shapes)
                except OSError as e:
                    got = {"status": "inconclusive", "reason": "%s could not be run: %s" % (self.title, e)}
                if got["status"] != "inconclusive" or not re.search(
                        r"evaluating a clause|before the function was called", got["reason"]):
                    break
        return got

    def conclude(self, d, ensures, wide, seconds):
        """The positive result, after the tool itself said that it found nothing."""
        t = self.table(d, len(ensures))
        stuck = lambda why: {"status": "inconclusive", "reason": why}
        if not t["executions"]:
            return stuck("%s did not run the function" % self.title)
        if t["stops"] or t["lost"]:
            return stuck("%s reported no failure, but the function %s in at least one run: nothing is concluded" % (
                self.title, "broke a clause" if t["stops"] else "ended the process"))
        if t["open"] and self._ended - t["since"] > 2:      # whole seconds: more than one has passed
            return stuck("the function was still running on one input when the time was up: nothing is concluded")
        if not t["ran"]:
            return stuck("none of %s's %d inputs satisfied the requires clauses" % (self.title, t["executions"]))
        never = [c for c, h in zip(ensures, t["held"]) if not h]
        if ensures and len(never) == len(ensures):
            return stuck("%s ran %d inputs that satisfy the requires clauses and the function did not stop, but no "
                         "ensures clause could be evaluated on any of them, so the contract was not tested"
                         % (self.title, t["ran"]))
        return {"status": "tested_no_violation", "ran": t["ran"], "executions": t["executions"], "reason": (
            "%s (%s, %d executions, at most %d seconds) ran the real function on %d inputs that satisfy the requires "
            "clauses, built with the address and undefined-behaviour sanitizers (%s); none failed and every clause "
            "that could be evaluated held%s. This is a test, not a proof" % (
                self.title, self.how, t["executions"], seconds, t["ran"], self.scope(wide),
                " (not evaluated on any input: %s)" % "; ".join(never) if never else ""))}

    def judge(self, kind, code, log, fn, kinds, ensures):
        """A stopped run, read by the libFuzzer adapter's rules."""
        if "hard rss limit exhausted" in log:
            kind = "oom"
        got = self.stopped(kind + "-", subprocess.CompletedProcess([], code, "", log), fn, kinds, ensures)
        say = lambda s: s.replace("libFuzzer", self.title)
        got["reason"] = say(got["reason"]) if "reason" in got else None
        if got["reason"] is None:
            del got["reason"]
        for f in got.get("failures", []):
            f["reason"] = say(f["reason"])
        return got

    def replay(self, d, path, kind, ends, fn, kinds, ensures):
        """The same binary runs the one saved input again and says what the arguments were."""
        self.clear(d)
        code, log = self.launch([os.path.join(d, "fuzz"), path], d, self.run_environment(d, ends, show=True),
                                self.PER_INPUT + 30)
        if code is None:
            kind, code = "timeout", 1
        return self.judge(kind, code, log, fn, kinds, ensures)


class AflPlusPlus(Shared):
    name, title = "aflpp", "AFL++"
    how = "coverage-guided with comparison logging, seed 1"
    trust = ("the function was run on inputs chosen by AFL++'s coverage-guided search, built with the address and "
             "undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not generated were "
             "not tested, so absence of a failure is not a proof")
    install = "brew install afl++, or a source build of github.com/AFLplusplus/AFLplusplus (make source-only)"
    SECONDS = 8

    def compiler(self):
        cxx = find_tool("afl-clang-fast++")
        return cxx if cxx and find_tool("afl-clang-fast") and find_tool("afl-fuzz") else None

    def detect(self):
        cxx = self.compiler()
        if not cxx:
            return None
        try:
            r = procs.call([find_tool("afl-fuzz"), "--version"], capture_output=True, text=True, timeout=20)
        except (OSError, subprocess.TimeoutExpired):
            return None
        m = re.search(r"afl-fuzz\D*(\d+\.\w+)", r.stdout + r.stderr)
        return "AFL++ %s" % m.group(1) if m and _version([cxx, "--version"]) else None

    def build_environment(self, d):
        return dict(super().build_environment(d), AFL_LLVM_CMPLOG="1", AFL_QUIET="1")

    def build(self, d, lang):
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all"]
        steps = [[find_tool("afl-clang-fast"), "-c"] + flags + ["-fsanitize=" + libfuzzer.SANITIZE, "unit.c", "-o", "unit.o"]
                 ] if lang == "c" else []
        steps.append([self.compiler(), "-std=c++17"] + flags + ["-fsanitize=fuzzer," + libfuzzer.SANITIZE, "fuzz.cpp"] + (
            ["unit.o"] if lang == "c" else []) + ["-o", "fuzz"])
        return self.compile(d, steps)

    def campaign(self, d, ends, seconds, options, fn, kinds, ensures, wide, shapes):
        start, out = os.path.join(d, "seeds"), os.path.join(d, "out")
        for x in (start, out):
            shutil.rmtree(x, ignore_errors=True)
        os.mkdir(start)
        for i, s in enumerate(self.seeds(shapes)):
            with open(os.path.join(start, "s%02d" % i), "wb") as fh:
                fh.write(s)
        # afl-fuzz wants starting inputs that do not stop: they are run first, without it
        code, log = self.launch([os.path.join(d, "fuzz")] + [os.path.join(start, x) for x in sorted(os.listdir(start))],
                                d, self.run_environment(d, ends, show=True), self.PER_INPUT * 4)
        if code != 0:
            return self.judge("timeout" if code is None else "crash", 1 if code is None else code, log, fn, kinds, ensures)
        env = dict(self.run_environment(d, ends), AFL_NO_UI="1", AFL_SKIP_CPUFREQ="1", AFL_NO_AFFINITY="1",
                   AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES="1", AFL_BENCH_UNTIL_CRASH="1", AFL_NO_COLOR="1")
        longest = max(16, min(self.BYTES, 8 + sum(self.need(k) for k in kinds)))
        argv = [find_tool("afl-fuzz"), "-i", start, "-o", out, "-s", "1", "-V", str(seconds), "-t", str(self.PER_INPUT * 1000),
                "-m", "none", "-G", str(max(longest, 80)), "-c", "0"]
        if "runs" in options:
            argv += ["-E", str(int(options["runs"]))]
        code, log = self.launch(argv + ["--", os.path.join(d, "fuzz")], d, env, seconds + 90)
        for kind, folder in (("crash", "crashes"), ("timeout", "hangs")):
            where = os.path.join(out, "default", folder)
            saved = sorted(x for x in os.listdir(where) if x.startswith("id")) if os.path.isdir(where) else []
            if saved:
                return self.replay(d, os.path.join(where, saved[0]), kind, ends, fn, kinds, ensures)
        try:
            with open(os.path.join(out, "default", "fuzzer_stats"), encoding="utf-8") as fh:
                stats = dict(re.findall(r"^(\w+)\s*: (.*)$", fh.read(), re.M))
        except OSError:
            stats = {}
        if code != 0 or stats.get("saved_crashes") != "0" or stats.get("saved_hangs") != "0" or not int(stats.get("execs_done", 0)):
            tail = [x for x in log.strip().split("\n") if "PROGRAM ABORT" in x or "SYSTEM ERROR" in x] or log.strip().split("\n")[-1:]
            return {"status": "inconclusive", "reason": "AFL++ stopped without a result (%s): %s" % (
                "time limit" if code is None else "exit %d" % code, re.sub(r"\x1b\[[\d;]*m", "", tail[0])[:160])}
        return self.conclude(d, ensures, wide, seconds)


BACKEND = AflPlusPlus()
