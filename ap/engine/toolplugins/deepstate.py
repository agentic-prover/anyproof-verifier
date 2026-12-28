"""DeepState: its random tester on one C++ (or scalar C) function against its written contract.

The clauses, the rules for a declined input and the counters are those of the libFuzzer and AFL++ adapters; the
function of typed arguments and the note of the running input are those of the RapidCheck adapter. The arguments
come from DeepState's own generators inside a DeepState TEST, run by DeepState's built-in fuzzer (`--fuzz`), which
draws at random and does not look at coverage. Its first 25 inputs hold both ends of every integer type.

This is testing, never a proof. A pass needs DeepState's own final count with no failed and no abandoned test,
and the same number of runs in the counters that the function's harness keeps."""
import os
import re

from . import aflpp, libfuzzer, rapidcheck

TEST = r"""
#include <deepstate/DeepState.hpp>
template <class T> T ap_draw() {
    if constexpr (std::is_same_v<T, bool>) return DeepState_Bool() != 0;
    else if constexpr (std::is_integral_v<T>) {
        const int how = DeepState_IntInRange(0, 9);
        if (how == 0) return ap_end<T>(DeepState_IntInRange(0, 4));
        if (how < 4) return (T)DeepState_IntInRange(-10, 10);
        if (how < 6) return (T)DeepState_IntInRange(-1000, 1000);
        return (T)(int32_t)DeepState_Int();
    } else if constexpr (std::is_floating_point_v<T>)
        return DeepState_Bool() ? (T)(DeepState_IntInRange(-4000, 4000) / 4.0) : std::is_same_v<T, float> ? (T)DeepState_Float() : (T)DeepState_Double();
    else if constexpr (ap_list<T>::value) {
        T v; const int n = DeepState_IntInRange(0, AP_LENGTH);
        for (int i = 0; i < n; i++) v.push_back(ap_draw<typename ap_list<T>::item>());
        return v;
    } else {
        T s; const int n = DeepState_IntInRange(0, AP_STRING);
        for (int i = 0; i < n; i++) s += (char)(32 + DeepState_UChar() % 95);
        return s;
    }
}
TEST(AnyProof, Contract) {
    static int ap_i = 0;
    if (ap_i < 25) { ap_one(@ENDS@); ap_i++; return; }
@MAKE@
    ap_one(@ARGS@);
}
"""


class DeepState(rapidcheck.Typed):
    name, title = "deepstate", "DeepState"
    how = "random, seed 1"
    trust = ("the function was run on inputs drawn at random by DeepState's own tester, built with the address and "
             "undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not generated were "
             "not tested, so absence of a failure is not a proof")
    install = ("a build of github.com/trailofbits/deepstate at a pinned commit (cmake; make deepstate), as src/ and build/ "
               "in $ANYPROOF_TOOLS/deepstate or ~/.anyproof/tools/deepstate")
    SECONDS = 5

    def home(self):
        for p in self.places("deepstate"):
            if os.path.isfile(os.path.join(p, "src", "src", "include", "deepstate", "DeepState.hpp")) and os.path.isfile(
                    os.path.join(p, "build", "libdeepstate.a")):
                return p
        return None

    def detect(self):
        if not self.compiler():
            return None
        try:                                 # DeepState has no releases; a source build notes its commit here
            with open(os.path.join(self.home(), "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"commit ([0-9a-f]{7,40})", fh.read())
        except OSError:
            m = None
        return "DeepState %s" % ("commit " + m.group(1)[:10] if m else "(it has no version number)")

    def property(self, tail, types, params):
        # libdeepstate replaces fprintf (by its own log) and abort (by a jump back into its tester) for the whole program
        tail = aflpp.swap(tail, "abort(); }", "_exit(97); }", 2).replace("fprintf(stderr, ", "dprintf(2, ")
        make = "\n".join("    %s %s = ap_draw<%s>();" % (t, p, t) for t, p in zip(types, params))
        return tail + TEST.replace("@ENDS@", self.ends(types)).replace("@MAKE@", make).replace("@ARGS@", ", ".join(params))

    def build(self, d, lang):
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all", "-fsanitize=" + libfuzzer.SANITIZE]
        steps = [["clang", "-c"] + flags + ["unit.c", "-o", "unit.o"]] if lang == "c" else []
        home = self.home()
        steps.append([self.compiler(), "-std=c++17"] + flags + ["-I" + os.path.join(home, "src", "src", "include"), "fuzz.cpp"] + (
            ["unit.o"] if lang == "c" else []) + [os.path.join(home, "build", "libdeepstate.a"), "-o", "fuzz"])
        return self.compile(d, steps)

    def campaign(self, d, ends, seconds, options, fn, kinds, ensures, wide, shapes):
        seconds += 1            # DeepState compares whole clock seconds: its first one may be almost over when it starts
        code, log = self.launch([os.path.join(d, "fuzz"), "--fuzz", "--seed", "1", "--timeout", str(seconds), "--exit_on_fail",
                                 "--input_which_test", "AnyProof_Contract"], d, self.run_environment(d, ends),
                                seconds + self.PER_INPUT + 10)
        if code != 0:
            return self.died(d, code, log, fn, kinds, ensures)
        done = re.findall(r"Done fuzzing! Ran (\d+) tests \(.*?\) with (\d+) failed/(\d+) passed/(\d+) abandoned tests", log)
        if len(done) != 1:
            return {"status": "inconclusive", "reason": "the process ended before DeepState did: nothing is concluded"}
        ran, failed, passed, abandoned = map(int, done[0])
        seen = self.table(d, len(ensures))["executions"]
        if failed or abandoned or passed != ran or ran != seen:
            return {"status": "inconclusive", "reason": "DeepState counted %d tests, %d failed and %d abandoned, and the function's "
                    "harness counted %d runs: nothing is concluded" % (ran, failed, abandoned, seen)}
        return self.conclude(d, ensures, wide, seconds)


BACKEND = DeepState()
