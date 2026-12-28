"""FuzzTest (Google): coverage-guided, typed fuzzing of one C++ (or scalar C) function against its contract.

The harness of typed arguments and the note of the running input are those of the RapidCheck adapter; the
clauses are those of the libFuzzer adapter. FuzzTest's domains make the arguments and its own engine runs in
fuzzing mode for a few seconds.

This is testing, never a proof."""
import glob
import os
import re

from . import libfuzzer, rapidcheck

DOMAINS = r"""
#include "fuzztest/fuzztest.h"
#include "gtest/gtest.h"
template <class T> auto ap_domain() {
    if constexpr (std::is_same_v<T, bool>) return fuzztest::Arbitrary<bool>();
    else if constexpr (std::is_integral_v<T>) {
        if constexpr (sizeof(T) > 4)
            return fuzztest::OneOf(fuzztest::InRange<T>((T)INT32_MIN, (T)INT32_MAX), fuzztest::ElementOf<T>(
                {ap_end<T>(0), ap_end<T>(1), ap_end<T>(2), ap_end<T>(3), ap_end<T>(4)}));
        else return fuzztest::Arbitrary<T>();
    } else if constexpr (std::is_floating_point_v<T>) return fuzztest::Finite<T>();
    else if constexpr (ap_list<T>::value)
        return fuzztest::ContainerOf<T>(ap_domain<typename ap_list<T>::item>()).WithMaxSize(AP_LENGTH);
    else return fuzztest::StringOf(fuzztest::InRange<char>(32, 126)).WithMaxSize(AP_STRING);
}
static void Contract(@TAKES@) { ap_one(@ARGS@); }
FUZZ_TEST(AnyProof, Contract).WithDomains(@DOMAINS@);
TEST(AnyProofEnds, Contract) { for (int ap_i = 0; ap_i < 25; ap_i++) ap_one(@ENDS@); }
"""


class FuzzTest(rapidcheck.Typed):
    name, title = "fuzztest", "FuzzTest"
    how = "coverage-guided over typed domains"
    trust = ("the function was run on inputs chosen by FuzzTest's coverage-guided search over typed domains, built with "
             "the address and undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not "
             "generated were not tested, so absence of a failure is not a proof")
    install = ("a build of github.com/google/fuzztest with cmake -DFUZZTEST_FUZZING_MODE=ON and clang, as src/ and build/ "
               "in $ANYPROOF_TOOLS/fuzztest or ~/.anyproof/tools/fuzztest")
    SECONDS = 8

    def home(self):
        for p in self.places("fuzztest"):
            if os.path.isfile(os.path.join(p, "src", "fuzztest", "fuzztest.h")) and self.libraries(p):
                return p
        return None

    @staticmethod
    def libraries(p):
        got = sorted(glob.glob(os.path.join(p, "build", "**", "*.a"), recursive=True))
        names = {os.path.basename(x) for x in got}
        # the other libraries with a main() of their own are left out
        return [x for x in got if os.path.basename(x) not in ("libgtest_main.a", "libgmock_main.a") and "fuzzer_main" not in x
                ] if "libfuzztest_fuzztest_gtest_main.a" in names else []

    def detect(self):
        if not self.compiler():
            return None
        try:
            with open(os.path.join(self.home(), "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"fuzztest[^\n]*?(\d{4}-\d\d-\d\d)", fh.read())
        except OSError:
            m = None
        return "FuzzTest %s" % (m.group(1) if m else "(it does not tell its version)")

    def property(self, tail, types, params):
        if not params:
            return None                      # a fuzz test needs at least one argument
        return tail + DOMAINS.replace("@TAKES@", ", ".join("%s %s" % x for x in zip(types, params))).replace(
            "@ARGS@", ", ".join(params)).replace("@DOMAINS@", ", ".join("ap_domain<%s>()" % t for t in types)).replace(
            "@ENDS@", self.ends(types))

    def build(self, d, lang):
        home = self.home()
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all", "-fsanitize=" + libfuzzer.SANITIZE,
                 "-fsanitize-coverage=inline-8bit-counters,trace-cmp"]
        steps = [["clang", "-c"] + flags + ["unit.c", "-o", "unit.o"]] if lang == "c" else []
        deps = os.path.join(home, "build", "_deps")
        folders = [os.path.join(home, "src"), os.path.join(home, "build"), os.path.join(deps, "abseil-cpp-src"),
                   os.path.join(deps, "re2-src"), os.path.join(deps, "googletest-src", "googletest", "include"),
                   os.path.join(deps, "googletest-src", "googlemock", "include")]
        steps.append([self.compiler(), "-std=c++17"] + flags + ["-DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION",
                     "-DADDRESS_SANITIZER"] + ["-I" + x for x in folders] + ["fuzz.cpp"] + (["unit.o"] if lang == "c" else [])
                     + ["-Wl,--start-group"] + self.libraries(home) + ["-Wl,--end-group", "-lpthread", "-ldl", "-o", "fuzz"])
        return self.compile(d, steps)

    def campaign(self, d, ends, seconds, options, fn, kinds, ensures, wide, shapes):
        env, exe = self.run_environment(d, ends), os.path.join(d, "fuzz")
        # the 25 inputs with the end values, then the search
        for argv, sign, limit in (([exe, "--gtest_filter=AnyProofEnds.Contract"], r"\[  PASSED  \] 1 test", self.PER_INPUT * 2),
                                  ([exe, "--fuzz=AnyProof.Contract", "--fuzz_for=%ds" % seconds, "--corpus_database=" + d,
                                    "--time_limit_per_input=%ds" % self.PER_INPUT, "--rss_limit_mb=2048"],
                                   r"\[  PASSED  \] 1 test", seconds + 60)):
            code, log = self.launch(argv, d, env, limit)
            if code != 0 and re.search(r"time limit|Per-input timeout", log) and "AP_FAIL" not in log:
                code = None
            if code != 0:
                return self.died(d, code, log, fn, kinds, ensures)
            if not re.search(sign, log):
                return {"status": "inconclusive", "reason": "the process ended before FuzzTest did: nothing is concluded"}
        return self.conclude(d, ensures, wide, seconds)


BACKEND = FuzzTest()
