"""RapidCheck: property-based testing of one C++ (or scalar C) function against its written contract.

The clauses, the rules for a declined input and the counters are those of the libFuzzer and AFL++ adapters.
Only the arguments come from somewhere else: from RapidCheck's typed generators, which also shrink an input
that breaks a clause. `Typed` holds what RapidCheck and FuzzTest share: the harness as a function of typed
arguments, and a note of the input that is running, so a run that the sanitizers stop can be reported.

This is testing, never a proof."""
import os
import re
import shutil

from . import aflpp, libfuzzer
from ..langplugins import cpp as plug

L = plug.LANGUAGE

# the input that is running, kept where the adapter reads it after the process has died; the first
# inputs hold both ends of every integer type
TYPED = r"""
static void ap_keep(const std::string& s) {
    char* at = (char*)ap_t + ap_text_at;
    if (s.size() < ap_table_size - ap_text_at - 1) memcpy(at, s.c_str(), s.size() + 1); else at[0] = 0; }
template <class T> struct ap_list : std::false_type {};
template <class T> struct ap_list<std::vector<T>> : std::true_type { using item = T; };
template <class T> T ap_end(int which) {
    if constexpr (std::is_same_v<T, bool>) return which % 2 != 0;
    else if constexpr (std::is_integral_v<T>) {
        const bool narrow = sizeof(T) > 4 && !ap_ends;
        const T low = narrow ? (T)INT32_MIN : std::numeric_limits<T>::min(), high = narrow ? (T)INT32_MAX : std::numeric_limits<T>::max();
        const T all[] = {(T)0, (T)1, (T)-1, low, high};
        return all[which % 5];
    } else if constexpr (std::is_floating_point_v<T>) {
        const T all[] = {(T)0, (T)1, (T)-1, (T)-1000.25, (T)1000.25};
        return all[which % 5];
    } else if constexpr (ap_list<T>::value) {
        T v; const int n[] = {0, 1, 2, 3, AP_LENGTH};
        for (int i = 0; i < n[which % 5]; i++) v.push_back(ap_end<typename ap_list<T>::item>(which + i));
        return v;
    } else {
        const T all[] = {T(), T("a"), T(" "), T("~~"), T(AP_STRING, 'z')};
        return all[which % 5];
    }
}
"""


class Typed(aflpp.Shared):
    def compiler(self):
        return shutil.which("clang++") if self.home() else None

    def home(self):
        raise NotImplementedError

    @staticmethod
    def places(name):
        user = os.path.expanduser("~")
        bases = [os.environ.get("ANYPROOF_TOOLS"), os.path.join(user, ".anyproof", "tools")]
        return [os.path.join(b, name) for b in bases if b]

    def adapt(self, tail, types, params):
        helpers = libfuzzer.HELPERS
        show = "static const bool ap_showing = false;\n"
        kept = helpers[helpers.index("template <class T> std::string ap_j(const std::vector<T>& v);"):]
        tail = aflpp.swap(tail, aflpp.TAKE_ENDS, aflpp.TAKE)
        tail = aflpp.swap(tail, helpers, show + kept + TYPED)
        a, b = tail.index(aflpp.MARK), tail.index("    ap_execs++;")
        tail = tail[:a] + "static int ap_one(%s) {\n" % ", ".join("%s %s" % x for x in zip(types, params)) + tail[b:]
        tail, n = re.subn(r'    if \(ap_showing\) fprintf\(stderr, "AP_INPUT \{%s\}\\n", (.*)\.c_str\(\)\);\n',
                          lambda m: '    ap_keep("{" + std::string(%s) + "}");\n' % m.group(1), tail)
        if n != 1:
            raise aflpp.Unfit("the shown input")
        return self.property(tail, types, params)

    @staticmethod
    def ends(types):
        """Arguments of the runs 0 to 24, which take every pair of end values for two parameters."""
        return ", ".join("ap_end<%s>(%s)" % (t, "ap_i" if i == 0 else "ap_i / 5 + ap_i * %d" % (i - 1))
                         for i, t in enumerate(types))

    def died(self, d, code, log, fn, kinds, ensures):
        """The process ended in the middle: the kept input is the one that ran."""
        t = self.table(d, len(ensures))
        told = "".join(x + "\n" for x in log.split("\n") if re.search(
            r"runtime error: |ERROR: AddressSanitizer|^AP_FAIL |^AP_THROWN |hard rss limit", x))
        if t["input"]:
            told = "AP_INPUT %s\n%s%s" % (t["input"], "AP_RETURNED\n" if t["back"] else "", told)
        return self.judge("timeout" if code is None else "crash", 1 if code is None else code, told, fn, kinds, ensures)


MAIN = r"""
#include <chrono>
#include <rapidcheck.h>
template <class T> rc::Gen<T> ap_gen() {
    if constexpr (std::is_same_v<T, bool>) return rc::gen::arbitrary<bool>();
    else if constexpr (std::is_integral_v<T>) {
        auto wide = rc::gen::cast<T>(rc::gen::resize(100, rc::gen::arbitrary<int32_t>()));
        auto small = rc::gen::cast<T>(rc::gen::inRange<int32_t>(-10, 11));
        auto sized = rc::gen::cast<T>(rc::gen::arbitrary<int32_t>());
        auto ends = rc::gen::map(rc::gen::inRange<int>(0, 5), [](int i) { return ap_end<T>(i); });
        return rc::gen::weightedOneOf<T>({{4, sized}, {3, small}, {2, wide}, {1, ends}});
    } else if constexpr (std::is_floating_point_v<T>)
        return rc::gen::oneOf(rc::gen::map(rc::gen::inRange<int>(-4000, 4001), [](int i) { return (T)(i / 4.0); }),
                              rc::gen::arbitrary<T>());
    else if constexpr (ap_list<T>::value)
        return rc::gen::mapcat(rc::gen::inRange<int>(0, AP_LENGTH + 1), [](int n) {
            return rc::gen::container<T>((size_t)n, ap_gen<typename ap_list<T>::item>()); });
    else
        return rc::gen::mapcat(rc::gen::inRange<int>(0, AP_STRING + 1), [](int n) {
            return rc::gen::container<T>((size_t)n, rc::gen::cast<char>(rc::gen::inRange<int>(32, 127))); });
}
int main(int, char** ap_args) {
    const auto ap_stop = std::chrono::steady_clock::now() + std::chrono::seconds(atoi(ap_args[1]));
    for (int ap_i = 0; ap_i < 25; ap_i++) {
        if (ap_one(@ENDS@) != 0) { fprintf(stderr, "AP_END 1\n"); return 1; }
    }
    const bool ap_good = rc::check("contract", [&] {
        if (std::chrono::steady_clock::now() > ap_stop) return;
@MAKE@
        const int ap_broken = ap_one(@ARGS@);
        RC_ASSERT(ap_broken == 0);
    });
    fprintf(stderr, "AP_END %d\n", ap_good ? 0 : 1);
    return ap_good ? 0 : 1;
}
"""


class RapidCheck(Typed):
    name, title = "rapidcheck", "RapidCheck"
    how = "property-based, seed 1"
    trust = ("the function was run on inputs made by RapidCheck's generators, built with the address and "
             "undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not generated were "
             "not tested, so absence of a failure is not a proof")
    install = ("a build of github.com/emil-e/rapidcheck (cmake, install) in $ANYPROOF_TOOLS/rapidcheck or "
               "~/.anyproof/tools/rapidcheck")
    RUNS, SECONDS = 100000, 5

    def home(self):
        for p in self.places("rapidcheck") + ["/opt/homebrew", "/usr/local", "/usr"]:
            if os.path.isfile(os.path.join(p, "include", "rapidcheck.h")) and os.path.isfile(
                    os.path.join(p, "lib", "librapidcheck.a")):
                return p
        return None

    def detect(self):
        if not self.compiler():
            return None
        try:                                 # RapidCheck has no releases; a source build notes its commit here
            with open(os.path.join(self.home(), "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"commit ([0-9a-f]{7,40})", fh.read())
        except OSError:
            m = None
        return "RapidCheck %s" % ("commit " + m.group(1)[:10] if m else "(it has no version number)")

    def property(self, tail, types, params):
        # a broken clause is a failed property, which RapidCheck shrinks; a sanitizer stop ends the process
        tail = aflpp.swap(tail, "abort(); }", "return 1; }", 2)
        make = "\n".join("        %s %s = *ap_gen<%s>();" % (t, p, t) for t, p in zip(types, params))
        return tail + MAIN.replace("@ENDS@", self.ends(types)).replace("@MAKE@", make).replace("@ARGS@", ", ".join(params))

    def build(self, d, lang):
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all", "-fsanitize=" + libfuzzer.SANITIZE]
        steps = [["clang", "-c"] + flags + ["unit.c", "-o", "unit.o"]] if lang == "c" else []
        home = self.home()
        steps.append([self.compiler(), "-std=c++17"] + flags + ["-I" + os.path.join(home, "include"), "fuzz.cpp"] + (
            ["unit.o"] if lang == "c" else []) + [os.path.join(home, "lib", "librapidcheck.a"), "-o", "fuzz"])
        return self.compile(d, steps)

    def campaign(self, d, ends, seconds, options, fn, kinds, ensures, wide, shapes):
        env = dict(self.run_environment(d, ends),
                   RC_PARAMS="seed=1 max_success=%d" % int(options.get("runs", self.RUNS)))
        code, log = self.launch([os.path.join(d, "fuzz"), str(seconds)], d, env, seconds + 20)
        end = re.findall(r"^AP_END (\d)\s*$", log, re.M)
        if code == 0 and end == ["0"] and re.search(r"^OK, passed \d+ tests", log, re.M):
            return self.conclude(d, ensures, wide, seconds)
        if code == 0:
            return {"status": "inconclusive", "reason": "the process ended before RapidCheck did: nothing is concluded"}
        return self.died(d, code, log, fn, kinds, ensures)


BACKEND = RapidCheck()
