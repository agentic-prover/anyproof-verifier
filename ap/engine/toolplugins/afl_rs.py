"""afl.rs: coverage-guided testing of a Rust function with AFL++.

The program is that of proptest.py, which describes it: the harness, the clauses, the refused files, the
counting, the extreme values and the confirmation of a failure are the Rust plug-in's. Only the inputs differ:
the program uses the macro `afl::fuzz_nohook!` of the crate afl; afl-fuzz mutates bytes and keeps those that
reach new code; the crate `arbitrary` makes the typed input from the bytes.

cargo-afl itself is not needed: the file is compiled with the coverage flags that cargo-afl 0.19.2 passes
without its plug-ins (its src/main.rs) and linked with the runtime of the AFL++ in $ANYPROOF_TOOLS/aflpp;
afl-fuzz gets `-c 0` as from cargo-afl, which makes it use the values that the function compares.

afl-fuzz runs the function in processes it forks and ends as it likes, so the counters cannot be written at the
end: they are written every few inputs, to one file for each process, and the largest count is reported. The
number of inputs in the answer is therefore never too high. The seed is fixed, but afl-fuzz still does not try
exactly the same inputs in every run.
"""
import os
import random
import re
import tempfile

from .. import backends, langtest
from . import proptest as common

# the coverage flags of cargo-afl 0.19.2 (run_cargo in src/main.rs), and its `--cfg`
FLAGS = ["--cfg", "fuzzing", "-Ccodegen-units=1", "-Cpasses=sancov-module", "-Cllvm-args=-sanitizer-coverage-level=3",
         "-Cllvm-args=-sanitizer-coverage-trace-pc-guard", "-Cllvm-args=-sanitizer-coverage-prune-blocks=0",
         "-Cllvm-args=-sanitizer-coverage-trace-compares"]
USED = re.compile(r"\b(?:afl|arbitrary)\s*::|\buse\s+(?:::)?\s*(?:afl|arbitrary)\b")

TOOL = r"""
    #[derive(Debug)]
    struct ApGen(ApOwn);
    impl<'a> ::arbitrary::Arbitrary<'a> for ApGen {
        fn arbitrary(g: &mut ::arbitrary::Unstructured<'a>) -> ::arbitrary::Result<Self> { Ok(ApGen((%(values)s))) }
    }
    thread_local! { static AP_BEAT: std::cell::Cell<(u64, u64)> = std::cell::Cell::new((0, 0)); }
    /// The counters of this process, in a file of its own; the last whole one stays when the process is ended.
    fn ap_beat() {
        let base = ap_env("ANYPROOF_RESULT");
        let own = format!("{}.{}", base, std::process::id());
        std::env::set_var("ANYPROOF_RESULT", format!("{}.part", own));
        AP_ST.with(|s| if let Some(s) = s.borrow().as_ref() { ap_write(s, "") });
        let _ = std::fs::rename(format!("{}.part", own), own);
        std::env::set_var("ANYPROOF_RESULT", base);
    }
    fn ap_due(last: bool) {
        let (tried, at) = AP_ST.with(|s| s.borrow().as_ref().map_or((0, 0), |s| (s.tried, s.begun.elapsed().as_millis() as u64)));
        let (then, when) = AP_BEAT.with(|b| b.get());
        if tried != then && (last || tried < 20 || tried >= then + 200 || at >= when + 100) { ap_beat(); AP_BEAT.with(|b| b.set((tried, at))); }
    }
    fn ap_tool() -> ! {
        ::afl::fuzz_nohook!(|v: ApGen| {
            if ap_enough() { ap_due(true); }
            else {
                if ap_step(ap_store(v.0)) == 3 { std::process::abort(); }       // afl-fuzz keeps the input
                ap_due(false);
            }
        });
        ap_end("")
    }
"""

# The argument is what to do. The binary alone, given an input on stdin, runs that one input, with the
# plug-in's own watch on a call that does not return.
SCRIPT = r"""
ulimit -c 0 2>/dev/null; ulimit -s %(stack)d 2>/dev/null; ulimit -v 4194304 2>/dev/null
cd "%(work)s" || exit 9
alone() { rm -f "$ANYPROOF_RESULT"; exec ./unit < "$1"; }
if [ "$ANYPROOF_RUN" = edges ]; then exec ./unit < /dev/null; fi
if [ "$1" = tmin ]; then
    for c in out/default/crashes/id*; do [ -f "$c" ] || exit 9; break; done
    %(tmin)s -i "$c" -o small -t %(each)d -m none -- ./unit > tmin.log 2>&1
    [ -s small ] && alone small
    exit 9
fi
for s in seeds/*; do ./unit < "$s" > /dev/null 2> seed.log || alone "$s"; done
rm -f "$ANYPROOF_RESULT"
%(fuzz)s -i seeds -o out -s %(seed)d -V %(seconds)d -t %(each)d -m none -G 256 -c 0 -- ./unit > fuzz.log 2>&1
code=$?
[ -f "$ANYPROOF_RESULT" ] && exit 0
for c in out/default/crashes/id* out/default/hangs/id*; do
    if [ -f "$c" ]; then ./unit < "$c" > /dev/null; one=$?; [ $one -ne 0 ] && exit $one; [ -f "$ANYPROOF_RESULT" ] && grep -q '"failure"' "$ANYPROOF_RESULT" && exit 0
        rm -f "$ANYPROOF_RESULT"; echo "error: an input that stopped the function under afl-fuzz did not stop it alone" >&2; exit 8; fi
done
if [ $code -ne 0 ] || ! grep -Eq '^execs_done +: [1-9]' out/default/fuzzer_stats || ! grep -Eq '^saved_crashes +: 0$' out/default/fuzzer_stats \
        || ! grep -Eq '^saved_hangs +: 0$' out/default/fuzzer_stats || ! grep -Eq '^total_tmout +: 0$' out/default/fuzzer_stats; then
    echo "error: afl-fuzz did not complete (exit status $code): $(grep -aE 'ABORT|ERROR|Location' fuzz.log | head -3 | tr '\n' ' ')" >&2; exit 8
fi
most=-1
for f in "$ANYPROOF_RESULT".*; do
    case "$f" in *.part) continue;; esac
    n=$(sed -n 's/.*"full": \([0-9]*\).*/\1/p' "$f" 2>/dev/null)
    if [ "${n:--1}" -gt "$most" ]; then most=$n; cp "$f" "$ANYPROOF_RESULT"; fi
done
exit 0
"""


def draw(t):
    return "<%s as ::arbitrary::Arbitrary>::arbitrary(g)?" % t


def pick(n):
    return "((%s as usize) %% %d)" % (draw("u8" if n <= 256 else "u16"), n)


def aflpp():
    """(afl-fuzz, afl-tmin, the runtime object) of one AFL++ installation, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        got = [os.path.join(base, "aflpp", *p) for p in (("bin", "afl-fuzz"), ("bin", "afl-tmin"), ("lib", "afl", "afl-compiler-rt.o"))] if base else []
        if got and all(os.path.isfile(p) for p in got):
            return got
    return None


class AflRs(backends.Backend):
    name, langs, method, adapter = "afl.rs", ("rust",), backends.TESTING, True
    executes_code = True
    trust = "afl.rs and AFL++ for a limited time; " + common.TRUST
    install = ("the crates afl and arbitrary from crates.io, compiled once in $ANYPROOF_TOOLS/afl-rs by the toolchain of rust-testing, and AFL++ in "
               "$ANYPROOF_TOOLS/aflpp")
    EXAMPLES, SECONDS = 100000, 8

    def detect(self):
        return common.version("afl-rs") if aflpp() else None

    def check(self, text, lang, func, spec, options):
        if lang != "rust" or not common.folder("afl-rs") or not aflpp() or USED.search(text):
            return None
        st = common.prepare(text, func, spec)
        if st is None:
            return None
        wanted, seconds = common.asked(options, "examples", self.EXAMPLES), common.asked(options, "seconds", self.SECONDS)
        try:
            source = common.program(st, text, TOOL % {
                "values": "".join("%s, " % common.expression(t, text, draw, pick) for t in st.trees)}, wanted, 5 * wanted, seconds)
        except langtest.Unreadable:
            return None
        if source is None:
            return common.open_("the test program of the Rust plug-in does not have the form this adapter was written for")
        fuzz, tmin, runtime = aflpp()
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            deps = os.path.join(common.folder("afl-rs"), "target", "release", "deps")
            typed = [os.path.join(deps, n) for n in sorted(os.listdir(deps)) if re.match(r"libarbitrary-\w+\.rlib$", n)]
            if len(typed) != 1:
                return common.open_("%d compiled copies of the crate arbitrary were found" % len(typed))
            start, why = common.compiled("afl-rs", "afl", source, work, FLAGS + ["--extern", "arbitrary=" + typed[0], "-Clink-arg=" + runtime])
            if start is None:
                return common.open_(why)
            os.mkdir(os.path.join(work, "seeds"))
            rng = random.Random(common.SEED)
            for i, body in enumerate([bytes(64), b"\xff" * 64, bytes(range(1, 129))] + [bytes(rng.randrange(256) for _ in range(n)) for n in (32, 128, 128, 256)]):
                with open(os.path.join(work, "seeds", "s%d" % i), "wb") as fh:
                    fh.write(body)
            script = os.path.join(work, "run.sh")
            with open(script, "w", encoding="utf-8") as fh:
                fh.write(SCRIPT % {"work": work, "stack": common.plug.STACK_MB * 1024, "each": common.EACH * 1000, "fuzz": '"%s"' % fuzz, "tmin": '"%s"' % tmin,
                                   "seed": common.SEED, "seconds": seconds + 1})
            env = common.environment(work, "afl-rs")
            for k in [k for k in env if k.startswith("AFL")]:
                env.pop(k)
            env.update(AFL_NO_UI="1", AFL_SKIP_CPUFREQ="1", AFL_NO_AFFINITY="1", AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES="1",
                       AFL_BENCH_UNTIL_CRASH="1", HOME=work, TMPDIR=work)

            def smaller():
                return common.one_run(["timeout", "-k", "1", "20", "sh", script, "tmin"], work, env, 30, False)[0]
            return common.judge(self.name, st, text, func, spec, ["sh", script], work, env, seconds, wanted,
                                common.HOW + ", chosen by coverage for a limited time; another run can try other inputs", smaller)


BACKEND = AflRs()
