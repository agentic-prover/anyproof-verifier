"""bolero with its libFuzzer engine: coverage-guided testing of a Rust function on typed inputs.

The program is that of proptest.py, which describes it: the harness, the clauses, the refused files, the
counting, the extreme values and the confirmation of a failure are the Rust plug-in's. Only the inputs differ:
bolero's `check!()` runs the property under libFuzzer (compiled into the crate), which mutates bytes and keeps
those that reach new code; bolero's `TypeGenerator` makes the typed input from the bytes, and bolero shrinks a
failure in the same process.

libFuzzer is the engine `cargo bolero test` uses by default. cargo-bolero itself is not needed: the file is
compiled with the coverage flags and `--cfg` names that cargo-bolero 0.13.5 passes (its src/libfuzzer.rs),
without a sanitizer, because a file with `unsafe` is refused.

The seed is fixed, but libFuzzer still does not try exactly the same inputs in every run.
"""
import os
import tempfile

from .. import backends, langtest
from . import proptest as common

FLAGS = ["--cfg", "fuzzing", "--cfg", "fuzzing_libfuzzer", "-Cpasses=sancov-module",
         "-Cllvm-args=-sanitizer-coverage-inline-8bit-counters", "-Cllvm-args=-sanitizer-coverage-level=4",
         "-Cllvm-args=-sanitizer-coverage-pc-table", "-Cllvm-args=-sanitizer-coverage-trace-compares"]
TOOL = r"""
    #[derive(Clone, Debug)]
    struct ApGen(ApOwn);
    impl ::bolero::generator::TypeGenerator for ApGen {
        fn generate<D: ::bolero::Driver>(g: &mut D) -> Option<Self> { Some(ApGen((%(values)s))) }
    }
    fn ap_tool() -> ! {
        ap_checked();
        ap_end("bolero did not start its engine")
    }
    fn ap_checked() {
        ::bolero::check!(name = "anyproof").with_type::<ApGen>().cloned().with_shrink_time(std::time::Duration::from_secs(5))
            .for_each(|v: ApGen| -> bool {
                if ap_enough() { if ap_failed() { return true; } ap_end("") }
                ap_step(ap_store(v.0)) != 3
            });
    }
"""


def draw(t):
    return "<%s as ::bolero::generator::TypeGenerator>::generate(g)?" % t


def pick(n):
    return "((%s as usize) %% %d)" % (draw("u8" if n <= 256 else "u16"), n)


class Bolero(backends.Backend):
    name, langs, method, adapter = "bolero", ("rust",), backends.TESTING, True
    executes_code = True
    trust = "bolero's libFuzzer engine for a limited time; " + common.TRUST
    install = "the crate bolero from crates.io, compiled once by rust-testing/build.sh in $ANYPROOF_TOOLS (needs a C++ compiler)"
    EXAMPLES, SECONDS = 100000, 8

    def detect(self):
        return common.version(self.name)

    def check(self, text, lang, func, spec, options):
        if lang != "rust" or not common.folder(self.name):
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
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            start, why = common.compiled(self.name, "bolero", source, work, FLAGS, {
                "CARGO_PKG_NAME": "anyproof", "CARGO_MANIFEST_DIR": work})
            if start is None:
                return common.open_(why)
            env = common.environment(work, self.name)
            for k in [k for k in env if k.startswith("BOLERO") or k.startswith("__BOLERO")]:
                env.pop(k)
            env["BOLERO_LIBFUZZER_ARGS"] = " ".join([
                "-seed=%d" % common.SEED, "-max_total_time=%d" % (seconds + 10), "-timeout=0", "-rss_limit_mb=0",
                "-malloc_limit_mb=0", "-detect_leaks=0", "-max_len=256", "-artifact_prefix=%s/" % work])
            return common.judge(self.name, st, text, func, spec, start, work, env, seconds, wanted,
                                common.HOW + ", chosen by coverage for a limited time; another run can try other inputs")


BACKEND = Bolero()
