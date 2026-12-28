"""cargo-fuzz: coverage-guided testing of a Rust function with libFuzzer.

The program is that of proptest.py, which describes it: the harness, the clauses, the refused files, the
counting, the extreme values and the confirmation of a failure are the Rust plug-in's. Only the inputs differ:
the program is a fuzz target (`fuzz_target!`) of a temporary cargo-fuzz project; libFuzzer mutates bytes and
keeps those that reach new code; the crate `arbitrary` makes the typed input from the bytes.

`cargo fuzz build` and `cargo fuzz run` are used as they are, offline, with the crates compiled beforehand (a
copy of $ANYPROOF_TOOLS/cargo-fuzz/target). `--sanitizer none`: a file with `unsafe` is refused, so an address
sanitizer has nothing to find, and the stable toolchain suffices. A failing input is made smaller with
`cargo fuzz tmin` for a few seconds.

The seed is fixed, but libFuzzer still does not try exactly the same inputs in every run.
"""
import os
import shutil
import tempfile

from .. import backends, langtest
from . import proptest as common

TOOL = r"""
    #[derive(Debug)]
    struct ApGen(ApOwn);
    impl<'a> ::libfuzzer_sys::arbitrary::Arbitrary<'a> for ApGen {
        fn arbitrary(g: &mut ::libfuzzer_sys::arbitrary::Unstructured<'a>) -> ::libfuzzer_sys::arbitrary::Result<Self> { Ok(ApGen((%(values)s))) }
    }
    fn ap_tool() -> ! { std::process::exit(6) }        // libFuzzer has its own main
    ::libfuzzer_sys::fuzz_target!(init: { ap_begin(); if ap_edge_run() { ap_run_edges() } }, |v: ApGen| {
        if ap_enough() { ap_end("") }
        if ap_step(ap_store(v.0)) == 3 { std::process::abort() }       // libFuzzer keeps the input
    });
"""


def draw(t):
    return "<%s as ::libfuzzer_sys::arbitrary::Arbitrary>::arbitrary(g)?" % t


def pick(n):
    return "((%s as usize) %% %d)" % (draw("u8" if n <= 256 else "u16"), n)


class CargoFuzz(backends.Backend):
    name, langs, method, adapter = "cargo-fuzz", ("rust",), backends.TESTING, True
    executes_code = True
    trust = "cargo-fuzz and libFuzzer for a limited time; " + common.TRUST
    install = ("cargo-fuzz and the crates libfuzzer-sys and arbitrary from crates.io, compiled once by rust-testing/build.sh in "
               "$ANYPROOF_TOOLS (needs a C++ compiler)")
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
                "values": "".join("%s, " % common.expression(t, text, draw, pick) for t in st.trees)}, wanted, 5 * wanted, seconds, None)
        except langtest.Unreadable:
            return None
        if source is None:
            return common.open_("the test program of the Rust plug-in does not have the form this adapter was written for")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            return self.run(st, text, func, spec, source, work, seconds, wanted)

    def run(self, st, text, func, spec, source, work, seconds, wanted):
        d = common.folder(self.name)
        fuzz = os.path.join(work, "fuzz")
        os.makedirs(os.path.join(fuzz, "fuzz_targets"))
        os.makedirs(os.path.join(work, ".cargo"))         # cargo reads it from the folder it is started in
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copy2(os.path.join(d, "project", name), os.path.join(fuzz, name))
        shutil.copytree(os.path.join(d, "target"), os.path.join(fuzz, "target"), symlinks=True)      # keeps the times cargo compares
        with open(os.path.join(work, ".cargo", "config.toml"), "w", encoding="utf-8") as fh:
            fh.write('[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "%s"\n'
                     '[net]\noffline = true\n' % os.path.join(d, "vendor"))
        # on the first line, so that every line of the file keeps its number
        with open(os.path.join(fuzz, "fuzz_targets", "unit.rs"), "w", encoding="utf-8") as fh:
            fh.write("#![no_main] " + source)
        env = common.environment(work, self.name)
        for k in [k for k in env if k.startswith("CARGO_") or k in ("RUSTC", "RUSTC_WRAPPER", "CUSTOM_LIBFUZZER_PATH")]:
            env.pop(k)
        env.update(CARGO_HOME=os.path.join(os.path.dirname(d), "rust-testing", "cargo"), CARGO_NET_OFFLINE="true",
                   CARGO_BUILD_JOBS="2", RUSTFLAGS="--cap-lints=allow", PATH=os.path.join(d, "bin") + os.pathsep + env["PATH"])
        to = ["--fuzz-dir", fuzz, "--target-dir", os.path.join(fuzz, "target"), "--sanitizer", "none"]
        r, why = common.run(["cargo", "fuzz", "build"] + to + ["unit"], 240, work, env)
        if r is None or r.returncode != 0:
            return common.open_("the cargo-fuzz test program could not be compiled: %s" % (why or common.last_words(r)))
        corpus, found = os.path.join(work, "corpus"), os.path.join(work, "found")
        os.mkdir(corpus), os.mkdir(found)
        limits = ["-timeout=0", "-rss_limit_mb=0", "-malloc_limit_mb=0", "-detect_leaks=0", "-max_len=256", "-artifact_prefix=%s/" % found]
        # the limits of the plug-in's harness: 4 GB, no core files, and its stack
        shell = ["sh", "-c", 'ulimit -c 0 2>/dev/null; ulimit -s %d 2>/dev/null; ulimit -v 4194304 2>/dev/null; exec "$0" "$@"'
                 % (common.plug.STACK_MB * 1024), "cargo", "fuzz"]
        start = shell + ["run"] + to + ["unit", corpus, "--", "-seed=%d" % common.SEED, "-max_total_time=%d" % (seconds + 10)] + limits

        def smaller():
            kept = [os.path.join(found, n) for n in sorted(os.listdir(found))]
            if len(kept) != 1:
                return None
            got, _, _, _ = common.one_run(shell + ["tmin"] + to + ["--runs", "20000", "unit", kept[0], "--", "-max_total_time=5"] + limits,
                                          work, env, 20, False)
            return got
        # `cargo fuzz run` reports 1 for every failure of the program it runs
        return common.judge(self.name, st, text, func, spec, start, work, env, seconds, wanted,
                            common.HOW + ", chosen by coverage for a limited time; another run can try other inputs", smaller)


BACKEND = CargoFuzz()
