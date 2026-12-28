"""quickcheck (the Rust crate; the tool named `quickcheck` here is Haskell's): property-based testing of a
Rust function against its written contract.

The program is that of proptest.py, which describes it: the harness, the clauses, the refused files, the
counting, the extreme values and the confirmation of a failure are the Rust plug-in's. Only the inputs differ:
they are drawn through the crate's `Arbitrary` and `Gen` (mixed with small numbers and constants of the file),
run by `QuickCheck::quicktest`, and a failure is shrunk by the crate's own `shrink`.
"""
import os
import tempfile

from .. import backends, langtest
from . import proptest as common

TOOL = r"""
    #[derive(Clone, Debug)]
    struct ApGen(ApOwn);
    impl ::quickcheck::Arbitrary for ApGen {
        fn arbitrary(g: &mut ::quickcheck::Gen) -> Self { ApGen((%(values)s)) }
        fn shrink(&self) -> Box<dyn Iterator<Item = Self>> { Box::new(::quickcheck::Arbitrary::shrink(&self.0).map(ApGen)) }
    }
    fn ap_prop(v: ApGen) -> ::quickcheck::TestResult {
        if ap_enough() { return ::quickcheck::TestResult::passed(); }
        match ap_step(ap_store(v.0)) {
            3 => ::quickcheck::TestResult::failed(),
            1 => ::quickcheck::TestResult::passed(),
            _ => ::quickcheck::TestResult::discard(),
        }
    }
    fn ap_tool() -> ! {
        let got = ::quickcheck::QuickCheck::new().rng(::quickcheck::Gen::from_size_and_seed(13, %(seed)d)).tests(%(tries)d)
            .max_tests(%(most)d).quicktest(ap_prop as fn(ApGen) -> ::quickcheck::TestResult);
        match got {
            Ok(_) => ap_finish(false, "a call failed and quickcheck reports no failure"),
            Err(_) => ap_finish(true, "quickcheck reports a failure that no call showed"),
        }
    }
"""


def draw(t):
    return "<%s as ::quickcheck::Arbitrary>::arbitrary(g)" % t


def pick(n):
    # not `u8::arbitrary`, which prefers the limits of the type
    return "(*g.choose(&[%s]).unwrap_or(&0usize))" % ", ".join("%dusize" % k for k in range(n))


class QuickcheckRs(backends.Backend):
    name, langs, method, adapter = "quickcheck-rs", ("rust",), backends.TESTING, True
    executes_code = True
    trust = common.TRUST
    install = "the crate quickcheck from crates.io, compiled once by rust-testing/build.sh in $ANYPROOF_TOOLS"
    EXAMPLES, TRIES, SECONDS = 1000, 20000, 10

    def detect(self):
        return common.version(self.name)

    def check(self, text, lang, func, spec, options):
        if lang != "rust" or not common.folder(self.name):
            return None
        st = common.prepare(text, func, spec)
        if st is None:
            return None
        wanted, seconds = common.asked(options, "examples", self.EXAMPLES), common.asked(options, "seconds", self.SECONDS)
        tries = max(self.TRIES, wanted)
        try:
            source = common.program(st, text, TOOL % {
                "values": "".join("%s, " % common.expression(t, text, draw, pick) for t in st.trees),
                "seed": common.SEED, "tries": tries, "most": 50 * tries}, wanted, 50 * tries, seconds)
        except langtest.Unreadable:
            return None
        if source is None:
            return common.open_("the test program of the Rust plug-in does not have the form this adapter was written for")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            start, why = common.compiled(self.name, "quickcheck", source, work)
            if start is None:
                return common.open_(why)
            return common.judge(self.name, st, text, func, spec, start, work, common.environment(work, self.name),
                                seconds, wanted, common.HOW)


BACKEND = QuickcheckRs()
