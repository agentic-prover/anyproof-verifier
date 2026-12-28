"""hedgehog for R: property-based testing with integrated shrinking. A test, never a proof.

The program that is run is the one of the R language plug-in (langplugins/r.py) with one thing exchanged:
where the plug-in's program goes through a table of inputs, this one takes them from hedgehog. Reading the
file, refusing what it may not use, the environment the function runs in, the call, telling a failure from
`stop()` of the file's own, and writing values down exactly are the plug-in's own text.

Who decides. No clause is evaluated by R (its integers have 32 bits, and larger numbers become doubles
without a word). R writes an input; this process answers whether it satisfies `requires`; R calls the real
function and writes what it did; the plug-in's `judge` evaluates every `ensures` clause with exact numbers.
hedgehog is told the answer and shrinks by it. The two talk over pipes the tested function cannot reach.

Integers and doubles. A parameter declared `integer` receives R integers (5L), one declared `numeric` or
`double` receives doubles: whole ones as often as fractional ones, and those around 2^53. A result declared
`integer` may be a double that is whole, as in the plug-in.

Large numbers. When a call does not return in EACH seconds or runs out of memory, the run is made again with
numbers between -100 and 100 only, and the result says so and names the input.

What is counted, and how a failure is run again alone before it is reported, is written in jqwik.py and
qcheck.py. `Tester` is also used by quickcheck_r.py.
"""
import ast
import json
import os
import re
import sys
import tempfile

from .. import backends, langtest
from ..langplugins import r as plug
from . import jqwik as shared, qcheck

# after the plug-in's text up to its loop over the cases
DRIVE = r"""
if (!is.null(ap_why <- tryCatch({ .libPaths(c(ap_args[6], .libPaths())); loadNamespace("@PACKAGE@"); NULL },
    error = function(e) conditionMessage(e)))) ap_stop("the package could not be loaded: ", ap_why)
ap_in <- file(ap_args[5], open = "rb", raw = TRUE)
ap_hear <- function() { a <- readLines(ap_in, n = 1L); if (length(a)) a else quit(save = "no", status = 9) }
ap_over <- FALSE
ap_law <- function(...) {
  args <- unname(list(...))
  if (ap_over) return(testthat::expect(TRUE, ""))
  ap_out("?[", ap_join(vapply(args, ap_enc, "")), "]")
  a <- ap_hear()
  if (a == "stop") { ap_over <<- TRUE; return(testthat::expect(TRUE, "")) }
  if (a == "no") return(hedgehog::discard())
  if (a != "yes") quit(save = "no", status = 9)
  got <- ap_call(args)
  start <- paste0('{"i":0,"in":[', ap_join(vapply(args, ap_enc, "")), '],"st":"', got$st, '"')
  if (got$st == "ok") ap_out(start, ',"r":', ap_enc(got$v), ',"warn":"', ap_hex(got$warn), '"}')
  else ap_out(start, ',"msg":"', ap_hex(substr(got$msg, 1L, 400L)), '"}')
  ap_out("!")
  a <- ap_hear()
  if (a == "skip") return(hedgehog::discard())
  if (!(a %in% c("held", "failed"))) quit(save = "no", status = 9)
  testthat::expect(a == "held", "the contract does not hold")
}
ap_const <- c(@INTS@)
ap_words <- c(@WORDS@)
ap_chars <- c("a", "b", "0", " ", "9", "A", "Z", "z", "-", ".", "\n", "\U{E9}", "\U{20AC}")
ap_small <- @SMALL@
ap_near <- c(0L, rbind(1:10, -(1:10)))
if (ap_small) ap_const <- ap_const[abs(ap_const) <= 100L]
if (!length(ap_const)) ap_const <- 0L
ap_first <- function(x) x[order(nchar(x))]
@GENERATORS@
ap_out("ready")
set.seed(@SEED@, "Mersenne-Twister", "Inversion", "Rejection")
ap_said <- tryCatch({ @RUN@; "nothing" }, expectation_success = function(e) "passed",
  expectation_failure = function(e) if (identical(conditionMessage(e), "discard limit reached")) "passed" else "failed",
  error = function(e) paste("error", paste(conditionMessage(e), collapse = " ")))
ap_out("=", gsub("[\r\n]+", " ", ap_said))
"""

GENERATORS = r"""
ap_pick <- function(xs) hedgehog::gen.element(xs)
ap_wide <- function(top) hedgehog::gen.shrink(hedgehog::shrink.towards(0), hedgehog::gen.impure(function(size) trunc(stats::runif(1L, -top, top))))
g_int <- if (ap_small) hedgehog::gen.choice(ap_pick(ap_near), ap_pick(ap_const), hedgehog::gen.with(ap_wide(101), as.integer)) else
  hedgehog::gen.choice(ap_pick(ap_near), ap_pick(ap_const), hedgehog::gen.with(ap_wide(2147483647), as.integer),
    ap_pick(c(.Machine$integer.max, -.Machine$integer.max, .Machine$integer.max - 1L, 1L - .Machine$integer.max)), prob = c(5, 2, 2, 1))
g_bool <- ap_pick(c(FALSE, TRUE))
g_float <- if (ap_small) hedgehog::gen.choice(hedgehog::gen.with(g_int, as.double), hedgehog::gen.with(ap_wide(801), function(x) x / 8)) else
  hedgehog::gen.choice(hedgehog::gen.with(g_int, as.double), hedgehog::gen.with(ap_wide(8001), function(x) x / 8),
    ap_pick(c(0.1, -0.1, 1e-3, 2^53, 2^53 + 2, -2^53, 1e300, -1e300, .Machine$double.xmax, -.Machine$double.xmax, 5e-324)),
    hedgehog::gen.with(hedgehog::gen.unif(-1000, 1000), function(e) sign(e) * 2^(abs(e))), prob = c(5, 4, 1, 1))
ap_list <- function(g, to, make) hedgehog::gen.with(hedgehog::gen.list(g, from = 0L, to = to), make)
g_str <- hedgehog::gen.choice(ap_list(ap_pick(ap_chars), 6L, function(xs) paste(unlist(xs), collapse = "")), ap_pick(ap_words), prob = c(6, 1))
ap_vec <- function(g, none) ap_list(g, 12L, function(xs) if (length(xs)) unlist(xs) else none)
g_vec <- function(g, none) hedgehog::gen.choice(ap_vec(g, none), hedgehog::gen.with(ap_vec(g, none), sort), prob = c(3, 1))
g_list <- function(g) ap_list(g, 6L, function(xs) if (length(xs)) xs else list())
"""


def folder(package):
    """The R library that holds the package, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        d = os.path.join(base, "hedgehog-r", "lib") if base else ""
        if d and all(os.path.isfile(os.path.join(d, p, "DESCRIPTION")) for p in (package, "hedgehog", "testthat")):
            return d
    return None


def constants(text):
    """As jqwik.constants; in R an integer is written 5L."""
    return shared.constants(re.sub(r"(?<![\w.])(\d+)L\b", r"\1 ", text), *plug.LANGUAGE.int_range)


def generator(kind):
    if not kind.startswith("list:"):
        return "g_" + kind
    if kind.startswith("list:list:"):
        return "g_list(%s)" % generator(kind[5:])
    return "g_vec(g_%s, %s(0))" % (kind[5:], plug.kind_word(kind[5:]))


def limit():
    """As the plug-in limits its R process."""
    import resource
    room = plug.stack_room()
    for what, much in ((resource.RLIMIT_AS, (4 << 30, 4 << 30)), (resource.RLIMIT_STACK, (room, resource.getrlimit(resource.RLIMIT_STACK)[1])),
                       (resource.RLIMIT_CORE, (0, 0)), (resource.RLIMIT_FSIZE, (0, 0))):
        try:
            resource.setrlimit(what, much)
        except (ValueError, OSError):
            pass


STORED = {"int": "int", "float": "dbl", "bool": "lgl", "str": "str"}


def exactly(e, kind):
    """Whether an encoded argument has the storage type the kind stands for."""
    if kind.startswith("list:list:"):
        return e["t"] == "list" and all(exactly(x, kind[5:]) for x in e["v"])
    scalar = kind[5:] if kind.startswith("list:") else kind
    return e["t"] == STORED[scalar] and (scalar != kind or len(e["v"]) == 1)


class Tester(backends.Backend):
    """An adapter for a test package of R. `GENERATORS` defines g_int, ... and `run` gives the call."""
    TOOL = PACKAGE = GENERATORS = ""
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 500, 30, 10, 10, 20261227

    def detect(self):
        d, rscript = folder(self.PACKAGE), backends.find_tool("Rscript")
        if not d or not rscript:
            return None
        with open(os.path.join(d, self.PACKAGE, "DESCRIPTION"), encoding="utf-8", errors="replace") as fh:
            m = re.search(r"^Version:\s*(\S+)", fh.read(), re.M)
        r = re.search(r"\d+\.\d+\.\d+", backends._version([rscript, "--version"]) or "")
        return "%s %s with R %s" % (self.TOOL, m.group(1) if m else "of unknown version", r.group(0) if r else "of unknown version")

    def run(self, kinds, wanted):
        """The R call that runs the property."""
        raise NotImplementedError

    def program(self, text, st, wanted, small):
        """(description of the run for the plug-in, the R program) or None when the plug-in has another form."""
        meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
        whole, loop, out = meta["program"], "\nap_only <- ", 'ap_out <- function(...) base::cat(..., "\\n", sep = "")\n'
        if whole.count(loop) != 1 or whole.count(out) != 1:
            return None
        drive = DRIVE
        for old, new in (("@PACKAGE@", self.PACKAGE), ("@GENERATORS@", self.GENERATORS), ("@SMALL@", "TRUE" if small else "FALSE"),
                         ("@INTS@", ", ".join("%dL" % v for v in constants(text))),
                         ("@WORDS@", ", ".join(plug.r_string(w) for w in shared.words(text))), ("@SEED@", str(self.SEED)),
                         ("@RUN@", self.run(st.kinds, wanted))):
            drive = drive.replace(old, new)
        own = 'ap_log <- file(ap_args[4], open = "wb", raw = TRUE)\nap_out <- function(...) { base::cat(..., "\\n", sep = "", file = ap_log); flush(ap_log) }\n'
        return meta, whole[:whole.index(loop) + 1].replace(out, own) + drive

    def once(self, text, st, made, wanted, seconds, requires, ensures):
        """One run: (counters, what went wrong or None, exit code, what R said)."""
        meta, program = made

        def values(row):
            return [plug.value(e, k) for e, k in zip(row, st.kinds)]

        def admit(row):
            try:
                if len(row) != len(st.kinds) or not all(exactly(e, k) for e, k in zip(row, st.kinds)):
                    raise RuntimeError("the generator made a value of another type: %s" % json.dumps(row)[:200])
                case = dict(zip(st.params, values(row)))
                return all([plug.truth(plug.evaluate(t, {"now": case, "old": case})) for t in requires])
            except (plug.NoValue, RecursionError):
                return False            # as in the plug-in: a clause without a value admits nothing

        def decide(row, rows):
            if len(rows) != 1:
                return "stop", "the lines written around a call are not understood"
            kind, *said = plug.judge(rows[0], dict(meta, cases={"0": values(row)}), ensures)
            if kind == "fail":
                return "err", said[1], None if said[0] < 0 else said[0]
            return (kind, said[0]) if said else (kind, "")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            for name, body in (("source.R", text), ("program.R", program)):
                with open(os.path.join(work, name), "w", encoding="utf-8", newline="") as fh:
                    fh.write(body)
            nesting = max(5000, min(60000, plug.stack_room() // 8192))
            talk = qcheck.Pipes([backends.find_tool("Rscript"), "--vanilla", "--max-ppsize=500000", os.path.join(work, "program.R"),
                                 os.path.join(work, "source.R"), "-1", str(nesting), "@LOG@", "@IN@", folder(self.PACKAGE)],
                                work, dict(st.lang.environment(work), R_ENABLE_JIT="0"), limit)
            got, trouble = {}, "nothing was run"
            try:
                first = talk.line(60)
                if first == "ready":
                    got, trouble = qcheck.converse(self.TOOL, talk, len(ensures), wanted, seconds, self.EACH, self.SHRINK_SECONDS, admit, decide)
                elif first and first.startswith('{"stop":'):
                    trouble = "refused: " + bytes.fromhex(json.loads(first)["stop"]).decode("utf-8", "replace")
                elif first == "":
                    got, trouble = {"running": None}, "ended"
                else:
                    trouble = "R gave no sign for 60 seconds" if first is None else "a first line that is not understood"
            except RuntimeError as e:
                trouble = str(e)
            finally:
                code, said = talk.close()
        return got, trouble, code, said

    def check(self, text, lang, func, spec, options):
        if lang != "r" or not self.detect():
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        requires, ensures = [[ast.parse(c, mode="eval").body for c in cs] for cs in (st.requires, st.ensures)]
        how, late = self.HOW, ""
        for small in (False, True):
            try:
                made = self.program(text, st, wanted, small)
            except (langtest.Unreadable, ValueError):
                return None
            if made is None:
                return shared.open_("the test program of the R plug-in does not have the form the %s adapter was written for" % self.TOOL)
            got, trouble, code, said = self.once(text, st, made, wanted, seconds, requires, ensures)
            too_much = trouble == "hung" or trouble and re.search("ran out of memory|could not be attributed", trouble)
            if small or not too_much:
                break
            late = "A call with %s %s, so the run was made again with numbers between -100 and 100 only" % (
                self.shown(st, got["running"]), "did not return in %d seconds" % self.EACH if trouble == "hung" else "met a limit (%s)" % trouble)
        if trouble and trouble.startswith("refused: "):
            return shared.open_("%s was not run: %s" % (self.TOOL, trouble[9:]))
        if trouble == "hung":
            return shared.hung(self.TOOL, dict(got, hung=self.shown(st, got["running"])), self.EACH)

        def decode(row):
            return [plug.value(e, k) for e, k in zip(row, st.kinds)]
        return qcheck.finish(self.TOOL, st, text, func, spec, got, trouble, code, said, wanted, seconds, self.EACH,
                             how + (". " + late if late else ""), decode)

    @staticmethod
    def shown(st, row):
        return ", ".join("%s = %s" % (p, plug.show(e)) for p, e in zip(st.params, row or []))[:200]


class HedgehogR(Tester):
    name, langs, method, adapter = "hedgehog-r", ("r",), backends.TESTING, True
    executes_code = True
    TOOL, PACKAGE, GENERATORS = "hedgehog", "hedgehog", GENERATORS
    trust = ("generated inputs only: hedgehog generators for the declared parameter types (finite numbers, no NA, strings of at "
             "most 6 characters, vectors and lists of at most 12 elements), constants written in the file and the limits of R's "
             "integers, the requires clauses used as a filter, the clauses evaluated with exact numbers on what the real "
             "function did; a passing run says nothing about other inputs")
    install = 'install.packages("hedgehog", lib = "$ANYPROOF_TOOLS/hedgehog-r/lib") from CRAN; needs R'
    HOW = "Numbers were finite and never NA, strings at most 6 characters or constants of the file, vectors and lists at most 12 elements"

    def run(self, kinds, wanted):
        return "hedgehog::forall(list(%s), ap_law, tests = %d, discard.limit = %d, shrink.limit = 200, curry = TRUE)" % (
            ", ".join(generator(k) for k in kinds), 4 * wanted, 20 * wanted)


BACKEND = HedgehogR()
