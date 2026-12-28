"""Crowbar: property-based testing for OCaml. A test, never a proof.

The program that is run, the pipes and the judge are those of qcheck.py: the plug-in's own checks of the file, its
two compiled modules, its text around the call; every clause evaluated outside OCaml with exact integers (OCaml's
`int` has 63 bits and wraps). Only the last module differs: Crowbar makes the inputs, is told whether each one
held, and decides.

How Crowbar is run. Crowbar is made to be driven by afl-fuzz, and has a second mode with random bytes from a
seed. That second mode is used, with a fixed seed, so that a run can be repeated: no coverage guides the
inputs. Crowbar does not shrink; the failing input is reported as it was made.

Crowbar reads its options from the command line of the program. The program is therefore started with the names of
the two pipes, keeps them, and starts itself again with Crowbar's options. Its verdict is its exit status, and
it has to agree with what this process saw.

Large numbers. When a call does not return in EACH seconds or runs out of memory, the run is made again with integers
between -100 and 100 only, and the result says so and names the input.

What is counted, and how a failure is run again alone before it is reported, is written in jqwik.py and qcheck.py.
`Driven` is also used by monolith.py.
"""
import json
import os
import tempfile

from .. import backends, langtest
from ..langplugins import ocaml as plug
from . import jqwik as shared, qcheck

# what both drivers need: the pipes, the values, the call. @LOG@ and @IN@ are expressions
COMMON = r"""
let ap_log = open_out_bin (@LOG@)
let ap_in = open_in_bin (@IN@)
let ap_ask () = Buffer.add_char ap_b '\n'; Buffer.output_buffer ap_log ap_b; Buffer.clear ap_b; flush ap_log; input_line ap_in
let ap_over = ref false
let ap_refused = ref 0          (* inputs that do not satisfy requires; the run ends when there are too many *)
let ap_refuse () = incr ap_refused; if !ap_refused >= @MOST@ then ap_over := true
let ap_near = [| 0; 1; -1; 2; -2; 3; -3; 4; -4; 5; -5; 6; -6; 7; -7; 8; -8; 9; -9; 10; -10 |]
let ap_ints : int array = [| @INTS@ |]
let ap_ends = [| max_int; min_int; max_int - 1; min_int + 1 |]
let ap_words : string array = [| @WORDS@ |]
let ap_chars = "ab0 9A-z."
let ap_finite x = if Float.is_finite x then x else 0.

let ap_call @ARGS@ =
  let i = 0 and left = ref 1 and calls = ref 0 in
@CALL@    ignore !left; ignore !calls
"""

DRIVE = COMMON + r"""
let g_of a = Crowbar.map [ Crowbar.range (Array.length a) ] (fun i -> a.(i))
let g_near = g_of ap_near
let g_int = Crowbar.choose @INTGENS@
let g_bool = Crowbar.bool
let g_float = Crowbar.choose [ Crowbar.map [ Crowbar.range 2001 ] (fun n -> float_of_int (n - 1000) /. 8.); Crowbar.map [ Crowbar.float ] ap_finite; Crowbar.map [ g_int ] float_of_int ]
let g_plain = Crowbar.map [ Crowbar.range (String.length ap_chars) ] (fun i -> String.make 1 ap_chars.[i])
let g_ascii = Crowbar.map [ Crowbar.range ~min:1 126 ] (fun i -> String.make 1 (Char.chr i))
let g_times n g = match n with
@TIMES@
let g_upto n g = Crowbar.choose (List.init (n + 1) (fun k -> g_times k g))
let g_string = Crowbar.choose [ Crowbar.map [ g_upto 6 g_plain ] (String.concat ""); Crowbar.map [ g_upto 8 g_ascii ] (String.concat ""); g_of ap_words ]
let g_list ordered n g = let some = g_upto n g in
  if ordered then Crowbar.choose [ some; some; some; Crowbar.map [ some ] (List.sort compare) ] else some

let ap_law @PATTERN@ =
  if not !ap_over then begin
    Buffer.clear ap_b; Buffer.add_char ap_b '?'; @FRESH@@ROW@;
    match ap_ask () with
    | "stop" -> ap_over := true
    | "no" -> ap_refuse (); Crowbar.bad_test ()
    | "yes" -> @FRESH@ap_call @ARGS@; Buffer.add_char ap_b '!';
      (match ap_ask () with "held" -> () | "failed" -> Crowbar.fail "the contract does not hold" | "skip" -> Crowbar.bad_test () | _ -> Unix._exit 9)
    | _ -> Unix._exit 9
  end

let () = Crowbar.add_test ~name:"contract" Crowbar.[ @GENS@ ] ap_law
"""

# linked before Crowbar: the program keeps the names of the pipes and starts again with Crowbar's own command line
START = r"""
let () = if Sys.getenv_opt "AP_LOG" = None then begin
  Unix.putenv "AP_LOG" Sys.argv.(1); Unix.putenv "AP_IN" Sys.argv.(2);
  Unix.execv Sys.executable_name [| "contract"; "--seed=" ^ Sys.argv.(3); "--repeat=" ^ Sys.argv.(4) |]
end
"""


def folder(tool, library):
    """Where the compiled library is, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        d = os.path.join(base, tool, "lib") if base else ""
        if d and os.path.isfile(os.path.join(d, library)):
            return d
    return None


def depth(t):
    return 0 if isinstance(t, str) else 1 + depth(t[1])


class Driven(backends.Backend):
    """An adapter for an OCaml test library that is linked to the plug-in's modules."""
    TOOL = LIBRARY = DRIVE = START = ""
    LIBRARIES = ()
    ENDS = {}                       # exit status: the tool's verdict
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20, 10, 5, 20261227
    MOST = 50000                    # inputs that do not satisfy requires, before the run ends

    def folder(self):
        return folder(self.name, self.LIBRARY)

    def detect(self):
        d, compiler = self.folder(), backends.find_tool("ocamlopt")
        if not d or not compiler:
            return None
        try:
            with open(os.path.join(d, "VERSION"), encoding="utf-8") as fh:
                version = fh.read().strip()[:20]
        except OSError:
            version = "of unknown version"
        return "%s %s with OCaml %s" % (self.TOOL, version, backends._version([compiler, "-version"]) or "of unknown version")

    def fill(self, types, small):
        """What stands for the tool's own marks in DRIVE."""
        raise NotImplementedError

    def arguments(self, work, repeat):
        """The command line after the two pipes."""
        raise NotImplementedError

    def program(self, text, st, small):
        """(description of the run for the plug-in, text of the last module) or None."""
        meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
        whole, types = plug.main_program(meta), meta["types"]
        first, last = "    Buffer.clear ap_b;\n", "    Buffer.output_buffer out ap_b\n"
        tools, call = plug.MAIN.find("let ap_b = "), whole.find("\nlet ap_f : ")
        if tools < 0 or call < 0 or whole.count(first) != 1 or whole.count(last) != 1:
            return None
        n = len(types)
        ints = [v for v in shared.constants(text, *plug.INTS) if not small or abs(v) <= 100] or [0]
        drive = self.DRIVE
        for old, new in self.fill(types, small) + [
                ("@MOST@", str(self.MOST)), ("@INTS@", "; ".join("(%d)" % v for v in ints)),
                ("@WORDS@", "; ".join(json.dumps(w) for w in shared.words(text))),
                ("@PATTERN@", " ".join("p%d" % i for i in range(n))),
                ("@FRESH@", "".join("let a%d = %s in " % (i, qcheck.fresh(t, "p%d" % i)) for i, t in enumerate(types))),
                ("@ROW@", "Buffer.add_char ap_b '['; %s; Buffer.add_char ap_b ']'" % "; Buffer.add_char ap_b ','; ".join(
                    "%s a%d" % (plug.writer(t, "w"), i) for i, t in enumerate(types))),
                ("@ARGS@", " ".join("a%d" % i for i in range(n))),
                ("@CALL@", whole[whole.index(first) + len(first):whole.index(last)])]:
            drive = drive.replace(old, new)
        return meta, plug.MAIN[tools:] + whole[call:whole.index("\n", call + 1)] + "\n" + drive

    def once(self, st, made, wanted, seconds, requires, ensures):
        """One run: ((counters, what went wrong or None, exit code, what was said), None) or (None, why it was not run)."""
        meta, main = made
        lib, compiler = self.folder(), backends.find_tool("ocamlopt")

        def admit(row):
            case = dict(zip(st.params, plug.decode(row)))
            try:
                return all([plug.truth(plug.evaluate(t, {"now": case, "old": case})) for t in requires])
            except (plug.NoValue, RecursionError):
                return False            # as in the plug-in: a clause without a value admits nothing

        def decide(row, rows):
            if len(rows) != 1:
                return "stop", "the lines written around a call are not understood"
            try:
                kind, *said = plug.judge(rows[0], dict(meta, cases={"0": plug.decode(row)}), ensures)
            except plug.Stop as e:
                return "stop", str(e)
            if kind == "fail":
                return "err", said[1], None if said[0] < 0 else said[0]
            return (kind, said[0])
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            env = st.lang.environment(work)
            old = {k: os.environ.pop(k) for k in list(os.environ) if k not in env}      # compile_in takes this process's
            try:
                plug.compile_in(work, compiler, meta)       # the plug-in's own checks of the file, and its two compiled modules
            except plug.Stop as e:
                return None, "%s was not run: %s" % (self.TOOL, e)
            finally:
                os.environ.update(old)
            for name, body in (("ap_start.ml", self.START), ("ap_drive.ml", main)):
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            r, why = shared.run([compiler, "-w", "-a", "-g", "-I", "+unix", "-I", "+str", "-I", lib, "-o", "ap_drive", "unix.cmxa", "str.cmxa",
                                 "ap_start.ml"] + list(self.LIBRARIES) + ["ap_shim.cmx", "source.cmx", "ap_drive.ml"], 60, work, env)
            if r is None or r.returncode != 0:
                return None, "the %s test program could not be compiled: %s" % (self.TOOL, why or shared.last_words(r))
            repeat = 5 * wanted
            talk = qcheck.Pipes([os.path.join(work, "ap_drive"), "@LOG@", "@IN@"] + self.arguments(work, repeat), work, env, qcheck.limit)
            got, trouble = {}, "nothing was run"
            try:
                got, trouble = qcheck.converse(self.TOOL, talk, len(ensures), wanted, seconds, self.EACH, self.SHRINK_SECONDS, admit, decide)
            finally:
                code, said = talk.close()
        if trouble == "ended" and got["running"] is None and code in self.ENDS:
            # the tool's verdict; a passing one only when this process let it end, or it ran all it was asked to
            verdict, failed = self.ENDS[code], bool(got.get("failure"))
            if verdict == "failed" and failed or verdict == "passed" and not failed and (
                    got["late"] or got["full"] >= wanted or got["unmet"] >= self.MOST or self.complete(got, repeat)):
                trouble = None
            else:
                trouble = "%s ended with the verdict '%s', and this process saw %s in %d inputs" % (
                    self.TOOL, verdict, "a failure" if failed else "no failure", got["tried"])
        return (got, trouble, code, said), None

    def complete(self, got, repeat):
        """Whether the tool ran as many inputs as it was asked to."""
        return got["tried"] - got["unmet"] - got["declined"] >= repeat

    def check(self, text, lang, func, spec, options):
        if lang != "ocaml" or not self.folder() or not backends.find_tool("ocamlopt"):
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        requires, ensures = [plug.clause(c) for c in st.requires], [plug.clause(c) for c in st.ensures]
        late = ""
        for small in (False, True):
            try:
                made = self.program(text, st, small)
            except langtest.Unreadable:
                return None
            if made is None:
                return shared.open_("the test program of the OCaml plug-in does not have the form the %s adapter was written for" % self.TOOL)
            ran, why = self.once(st, made, wanted, seconds, requires, ensures)
            if ran is None:
                return shared.open_(why)
            got, trouble, code, said = ran
            if small or trouble not in ("hung", "a call ran out of memory"):
                break
            late = ". A call with %s %s, so the run was made again with integers between -100 and 100 only" % (
                ", ".join("%s = %s" % (p, plug.show(v)) for p, v in zip(st.params, plug.decode(got["running"] or [])))[:200] or "large values",
                "did not return in %d seconds" % self.EACH if trouble == "hung" else "ran out of memory")
        return qcheck.finish(self.TOOL, st, text, func, spec, got, trouble, code, said, wanted, seconds, self.EACH, self.HOW + late, plug.decode)


class Crowbar(Driven):
    name, langs, method, adapter = "crowbar", ("ocaml",), backends.TESTING, True
    executes_code = True
    TOOL, LIBRARY, DRIVE, START = "Crowbar", "crowbar.cmxa", DRIVE, START
    LIBRARIES = ("cmdliner.cmxa", "afl_persistent.cmxa", "crowbar.cmxa")
    ENDS = {0: "passed", 1: "failed"}
    trust = ("generated inputs only: Crowbar generators for the declared parameter types, driven by random bytes and not by "
             "coverage (finite floats, ASCII strings of at most 8 characters, lists and arrays of at most 14 elements, fewer when "
             "nested), constants written in the file and the limits of int, the requires clauses used as a filter, the clauses "
             "evaluated with exact integers on what the real function did; a passing run says nothing about other inputs")
    install = "opam packages crowbar, cmdliner and afl-persistent; their compiled libraries in $ANYPROOF_TOOLS/crowbar/lib"
    HOW = ("The inputs came from random bytes with a fixed seed, not from coverage. Floats were finite, strings ASCII and at most 8 "
           "characters or constants of the file, lists and arrays at most 14 elements (4 of 3 when nested)")

    def arguments(self, work, repeat):
        return [str(self.SEED), str(repeat)]

    def fill(self, types, small):
        def gen(t, inner=False):
            if isinstance(t, str):
                return "g_" + t
            return "(g_list %s %d %s)" % ("true" if t[1] in ("int", "string", "float") else "false", 3 if inner else 4 if depth(t) > 1 else 14,
                                          gen(t[1], True))
        times = ["  | 0 -> Crowbar.const []"]
        for n in range(1, 15):
            names = ["x%d" % k for k in range(n)]
            times.append("  | %s -> Crowbar.map Crowbar.[ %s ] (fun %s -> [ %s ])" % (
                n if n < 14 else "_", "; ".join(["g"] * n), " ".join(names), "; ".join(names)))
        ints = ["g_near"] * 5 + ["g_of ap_ints"] * 2 + (["Crowbar.map Crowbar.[ Crowbar.range 201 ] (fun n -> n - 100)"] * 2 if small else
                                                        ["Crowbar.int"] * 2 + ["g_of ap_ends"])
        return [("@LOG@", 'Sys.getenv "AP_LOG"'), ("@IN@", 'Sys.getenv "AP_IN"'), ("@TIMES@", "\n".join(times)), ("@INTGENS@", "[ %s ]" % "; ".join(ints)),
                ("@GENS@", "; ".join(gen(t) for t in types))]


BACKEND = Crowbar()
