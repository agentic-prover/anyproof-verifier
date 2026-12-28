"""QCheck: property-based testing with shrinking, for OCaml. A test, never a proof.

The program that is run is the one of the OCaml language plug-in (langplugins/ocaml.py) with one thing
exchanged. The plug-in first builds its own program, so a file it does not run (state kept between calls,
types that are not what they look like) is not run here either. Then a second main is linked to the same
compiled file: where the plug-in's main reads its inputs from a table, this one takes them from QCheck. The
lines that make the call, tell a failure from an exception the function raised itself, and write down what
happened are the plug-in's own text.

Who decides. OCaml's `int` has 63 bits and wraps, so no clause is evaluated in OCaml. The program writes an
input; this process answers whether it satisfies `requires`; the program calls the real function and writes
what it did; the plug-in's `judge` evaluates every `ensures` clause with exact integers. QCheck is told the
answer and shrinks by it. The two talk over pipes of their own: what the function prints is discarded and
cannot be taken for an answer.

An array is generated as a list and built anew for every call, so a function that changes its argument
cannot change what QCheck shrinks or what is reported.

What is counted, and how a failure is run again alone before it is reported, is written in jqwik.py.
`Pipes` and `converse` are also used by test_check.py.
"""
import json
import os
import subprocess
import tempfile
import time

from .. import procs, backends, langtest
from ..langplugins import ocaml as plug
from . import fscheck, jqwik as shared


# ------------------------------------------------------------------ shared with test_check.py

class Pipes(fscheck.Talk):
    """A running program that talks over two pipes given to it as /dev/fd/N, not over its standard output."""

    def __init__(self, argv, work, env, limit=None):
        """`argv` may hold "@LOG@" (the program writes there) and "@IN@" (it reads the answers there)."""
        self.err = open(os.path.join(work, "stderr.txt"), "w+", encoding="utf-8", errors="replace")
        out_r, out_w = os.pipe()
        in_r, in_w = os.pipe()
        self.from_, self.to = os.fdopen(out_r, "rb", 0), os.fdopen(in_w, "wb", 0)
        put = {"@LOG@": "/dev/fd/%d" % out_w, "@IN@": "/dev/fd/%d" % in_r}
        try:
            self.p = procs.Popen([put.get(a, a) for a in argv], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                      stderr=self.err, cwd=work, env=env, start_new_session=True, pass_fds=(out_w, in_r),
                                      preexec_fn=limit)
        finally:
            os.close(out_w)
            os.close(in_r)
        self.p.stdout, self.p.stdin = self.from_, self.to       # what Talk reads and writes
        self.rest, self.lines = b"", []


def small(v):
    """Whether every string of a generated input is ASCII: the only ones whose characters every reader counts alike."""
    if isinstance(v, list):
        return all(small(x) for x in v)
    return v.isascii() if isinstance(v, str) else True


def converse(tool, talk, clauses, wanted, seconds, each, shrinking, admit, decide):
    """Answers the program's questions until it ends: (counters, None or what went wrong).

    The program writes `?` and an input; it is told yes, no or stop. After yes it writes what the call did and
    `!`; it is told held, failed or skip. At the end it writes `=` and what the tool said. `admit(row)`: whether
    the input satisfies requires. `decide(row, rows)`: ("ok", [clause j evaluated]), ("err", outcome, clause or
    None), ("declined", text) or ("stop", why)."""
    got = {"tried": 0, "unmet": 0, "declined": 0, "partial": 0, "full": 0, "flaky": 0, "late": False,
           "held": [0] * clauses, "running": None}
    seen, end = set(), time.time() + seconds
    while True:
        line = talk.line(60)
        if line is None:
            return got, "%s gave no sign for 60 seconds" % tool
        if line == "":
            return got, "ended"
        failed = got.get("failure")
        if line.startswith("="):
            said = line[1:]
            if said not in ("passed", "failed"):
                return got, "%s ended with: %s" % (tool, (said or "nothing")[:300])
            if (said == "failed") != bool(failed):
                return got, "%s reports %s and this process saw %s" % (tool, said, "a failure" if failed else "no failure")
            return got, None
        if not line.startswith("?"):
            return got, "a line of the test program that is not understood: %s" % line[:120]
        if time.time() > end or not failed and got["full"] >= wanted:
            got["late"] = got["late"] or not failed and got["full"] < wanted
            talk.say("stop")
            continue
        got["tried"] += 1
        row = json.loads(line[1:])
        if not small(row) or not admit(row):
            got["unmet"] += 1
            talk.say("no")
            continue
        got["running"] = row
        talk.say("yes")
        rows = []
        while True:
            line = talk.line(each)
            if line is None:
                return got, "hung"
            if line == "":
                return got, "ended"
            if line == "!":
                break
            rows.append(json.loads(line))
        got["running"] = None
        kind, said, *clause = decide(row, rows)
        if kind == "stop":
            return got, said
        if kind == "err":
            if not failed:
                end = min(end, time.time() + shrinking)
            got["failure"] = {"inputs": row, "first": failed["first"] if failed else row,
                              "outcome": said if clause[0] is None else "returns " + said}
            talk.say("failed")
        elif kind == "declined":
            got["declined"] += 1
            talk.say("skip")
        else:
            got["held"] = [a + (1 if b else 0) for a, b in zip(got["held"], said)]
            key = json.dumps(row)
            if key not in seen:
                seen.add(key)
                got["full" if all(said) else "partial"] += 1
            talk.say("held")


def finish(tool, st, text, func, spec, got, trouble, code, said, wanted, seconds, each, how, decode):
    """The adapter's answer for a conversation that ended."""
    if trouble == "ended":
        return shared.open_("the %s run ended without a result (exit status %s%s): %s" % (
            tool, code, ", while running %s" % json.dumps(got["running"])[:160] if got["running"] is not None else "",
            said.strip()[:200]))
    if trouble == "hung":
        return shared.hung(tool, dict(got, hung=json.dumps(got["running"])), each)
    if trouble:
        return shared.open_("the %s run did not complete: %s" % (tool, trouble))
    f = got.get("failure")
    if f:
        cases = [decode(f["inputs"])] + ([decode(f["first"])] if f["first"] != f["inputs"] else [])
        return shared.reproduced(tool, st, text, func, spec, cases, f["outcome"])
    return shared.verdict(tool, st, spec, got, wanted, seconds, how)


# ------------------------------------------------------------------ OCaml

DRIVE = r"""
let ap_log = open_out_bin Sys.argv.(1)
let ap_in = open_in_bin Sys.argv.(2)
let ap_ask () = Buffer.add_char ap_b '\n'; Buffer.output_buffer ap_log ap_b; Buffer.clear ap_b; flush ap_log; input_line ap_in

module G = QCheck2.Gen
let ap_ints : int array = [| @INTS@ |]
let ap_words : string array = [| @WORDS@ |]
let g_const : int G.t = G.make_primitive ~gen:(fun r -> ap_ints.(Random.State.int r (Array.length ap_ints)))
  ~shrink:(QCheck2.Shrink.int_towards 0)
let g_int : int G.t = G.oneof_weighted [ 5, G.int_range ~origin:0 (-10) 10; 2, g_const; 2, G.int; 1, G.oneof_list [ max_int; min_int; max_int - 1; min_int + 1 ] ]
let g_bool : bool G.t = G.bool
let g_float : float G.t = G.oneof_weighted [ 1, G.map (fun n -> float_of_int n /. 8.) (G.int_range ~origin:0 (-1000) 1000); 1, G.map (fun x -> if Float.is_finite x then x else 0.) G.float ]
let g_string : string G.t = G.oneof_weighted [ 4, G.string_size_of (G.int_range 0 6) (G.map (fun i -> "ab0 9A-z.".[i]) (G.int_range 0 8));
  3, G.string_size_of (G.int_range 0 12) (G.map Char.chr (G.int_range ~origin:97 1 126)); 1, G.oneof_array ap_words ]
let g_list ordered g = let some = G.list_size (G.int_range 0 12) g in
  if ordered then G.oneof_weighted [ 3, some; 1, G.map (List.sort compare) some ] else some

let ap_call @ARGS@ =
  let i = 0 and left = ref 1 and calls = ref 0 in
@CALL@    ignore !left; ignore !calls

let ap_law @PATTERN@ =
  Buffer.clear ap_b; Buffer.add_char ap_b '?'; @FRESH@@ROW@;
  match ap_ask () with
  | "stop" -> true
  | "no" -> QCheck2.assume_fail ()
  | "yes" -> @FRESH@ap_call @ARGS@; Buffer.add_char ap_b '!';
    (match ap_ask () with "held" -> true | "failed" -> false | "skip" -> QCheck2.assume_fail () | _ -> exit 9)
  | _ -> exit 9

let () =
  let cell = QCheck2.Test.make_cell ~count:@TESTS@ ~max_gen:@MOST@ ~name:"contract" (@GENS@) ap_law in
  let said = match QCheck2.TestResult.get_state (QCheck2.Test.check_cell ~rand:(Random.State.make [| @SEED@ |]) cell) with
    | QCheck2.TestResult.Success -> "passed"
    | QCheck2.TestResult.Failed _ -> "failed"
    | QCheck2.TestResult.Failed_other { msg } -> "error " ^ String.escaped msg
    | QCheck2.TestResult.Error { exn; _ } -> "error " ^ String.escaped (Printexc.to_string exn) in
  output_string ap_log ("=" ^ said ^ "\n"); close_out ap_log
"""


def folder():
    """Where qcheck_core.cmxa is, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        d = os.path.join(base, "qcheck", "lib") if base else ""
        if d and os.path.isfile(os.path.join(d, "qcheck_core.cmxa")):
            return d
    return None


def generator(t):
    if isinstance(t, str):
        return "g_" + t
    return "(g_list %s %s)" % ("true" if t[1] in ("int", "string", "float") else "false", generator(t[1]))


def fresh(t, x):
    """The value of the declared type, new, from the generated one, in which an array is a list."""
    if isinstance(t, str):
        return x
    items = x if isinstance(t[1], str) else "(List.map (fun x -> %s) %s)" % (fresh(t[1], "x"), x)
    return items if t[0] == "list" else "(Array.of_list %s)" % items


def program(text, st, wanted, seed):
    """(description of the run for the plug-in, text of the second main) or None."""
    meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
    whole, types = plug.main_program(meta), meta["types"]
    first, last = "    Buffer.clear ap_b;\n", "    Buffer.output_buffer out ap_b\n"
    tools, call = plug.MAIN.find("let ap_b = "), whole.find("\nlet ap_f : ")
    if tools < 0 or call < 0 or whole.count(first) != 1 or whole.count(last) != 1:
        return None
    n = len(types)
    drive = DRIVE
    for old, new in (
            ("@INTS@", "; ".join("(%d)" % v for v in shared.constants(text, *plug.INTS))),
            ("@WORDS@", "; ".join(json.dumps(w) for w in shared.words(text))),
            ("@PATTERN@", "".join("(p%d, " % i for i in range(n)) + "()" + ")" * n),
            ("@FRESH@", "".join("let a%d = %s in " % (i, fresh(t, "p%d" % i)) for i, t in enumerate(types))),
            ("@ROW@", "Buffer.add_char ap_b '['; %s; Buffer.add_char ap_b ']'" % "; Buffer.add_char ap_b ','; ".join(
                "%s a%d" % (plug.writer(t, "w"), i) for i, t in enumerate(types))),
            ("@ARGS@", " ".join("a%d" % i for i in range(n))),
            ("@CALL@", whole[whole.index(first) + len(first):whole.index(last)]),
            ("@GENS@", "".join("G.pair %s (" % generator(t) for t in types) + "G.pure ()" + ")" * n),
            ("@TESTS@", str(5 * wanted)), ("@MOST@", str(30 * wanted)), ("@SEED@", str(seed))):
        drive = drive.replace(old, new)
    return meta, plug.MAIN[tools:] + whole[call:whole.index("\n", call + 1)] + "\n" + drive


def limit():
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    try:
        resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))      # as the plug-in does
    except (ValueError, OSError):
        pass


class QCheck(backends.Backend):
    name, langs, method, adapter = "qcheck", ("ocaml",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: QCheck generators for the declared parameter types (finite floats, ASCII strings of at "
             "most 12 characters, lists and arrays of at most 12 elements), constants written in the file and the limits of "
             "int, the requires clauses used as a filter, the clauses evaluated with exact integers on what the real "
             "function did; a passing run says nothing about other inputs")
    install = ("the two modules of qcheck-core (github.com/c-cube/qcheck, src/core) compiled with ocamlopt into "
               "$ANYPROOF_TOOLS/qcheck/lib/qcheck_core.cmxa")
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20, 10, 5, 20261227
    HOW = "Floats were finite, strings ASCII and at most 12 characters, lists and arrays at most 12 elements"

    def detect(self):
        d, compiler = folder(), backends.find_tool("ocamlopt")
        if not d or not compiler:
            return None
        try:
            with open(os.path.join(d, "VERSION"), encoding="utf-8") as fh:
                version = fh.read().strip()[:20]
        except OSError:
            version = "of unknown version"
        return "QCheck %s with OCaml %s" % (version, backends._version([compiler, "-version"]) or "of unknown version")

    def check(self, text, lang, func, spec, options):
        lib, compiler = folder(), backends.find_tool("ocamlopt")
        if lang != "ocaml" or not lib or not compiler:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        try:
            made = program(text, st, wanted, self.SEED)
        except langtest.Unreadable:
            return None
        if made is None:
            return shared.open_("the test program of the OCaml plug-in does not have the form the QCheck adapter was written for")
        meta, main = made
        requires, ensures = [plug.clause(c) for c in st.requires], [plug.clause(c) for c in st.ensures]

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
                return shared.open_("QCheck was not run: %s" % e)
            finally:
                os.environ.update(old)
            with open(os.path.join(work, "ap_qcheck.ml"), "w", encoding="utf-8") as fh:
                fh.write(main)
            r, why = shared.run([compiler, "-w", "-a", "-g", "-I", "+unix", "-I", lib, "-o", "ap_qcheck", "unix.cmxa",
                                 "qcheck_core.cmxa", "ap_shim.cmx", "source.cmx", "ap_qcheck.ml"], 60, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the QCheck test program could not be compiled: %s" % (why or shared.last_words(r)))
            talk = Pipes([os.path.join(work, "ap_qcheck"), "@LOG@", "@IN@"], work, env, limit)
            got, trouble = {}, "nothing was run"
            try:
                got, trouble = converse("QCheck", talk, len(ensures), wanted, seconds, self.EACH, self.SHRINK_SECONDS, admit, decide)
            finally:
                code, said = talk.close()
        return finish("QCheck", st, text, func, spec, got, trouble, code, said, wanted, seconds, self.EACH, self.HOW, plug.decode)


BACKEND = QCheck()
