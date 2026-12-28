"""Supposition.jl: property-based testing with shrinking, for Julia. A test, never a proof.

The program that is run is the one of the Julia language plug-in (langplugins/julia.py): the user's file as
comment lines, audited on Julia's own syntax tree before one statement of it runs and then loaded into a
module of its own; the clauses printed over exact integers and fractions; the plug-in's reading of errors.
Only the loop over a table of inputs is replaced: Supposition makes the inputs from the real parameter types
of the loaded function, and shrinks a failing one.

Every call gets new vectors, so a function that changes its argument cannot change what is shrunk or
reported. `requires` is a filter: an input it excludes is rejected in Supposition's own sense.

What is counted, and how a failure is run again alone in a new process before it is reported, is written in
jqwik.py. Supposition measures no time for one call: a call that does not return ends the whole run as
inconclusive, and the input it was running on is named.
"""
import glob
import json
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import julia as plug
from . import jqwik as shared

LAST = "ap_run(AP_FN, AP_TYPES, AP_WATCHED, AP_LINES)\n"
START = "\nconst AP_SRC, AP_LINES = ap_source()\n"
DRIVE = r'''
const ApData = Supposition.Data
const AP_INTS = @INTS@
const AP_WORDS = @WORDS@

ap_near(T) = ApData.OneOf(ApData.Integers(T(0), T(10)), map(x -> T(-x), ApData.Integers(T(1), T(10))))
function ap_gen(T)
    if T === Bool
        return ApData.Booleans()
    elseif T === Int64 || T === Int32
        near = T[x for x in AP_INTS if typemin(T) <= x <= typemax(T)]
        return ApData.OneOf(ap_near(T), ApData.SampledFrom(near), ApData.Integers{T}(),
                            ApData.SampledFrom(T[typemax(T), typemin(T), typemax(T) - T(1), typemin(T) + T(1)]))
    elseif T === Float64
        return ApData.OneOf(map(x -> x / 8, ApData.Integers(0, 1000)), map(x -> -x / 8, ApData.Integers(1, 1000)),
                            ApData.Floats{Float64}(nans = false, infs = false))
    elseif T === String
        return ApData.OneOf(ApData.Text(ApData.SampledFrom(collect("ab0 9A-z.")); max_len = 6),
                            ApData.Text(ApData.AsciiCharacters(); max_len = 12), ApData.SampledFrom(AP_WORDS))
    end
    E = T.parameters[1]
    some = ApData.Vectors(ap_gen(E); max_size = 12)
    return E <: Union{Int64, Int32, Float64, String} ? ApData.OneOf(some, some, map(sort, some)) : some
end
ap_fresh(T, v) = v isa AbstractVector ? T(Any[ap_fresh(T.parameters[1], x) for x in v]) : convert(T, v)

ap_json(v) = v isa Bool ? string(v) : v isa Integer ? string(v) : v isa String ? ap_js(v) :
             v isa Float64 ? "{\"d\":\"$(reinterpret(Int64, v))\"}" : "[" * join((ap_json(x) for x in v), ",") * "]"

mutable struct ApState
    tried::Int; unmet::Int; declined::Int; partial::Int; full::Int; late::Bool; ending::Float64
    held::Vector{Int}; seen::Set{String}; first::Any; failed::Dict{Vector{UInt64}, Any}
end

function ap_judge(fn, args, old, st)       # the outcome of a failure, :declined, or which clauses had a value
    local result
    try
        result = fn(args...)
    catch e
        why = ap_fault(e)
        return why === nothing ? :declined : why
    end
    cur = Any[ap_view(a) for a in args]
    res = ap_view(result)
    known = Bool[]
    for j in 1:length(AP_ENSURES)
        v = try
            AP_ENSURES[j](cur, old, res)
        catch
            nothing                 # no value on this input: neither held nor failed
        end
        v === false && return "returns " * ap_show(result)
        push!(known, v === true)
    end
    return known
end

function ap_property(fn, types, gens, tc, st, running)      # true: this input is a failure
    values = Any[ApData.produce!(tc, g) for g in gens]
    if time() > st.ending || st.first === nothing && st.full >= @WANTED@
        st.late = st.late || st.first === nothing && st.full < @WANTED@
        return false
    end
    st.tried += 1
    args = Any[ap_fresh(T, v) for (T, v) in zip(types, values)]
    row = ap_json(args)
    old = Any[ap_view(a) for a in args]
    ok = try
        ap_requires(old, old) === true
    catch
        false
    end
    if !ok
        st.unmet += 1
        Supposition.reject(tc)
    end
    println(running, row)
    flush(running)
    got = ap_judge(fn, args, old, st)
    if got === :declined
        st.declined += 1
        Supposition.reject(tc)
    elseif got isa String
        if st.first === nothing
            st.first = row
            st.ending = min(st.ending, time() + @SHRINK@)
        end
        st.failed[Vector{UInt64}(tc.attempt.choices)] = (row, got)
        return true
    end
    st.held .+= got
    if !(row in st.seen)
        push!(st.seen, row)
        all(got) ? (st.full += 1) : (st.partial += 1)
    end
    return false
end

function ap_suppose(fn, types, watched)
    gens = Any[ap_gen(T) for T in types]
    st = ApState(0, 0, 0, 0, 0, false, time() + @SECONDS@, zeros(Int, length(AP_ENSURES)), Set{String}(), nothing, Dict{Vector{UInt64}, Any}())
    config = Supposition.CheckConfig(; rng = Random.Xoshiro(@SEED@), max_examples = 5 * @WANTED@, record = false, db = false)
    ts = open("running.txt", "w") do running
        t = Supposition.TestState(config, tc -> ap_property(fn, types, gens, tc, st, running))
        Supposition.run(t)
        t
    end
    ap_unchanged(watched)
    ts.target_err === nothing || ap_stop("Supposition stopped with " * sprint(showerror, something(ts.target_err)[1]))
    failure = "null"
    if ts.result !== nothing
        row, said = st.failed[Vector{UInt64}(something(ts.result).choices)]
        failure = "{\"inputs\": $row, \"first\": $(st.first), \"outcome\": $(ap_js(said))}"
    elseif st.first !== nothing
        ap_stop("a failure was seen that Supposition does not report")
    end
    println(AP_OUT, "\n{\"tried\": $(st.tried), \"unmet\": $(st.unmet), \"declined\": $(st.declined), \"partial\": $(st.partial), ",
            "\"full\": $(st.full), \"late\": $(st.late), \"held\": [$(join(st.held, ", "))], \"failure\": $failure}")
    flush(AP_OUT)
    exit(0)
end
ap_suppose(AP_FN, AP_TYPES, AP_WATCHED)
'''


def folder():
    """The folder with `project` (the environment) and `depot` (the packages), or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        d = os.path.join(base, "supposition") if base else ""
        if d and os.path.isfile(os.path.join(d, "project", "Manifest.toml")) and glob.glob(
                os.path.join(glob.escape(d), "depot", "packages", "Supposition", "*")):
            return d
    return None


class Supposition(backends.Backend):
    name, langs, method, adapter = "supposition", ("julia",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: Supposition.jl generators for the declared parameter types (finite floats, ASCII strings "
             "of at most 12 characters, vectors of at most 12 elements), constants written in the file and the limits of the "
             "integer types, the requires clauses used as a filter, the clauses evaluated with exact integers on what the "
             "real function did; a passing run says nothing about other inputs")
    install = ("Pkg.add(\"Supposition\") with JULIA_DEPOT_PATH=$ANYPROOF_TOOLS/supposition/depot and "
               "--project=$ANYPROOF_TOOLS/supposition/project; Julia")
    EXAMPLES, SECONDS, SHRINK_SECONDS, SEED = 1000, 20, 5, 20261227
    HOW = "Floats were finite, strings ASCII and at most 12 characters, vectors at most 12 elements"

    def detect(self):
        d = folder()
        if not d or not backends.find_tool("julia"):
            return None
        with open(os.path.join(d, "project", "Manifest.toml"), encoding="utf-8") as fh:
            m = re.search(r"^\[\[deps\.Supposition\]\]\n(?:[^\[\n].*\n|\n(?!\[))*?version = \"([^\"]+)\"", fh.read(), re.M)
        return "Supposition.jl %s" % (m.group(1) if m else "of unknown version")

    def check(self, text, lang, func, spec, options):
        d = folder()
        if lang != "julia" or not d:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        try:
            whole = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
        except langtest.Unreadable:
            return None
        if not whole.endswith(LAST) or whole.count(START) != 1:
            return shared.open_("the test program of the Julia plug-in does not have the form the Supposition adapter was written for")
        drive = DRIVE
        for old, new in (("@INTS@", "Int64[%s, typemin(Int64)]" % ", ".join(map(str, shared.constants(text, -2 ** 63 + 1, 2 ** 63 - 1)))),
                         ("@WORDS@", "String[%s]" % ", ".join(plug.julia_string(w) for w in shared.words(text))),
                         ("@WANTED@", str(wanted)), ("@SECONDS@", str(seconds)), ("@SHRINK@", str(self.SHRINK_SECONDS)),
                         ("@SEED@", str(self.SEED))):
            drive = drive.replace(old, new)
        whole = whole[:-len(LAST)].replace(START, "\nimport Supposition, Random\n" + START) + drive
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            path = os.path.join(work, st.lang.file)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(whole)
            env = st.lang.environment(work)
            mine, *others = env["JULIA_DEPOT_PATH"].split(os.pathsep)
            env.update({"JULIA_DEPOT_PATH": os.pathsep.join([mine, os.path.join(d, "depot")] + others),
                        "JULIA_LOAD_PATH": os.pathsep.join([os.path.join(d, "project"), "@stdlib"])})
            (argv, _), = st.lang.command(path, work)
            r, why = shared.run(argv, seconds + 70, work, env)
            running = ""
            if os.path.exists(os.path.join(work, "running.txt")):
                with open(os.path.join(work, "running.txt"), encoding="utf-8", errors="replace") as fh:
                    running = (fh.read().strip().split("\n") or [""])[-1]
        if r is None:
            return shared.open_("the Supposition run %s%s" % (why, "; the last input it ran on was %s" % running[:200] if running else ""))
        told = [x for x in r.stderr.split("\n") if x.startswith("not tested:")]
        rows = [x for x in r.stdout.split("\n") if x.startswith("{")]
        if r.returncode != 0 or not rows:
            return shared.open_("Supposition: %s" % (told[-1][len("not tested:"):].strip()[:300] if told else
                                                     "the run ended without a result (exit status %d): %s" % (r.returncode, shared.last_words(r))))
        got = json.loads(rows[-1])
        f = got["failure"]
        if f:
            return shared.reproduced("Supposition", st, text, func, spec, shared.candidates(f), f["outcome"])
        return shared.verdict("Supposition", st, spec, got, wanted, seconds, self.HOW)


BACKEND = Supposition()
