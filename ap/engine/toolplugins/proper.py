"""PropEr: property-based testing with shrinking, for Erlang. A test, never a proof.

The program is the one the Erlang language plug-in runs for its own tester (RUNNER in langplugins/erlang.py): it
compiles the user's file unchanged, refuses it when the compiled code reaches outside the function, and calls the real
function in a process of its own. Only the table of cases is replaced: PropEr makes the arguments from the declared
types. For each input the Erlang side writes the arguments; this process answers whether they satisfy `requires`; the
real function is called and what it did is written; the plug-in's own `judge` decides, with exact integers and
fractions. PropEr is told the answer and shrinks by it. So a clause, a declined input and a refused file mean here
exactly what they mean to the plug-in. `Beam` below does this for streamdata.py too.

Integers have no largest value here. The generator mixes the tool's own small integers with the literals of the file
and, unless the function has a loop or calls itself (counting to 2^63 does not end), with values around 2^31, 2^63 and
beyond. The ends of a declared range are always among the values.

An input that does not satisfy `requires`, or that the function declines, is not counted. A call that meets a limit of
the runner (5 seconds, 256 MB) ends the run as inconclusive, unless a failure was already found.

PropEr is GPL-3 software; it is run as a separate program and no part of it is in AnyProof.
"""
import ast
import json
import os
import re
import select
import signal
import subprocess
import tempfile
import time

from .. import procs, backends, langtest
from ..langplugins import elixir, erlang

SEED, WANTED, SECONDS, SHRINK = 20261228, 200, 60, 6       # SHRINK: seconds after the first failure
EDGES = [2 ** 31 - 1, -2 ** 31, 2 ** 31, 2 ** 63 - 1, -2 ** 63, 2 ** 64]

# replaces the loop over the table of cases in the runner's main/0
ASK = r"""
    ap_tool:run(Job, fun(Case) -> one(Case, {Lang, Mod, F, Own, Raises, Null}) end),
    erlang:halt(0).

one(Case, Env) ->
    Io = group_leader(),
    ok = file:write(Io, [<<"Q ">>, enc([dec(X) || X <- Case], 0), $\n]),
    case answer(Io) of
        $y ->
            calls([{0, Case}], 1, Env, Io),
            case answer(Io) of $p -> pass; $f -> fail; $d -> unmet; _ -> erlang:halt(4) end;
        $n -> unmet;
        $e -> pass;           % enough inputs were run
        _ -> erlang:halt(4)
    end.

%% the first character of the next line of input (text or binary: Elixir switches the device to binaries)
answer(Io) ->
    case io:get_line(Io, "") of
        [C | _] -> C;
        <<C, _/binary>> -> C;
        _ -> none
    end.
"""

# a value of a declared type as a term for `dec` in the runner
CASES = r"""
to({int, _, _}, X) -> X;
to(bool, X) -> X;
to(float, X) -> <<B:64>> = <<(float(X)):64/float>>, {f, B};
to(number, X) when is_integer(X) -> X;
to(number, X) -> to(float, X);
to({text, K, _}, Xs) -> {K, Xs};
to({list, T, _}, Xs) -> {l, [to(T, X) || X <- Xs]}.

inside(V, Lo, Hi) -> (Lo =:= none orelse V >= Lo) andalso (Hi =:= none orelse V =< Hi).
"""

PROPER = r"""
-module(ap_tool).
-export([run/2]).

run(#{types := Ts, pool := Pool, tries := N}, One) ->
    Prop = proper:forall([gen(T, Pool) || T <- Ts], fun(Xs) ->
        case One([to(T, X) || {T, X} <- lists:zip(Ts, Xs)]) of
            pass -> true;
            fail -> false;
            unmet -> proper:implies(false, fun() -> true end)
        end end),
    proper:quickcheck(Prop, [quiet, {numtests, N}, {max_shrinks, 400}, {start_size, 1}, {max_size, 30}]).

gen({int, Lo, Hi}, Pool) ->
    Own = case {Lo, Hi} of
        {none, none} -> proper_types:integer();
        {none, _} -> proper_types:integer(inf, Hi);
        {_, none} -> proper_types:integer(Lo, inf);
        _ -> proper_types:integer(Lo, Hi)
    end,
    case [V || V <- Pool, inside(V, Lo, Hi)] ++ [V || V <- [Lo, Hi], V =/= none] of
        [] -> Own;
        Vs -> proper_types:frequency([{3, Own}, {1, proper_types:oneof(Vs)}])
    end;
gen(bool, _) -> proper_types:boolean();
gen(float, _) -> proper_types:float();
gen(number, _) -> proper_types:oneof([proper_types:float(), proper_types:integer()]);
gen({text, _, Some}, _) -> many(Some, proper_types:frequency([
    {6, proper_types:integer(32, 126)}, {1, proper_types:oneof([9, 10, 233, 955, 8364, 128512])}]));
gen({list, T, Some}, Pool) -> many(Some, gen(T, Pool)).

many(true, G) -> proper_types:non_empty(proper_types:list(G));
many(false, G) -> proper_types:list(G).
""" + CASES


def tame(L, text, fn):
    """Whether very large integers may be tried: the function has no loop and does not call itself."""
    lines, start = text.split("\n"), max(0, fn["line"] - 1)
    later = [f["line"] - 1 for f in L.functions(text) if f["line"] - 1 > start]
    code = L.mask("\n".join(lines[start:min(later) if later else len(lines)])) if hasattr(L, "mask") else elixir.mask(
        "\n".join(lines[start:min(later) if later else len(lines)]))
    rows = [x for x in code.split("\n") if not re.match(r"\s*(?:-spec|@spec)\b", x)]
    own = re.escape(fn["function"])
    heads = sum(1 for x in rows if re.match(r"\s*(?:defp?\s+)?%s\s*\(" % own, x))
    uses = len(re.findall(r"(?<![\w:.])%s\s*\(" % own, "\n".join(rows)))
    others = {f["function"] for f in L.functions(text)} - {fn["function"]}
    if L.name == "elixir":
        rows = [re.sub(r"\bdo\b", "", x) for x in rows]          # opens every body there, not a loop
    return uses <= heads and not langtest.LOOPS.search("\n".join(rows)) and not re.search(
        r"\blists:(?:seq|foldl|duplicate)|\b(?:Enum|Stream|List)\.|\.\.", "\n".join(rows)) and not any(
            re.search(r"(?<![\w:.])%s\s*\(" % re.escape(o), "\n".join(rows)) for o in others)


class Beam(backends.Backend):
    """One tool for one BEAM language. A subclass names the language, the tool's ebin folder and its driver module."""
    method, adapter, executes_code = backends.TESTING, True, True
    title, folder, driver, plug = "", "", "", None

    def ebin(self):
        """The folder with the tool's compiled modules, or None."""
        home = os.path.expanduser("~")
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(home, ".anyproof", "tools")]):
            d = os.path.join(base, self.folder, "ebin")
            if os.path.exists(os.path.join(d, self.probe)):
                return d
        return None

    def detect(self):
        d = self.ebin()
        if not d or any(not backends.find_tool(p) for p in self.plug.needs):
            return None
        try:
            with open(os.path.join(os.path.dirname(d), "VERSION"), encoding="utf-8") as fh:
                return "%s %s" % (self.title, fh.read().strip()[:20])
        except OSError:
            return "%s (version not recorded)" % self.title

    def plan(self, text, func, spec):
        """What the run needs, or None when the contract cannot be stated exactly."""
        L = self.plug
        if spec.get("raises") or any(re.search(p, text, re.M) for p in L.refuse):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        if fn is None or not fn["params"] or any(not t or L.kind(t) is None for _, t in fn["params"]):
            return None
        words = "|".join(sorted({w for w in erlang.WORDS_OF[L.name] if re.fullmatch(r"\w+", w)} | {"list", "nonempty_list"}))
        if re.search(r"(?m)^\s*(?:-|@)\s*(?:type|typep|opaque|nominal)\s*\(?\s*(?:%s)\b" % words, text):
            return None                 # the file gives a built-in type name a meaning of its own
        params, types = [p for p, _ in fn["params"]], [erlang.parse_type(t, L.name) for _, t in fn["params"]]
        if len(set(params)) != len(params):
            return None
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            meta = json.loads(L.harness(text, fn, [], [L.kind(t) for _, t in fn["params"]], req, ens))
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError, RecursionError):
            return None
        return dict(meta, fn=fn, trees=types, requires=req)

    @staticmethod
    def shape(t):
        """A parsed type as a term for the driver."""
        if t[0] == "int":
            return "{int,%s,%s}" % tuple("none" if x is None else str(x) for x in t[1:3])
        if t[0] == "text":
            return "{text,%s,%s}" % ("b" if t[1] == "binary" else "l", "true" if t[2] else "false")
        if t[0] == "list":
            return "{list,%s,%s}" % (Beam.shape(t[1]), "true" if t[2] else "false")
        return t[0]

    def check(self, text, lang, func, spec, options):
        if lang != self.plug.name or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        meta = self.plan(text, func, spec)
        if meta is None:
            return None                 # never check a different claim from the one written
        with tempfile.TemporaryDirectory() as d:
            try:
                return self.run(text, meta, spec, os.path.realpath(d), int(options.get("cases") or WANTED))
            except OSError as e:
                return {"status": "inconclusive", "reason": "%s could not run: %s" % (self.title, str(e)[:140])}

    def run(self, text, meta, spec, d, wanted):
        L, fn = self.plug, meta["fn"]
        # the runner, with this tool in place of its loop over the cases
        a, b = erlang.RUNNER.find('    {ok, Out} = file:open("ap_out.jsonl"'), erlang.RUNNER.find("\nstop(Format, Args) ->")
        if a < 0 or b < a or "\ncalls([{I, Case} | Rest], Left, Env, Out) ->" not in erlang.RUNNER:
            return {"status": "inconclusive", "reason": "%s: the runner of the %s plug-in has changed; this adapter must "
                                                        "be adapted to it" % (self.title, L.name)}
        literals = [int(x) for x in re.findall(r"(?<![\w.])\d{1,18}(?![\w.])", text)][:40]
        pool = sorted({v + k for v in literals for k in (-1, 0, 1)} | {0, 1, -1} | (set(EDGES) if tame(L, text, fn) else set()))
        job = meta["job"].rstrip()
        job = job[:job.rindex("}.")] + ", types => [%s], pool => [%s], tries => %d, seed => %d}.\n" % (
            ",".join(self.shape(t) for t in meta["trees"]), ",".join(map(str, pool)), wanted * self.TRIES, SEED)
        for name, body in (("source." + ("erl" if L.name == "erlang" else "ex"), text), ("ap_job.term", job),
                           ("ap_run.erl", erlang.RUNNER[:a] + ASK + erlang.RUNNER[b:]), ("ap_tool.erl", self.driver)):
            with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                fh.write(body)
        start = ('[begin {ok,M,B}=compile:file(F,[binary]),{module,M}=code:load_binary(M,F,B) end || F <- ["ap_tool","ap_run"]],'
                 'ap_run:main().')
        argv = [backends.find_tool("erl") or "erl", "-noshell", "-boot", "no_dot_erlang", "+S", "2:2", "+SDcpu", "1", "+SDio", "1",
                "+fnu"] + [x for p in L.libraries() + [self.ebin()] for x in ("-pa", p)] + ["-eval", start]
        with open(os.path.join(d, "err.txt"), "wb") as err:
            p = procs.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err, cwd=d,
                                 env=L.environment(d), start_new_session=True)
        try:
            got = self.talk(p, meta, wanted)
        finally:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            p.wait()
            p.stdin.close()
            p.stdout.close()
        told = os.path.join(d, "ap_stop.txt")
        if got["why"] == "ended" and os.path.exists(told):
            with open(told, encoding="utf-8", errors="replace") as fh:
                got["why"] = fh.read()
        elif got["why"] == "ended" and p.returncode not in (0, -signal.SIGKILL):
            with open(os.path.join(d, "err.txt"), encoding="utf-8", errors="replace") as fh:
                got["why"] = "the test program failed: %s" % " ".join((got["said"] + fh.read()).split())[:200]
        elif got["why"] == "ended":
            got["why"] = None
        return self.verdict(got, meta, spec, wanted)

    def talk(self, p, meta, wanted):
        """Answers the program until it ends. {"ran", "seen", "held", "declined", "unmet", "failure", "why", "said"}"""
        L, params = self.plug, meta["params"]
        need = [ast.parse(t, mode="eval").body for t in meta["requires"]]
        claims = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
        ret = erlang.parse_type(meta["ret"], L.name)
        out = {"ran": 0, "seen": set(), "held": [0] * len(claims), "declined": 0, "unmet": 0, "failure": None, "why": "ended",
               "said": ""}
        end, buf, case = time.time() + SECONDS, b"", None

        def say(word):
            try:
                p.stdin.write(word)
                p.stdin.flush()
            except OSError:
                pass            # the program has ended: the next read says so
        while True:
            while b"\n" not in buf:
                left = end - time.time()
                if left <= 0 or not select.select([p.stdout], [], [], left)[0]:
                    out["why"] = "the run did not finish in %d seconds" % SECONDS
                    return out
                more = os.read(p.stdout.fileno(), 65536)
                if not more:
                    p.wait()
                    return out
                buf += more
            line, buf = buf.split(b"\n", 1)
            line = line.strip()
            if line.startswith(b"Q "):
                if len(out["seen"]) >= wanted and not out["failure"]:
                    say(b"e\n")
                    continue
                try:
                    case = [erlang.as_type(erlang.decode(v, L.name), t) for v, t in zip(json.loads(line[2:]), meta["trees"])]
                    env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
                    met = all(erlang.fits(v, t) for v, t in zip(case, meta["trees"])) and all(
                        erlang.truth(erlang.evaluate(t, env)) for t in need)
                except (erlang.NoValue, RecursionError):
                    met = False
                out["unmet"] += not met
                say(b"y\n" if met else b"n\n")
            elif line.startswith(b'{"i":0,') and case is not None:
                got = erlang.judge(json.loads(line), dict(meta, lang=L.name, cases={"0": case}), claims, meta["trees"], ret)
                if got[0] == "stop":
                    out["why"] = got[1]
                    return out
                if got[0] == "declined":
                    out["declined"] += 1
                    say(b"d\n")
                elif got[0] == "fail":
                    # while the tool shrinks, the last input that failed is the smallest one it has
                    if not out["failure"]:
                        end = min(end, time.time() + SHRINK)
                    out["failure"] = {"case": case, "clause": got[1], "outcome": got[2]}
                    say(b"f\n")
                else:
                    if not out["failure"]:
                        out["ran"] += 1
                        out["seen"].add(repr(case))
                        for j, ok in enumerate(got[1]):
                            out["held"][j] += bool(ok)
                    say(b"p\n")
                case = None
            elif line:
                out["said"] += line.decode("utf-8", "replace")[:300] + " "

    def verdict(self, got, meta, spec, wanted):
        ens, f = spec.get("ensures", []), got["failure"]
        if f:
            j = f["clause"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": meta["fn"]["line"], "inputs": dict(zip(meta["params"], f["case"])),
                "what": ("ensures clause violated: %s (returns %s)" % (ens[j], f["outcome"]) if j >= 0 else f["outcome"])[:300],
                "reason": "found by %s after %d passing inputs and shrunk by it; not replayed by AnyProof" % (self.title, got["ran"])}]}
        if got["why"]:
            return {"status": "inconclusive", "reason": "%s: %s" % (self.title, " ".join(got["why"].split())[:300])}
        n = len(got["seen"])
        never = [c for c, k in zip(ens, got["held"]) if not k]
        if not n or never:
            return {"status": "inconclusive", "reason": "%s: %s" % (self.title, (
                "the ensures clause `%s` could not be evaluated on any input" % never[0] if n else
                "the function declined every input that satisfies the requires clauses" if got["declined"] else
                "no generated input satisfied the requires clauses"))}
        partly = ["`%s` on %d" % (c, k) for c, k in zip(ens, got["held"]) if k < got["ran"]]
        return {"status": "tested_no_violation", "examples": n, "declined": got["declined"],
                "reason": "%s ran the real function on %d distinct generated inputs that satisfy the requires clauses and no "
                          "ensures clause failed%s%s%s. This is a test, not a proof" % (
                              self.title, n, " (%d were asked for)" % wanted if n < wanted else "",
                              "; the function declined %d more" % got["declined"] if got["declined"] else "",
                              "; some clauses could be evaluated on part of the %d runs only: %s" % (
                                  got["ran"], ", ".join(partly)) if partly else "")}


class PropEr(Beam):
    name, langs = "proper", ("erlang",)
    title, folder, probe, driver, plug, TRIES = "PropEr", "proper", "proper.beam", PROPER, erlang.LANGUAGE, 3
    trust = ("generated inputs only: PropEr's generators for the declared types, the requires clauses used as a filter, and "
             "the clauses evaluated by AnyProof on what the real function returned; a passing run says nothing about other inputs")
    install = ("PropEr from hex.pm (package proper) or github.com/proper-testing/proper, its src/*.erl compiled with erlc into "
               "~/.anyproof/tools/proper/ebin")


BACKEND = PropEr()
