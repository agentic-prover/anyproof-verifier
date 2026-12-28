"""titanoboa's Hypothesis strategies on a Vyper function: more inputs than the language plug-in, and shrinking.

langplugins/vyper.py already runs the real function in py-evm on 200 generated inputs, attributes every
revert to the function or to a check of the compiler, and refuses a function that touches anything but its
arguments. This adapter keeps all of that: each input goes through the plug-in's own `execute` and
`verdict` (compiled once), so a clause and a revert mean the same here. What it adds:

  - inputs from titanoboa's strategies for the ABI types (boa.test.strategy) and Hypothesis's for strings
    and lists, together with the constants of the file; the smallest and largest values are run first;
  - up to EXAMPLES different inputs that count;
  - a failure is shrunk by Hypothesis, then run again alone by the plug-in's own test program.

The lower half of this file is a script for the Python that has vyper and titanoboa. Nothing is
downloaded and no node is asked: titanoboa's own environment is not used for the calls.
"""
import json
import os
import sys

EXAMPLES, SECONDS, SHRINK_SECONDS = 1000, 40, 10


def drive(path, out_path, root):
    """The script: run the campaign described in `path`, write its counters to `out_path`."""
    import time
    sys.path.insert(0, root)
    from ap.engine.langplugins import lua as exact, vyper as plug
    from boa.test import strategy
    from hypothesis import HealthCheck, Phase, assume, given, settings, strategies as st
    from vyper import compiler
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    shapes, params = meta["shapes"], meta["params"]
    real, made, work = compiler.compile_code, {}, os.path.dirname(out_path)

    def once(source, **how):                    # the plug-in compiles in every call of `execute`
        if source not in made:
            made[source] = real(source, **how)
        return made[source]
    compiler.compile_code = once
    trees = [plug.ast.parse(t, mode="eval").body for t in meta["requires"]]
    got = {"tried": 0, "unmet": 0, "declined": 0, "partial": 0, "full": 0, "flaky": 0, "late": False,
           "held": [0] * len(meta["ensures"])}
    seen, state = {}, {"end": time.time() + SECONDS, "error": None}
    one, rows = os.path.join(work, "one.json"), os.path.join(work, "one_rows.json")

    def step(case):
        """0: says nothing about the function, 1: returned and no clause failed, 3: failed."""
        key = json.dumps(case)
        if key in seen:
            return seen[key]
        got["tried"] += 1
        now = dict(zip(params, [plug.valued(v, s, exact) for v, s in zip(case, shapes)]))
        try:
            met = all(plug.fits(v, s) for v, s in zip(case, shapes)) and all(
                exact.truth(exact.evaluate(t, {"now": now, "old": now})) for t in trees)
        except (exact.NoValue, RecursionError):
            met = False
        if not met:
            got["unmet"] += 1
            seen[key] = 0
            return 0
        words = [plug.LANGUAGE.word(v, s) for v, s in zip(case, shapes)]
        with open(one, "w", encoding="utf-8") as fh:
            json.dump(dict(meta, cases=[(0, words)]), fh)
        plug.execute(one, rows)
        with open(rows, encoding="utf-8") as fh:
            back = json.load(fh)
        if back[0]["st"] == "declined":
            got["declined"] += 1
            seen[key] = 0
            return 0
        said = plug.verdict(back, dict(meta, cases=[(0, case)]), exact)
        if said["failure"]:
            got.setdefault("failure", {"first": case})
            got["failure"].update(inputs=case, told=said["failure"])
            seen[key] = 3
            return 3
        got["held"] = [a + b for a, b in zip(got["held"], said["held"])]
        got["full" if all(said["held"]) else "partial"] += 1
        seen[key] = 1
        return 1

    def ends(s, high):
        if s[0] == "int":
            return s[2] if high else s[1]
        if s[0] == "list":
            return [ends(s[1], high)] * (max(s[2], min(s[3], 32)) if high else s[2])
        if s[0] == "str":
            return "z" * min(s[1], 64) if high else ""
        return high if s[0] == "bool" else 1.0 if high else -1.0

    numbers = sorted({int(x) + d for x in plug.re.findall(r"(?<![\w.])\d{1,78}(?![\w.])", meta["source"]) for d in (-1, 0, 1)})[:150]

    def make(s):
        if s[0] == "int":
            near = [v for v in sorted({w for n in numbers for w in (n, -n)}, key=abs) if s[1] <= v <= s[2]] or [0]
            bits = (s[2] - s[1] + 1).bit_length() - 1
            small = st.integers(max(s[1], -20), min(s[2], 20))
            return st.one_of(small, strategy("%sint%d" % ("" if s[1] < 0 else "u", bits)), st.sampled_from(near))
        if s[0] == "bool":
            return strategy("bool")
        if s[0] == "dec":
            return st.integers(-10 ** 6, 10 ** 6).map(lambda v: v / 8)
        if s[0] == "str":
            return st.text(st.characters(min_codepoint=32, max_codepoint=126), max_size=min(s[1], 40))
        return st.lists(make(s[1]), min_size=s[2], max_size=max(s[2], min(s[3], 12)))

    @settings(max_examples=6 * EXAMPLES, database=None, deadline=None, derandomize=True,
              suppress_health_check=list(HealthCheck), phases=(Phase.generate, Phase.target, Phase.shrink))
    @given(st.tuples(*[make(s) for s in shapes]))
    def contract(values):
        case = list(values)
        if "failure" not in got and got["full"] >= EXAMPLES:
            return
        if time.time() > state["end"]:
            got["late"] = got["late"] or "failure" not in got
            assert seen.get(json.dumps(case)) != 3
            return
        before = "failure" in got
        r = step(case)
        if r == 3 and not before:
            state["end"] = time.time() + SHRINK_SECONDS
        assume(r != 0)
        assert r != 3

    try:
        for high in (False, True):
            if step([ends(s, high) for s in shapes]) == 3:
                break
        if "failure" not in got:
            try:
                contract()
            except Exception:
                if "failure" not in got:
                    raise
    except plug.Stop as e:
        got["error"] = str(e)
    except Exception as e:
        got["error"] = "%s: %s" % (type(e).__name__, " ".join(str(e).split())[:200])
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(got, fh)
    return 0


if __name__ == "__main__":
    sys.exit(drive(*sys.argv[1:4]))


import random                                       # noqa: E402
import subprocess                                   # noqa: E402
import tempfile                                     # noqa: E402

from .. import procs, backends, langtest                   # noqa: E402
from ..langplugins import vyper as plug             # noqa: E402
from . import jqwik as shared                       # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))


class Titanoboa(backends.Backend):
    name, langs, method, adapter = "titanoboa", ("vyper",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only (Hypothesis with titanoboa's strategies): the installed Vyper compiler, py-evm, and the "
             "clauses evaluated with exact numbers on what the real function returned; a revert by assert or raise is the "
             "function declining the input; a passing run says nothing about other inputs")
    install = "pip install vyper titanoboa in a virtual environment of its own; its vyper on the PATH"

    @staticmethod
    def python():
        exe = backends.find_tool("vyper")
        path = exe and os.path.join(os.path.dirname(os.path.realpath(exe)), "python")
        return path if path and os.path.exists(path) else None

    def detect(self):
        if not self.python():
            return None
        try:
            r = procs.call([self.python(), "-I", "-c", "import importlib.metadata as m; import eth, hypothesis; "
                                "print('titanoboa %s, hypothesis %s, vyper %s' % tuple(m.version(x) for x in "
                                "('titanoboa', 'hypothesis', 'vyper')))"], capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired):
            return None
        return r.stdout.strip()[:80] or None if r.returncode == 0 else None

    def check(self, text, lang, func, spec, options):
        if lang != "vyper" or not self.python():
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        rng = random.Random(20261227)
        try:            # the plug-in's own file for its EVM step; its cases are replaced in `drive`
            meta = json.loads(st.lang.harness(text, st.fn, [[langtest.make(k, rng, []) for k in st.kinds] for _ in range(100)],
                                              st.kinds, st.requires, st.ensures))
        except langtest.Unreadable as e:
            return shared.open_("not run: %s" % e)
        meta["requires"] = list(st.requires)
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            with open(os.path.join(work, "unit.json"), "w", encoding="utf-8") as fh:
                json.dump(meta, fh)
            env = {k: v for k, v in os.environ.items() if not k.endswith("_RPC_URL") and not k.startswith(("ETHERSCAN", "BOA_"))}
            r, why = shared.run([self.python(), "-I", os.path.abspath(__file__), os.path.join(work, "unit.json"),
                                 os.path.join(work, "result.json"), ROOT], SECONDS + 100, work,
                                dict(env, HOME=work, XDG_CACHE_HOME=work))
            got = shared.read(work)
        if r is None:
            return shared.open_("the Hypothesis run %s" % why)
        if got is None:
            return shared.open_("the Hypothesis run ended without a result: %s" % shared.last_words(r))
        if got.get("error"):
            return shared.open_("the Hypothesis run did not complete: %s" % got["error"])
        if got.get("failure"):
            return shared.reproduced("Hypothesis with titanoboa's strategies", st, text, func, spec,
                                     shared.candidates(got["failure"]), got["failure"]["told"]["outcome"])
        return shared.verdict("Hypothesis with titanoboa's strategies", st, spec, got, EXAMPLES, SECONDS,
                              "The smallest and largest integers were among the inputs; strings had at most 64 characters")


BACKEND = Titanoboa()
