"""Atheris: coverage-guided fuzzing of a Python function against its written contract (libFuzzer for Python).

The driver is the one of hypothesis.py with another source of inputs: the same reduced file, the same reader of
clauses, the same judgement of results and exceptions, word for word (the text is taken from there). Here the function
and its helpers are instrumented by Atheris, so an input that reaches a new branch or gets closer to a comparison is
kept and changed further. The bytes libFuzzer makes are decoded to values of the declared types.

Integers have no largest value in Python. A decoded one is small, or fills 4, 8 or 17 bytes, or is a literal of the file
or an end of the 32-bit and 64-bit ranges. One call that takes over a quarter of a second is abandoned and not counted.

libFuzzer does not shrink; a failing input is made smaller here by simple steps, each of which must fail again.
Atheris has its own environment, and the function runs in that environment's Python.
"""
import ast
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends
from . import hypothesis as shared

MARK = shared.MARK

DECODE = r'''
def strategy(t, st, depth=0):
    """A function that reads a value of the annotated type from Atheris's data provider, or NoStrategy."""
    origin, args = typing.get_origin(t), typing.get_args(t)
    if depth > 4:
        raise NoStrategy("a type nested too deeply")
    many = lambda f, item, n: [item(f) for _ in range(f.ConsumeIntInRange(0, n))]
    if t is bool:
        return lambda f: f.ConsumeBool()
    if t is int:
        def whole(f):
            if SLOW[0] >= 3:        # calls ran too long, most often a loop that counts to the input: stay near zero
                return f.ConsumeIntInRange(-64, 64)
            how = f.ConsumeIntInRange(0, 9)
            return (f.ConsumeIntInRange(-64, 64) if how < 4 else f.ConsumeInt(4) if how < 6 else f.ConsumeInt(8) if how == 6
                    else f.ConsumeInt(17) if how == 7 else f.PickValueInList(POOL))
        return whole
    if t is float:
        return lambda f: f.ConsumeRegularFloat() if f.ConsumeBool() else f.ConsumeIntInRange(-1000, 1000) / 8
    if t is str:
        return text
    if t is type(None):
        return lambda f: None
    if origin is list and len(args) == 1:
        item = strategy(args[0], st, depth + 1)
        return lambda f: many(f, item, 8)
    if origin in (set, frozenset) and len(args) == 1 and args[0] in (int, bool, str):
        item = strategy(args[0], st, depth + 1)
        return lambda f: origin(many(f, item, 8))
    if origin is dict and len(args) == 2 and args[0] in (int, bool, str):
        k, v = strategy(args[0], st, depth + 1), strategy(args[1], st, depth + 1)
        return lambda f: dict(many(f, lambda g: (k(g), v(g)), 6))
    if origin is tuple and args:
        if len(args) == 2 and args[1] is Ellipsis:
            item = strategy(args[0], st, depth + 1)
            return lambda f: tuple(many(f, item, 6))
        if Ellipsis not in args and args != ((),):
            items = [strategy(a, st, depth + 1) for a in args]
            return lambda f: tuple(i(f) for i in items)
    if origin is typing.Union or (hasattr(types, "UnionType") and isinstance(t, types.UnionType)):
        items = [strategy(a, st, depth + 1) for a in args]
        return lambda f: items[f.ConsumeIntInRange(0, len(items) - 1)](f)
    raise NoStrategy("no values can be decoded for the type %s" % (getattr(t, "__name__", None) or t))


def text(f):
    if f.ConsumeBool():
        return f.ConsumeUnicodeNoSurrogates(12)
    return "".join(chr(f.ConsumeIntInRange(32, 126)) for _ in range(f.ConsumeIntInRange(0, 12)))


def smaller(v):
    """Simpler values of the same type, simplest first."""
    if type(v) is bool:
        return [False] if v else []
    if type(v) is int:
        near = [0, v // 2 if v > 0 else -(-v // 2), v - 1 if v > 0 else v + 1]
        return [x for x in dict.fromkeys(near) if abs(x) < abs(v)] + ([-v] if v < 0 else [])
    if type(v) is float:
        return [x for x in (0.0, 1.0, float(int(v))) if abs(x) < abs(v)]
    if type(v) in (str, list, tuple):
        out = [v[:0], v[:len(v) // 2], v[len(v) // 2:]] if len(v) > 1 else []
        out += [v[:i] + v[i + 1:] for i in range(len(v))]
        if type(v) is not str:
            out += [v[:i] + type(v)([x]) + v[i + 1:] for i in range(len(v)) for x in smaller(v[i])]
        return out
    if type(v) is dict:
        return [{k: x for k, x in v.items() if k != gone} for gone in v]
    if type(v) in (set, frozenset):
        return [v - {x} for x in v]
    return []

'''

FUZZ = r'''
    def once(args):
        """Whether the input breaks the contract."""
        try:
            body(args)
        except Violation:
            return True
        except hypothesis.Rejected:
            pass
        return False

    def report():
        out["out_of_time"] = time.time() > stop
        out["distinct"] = len(state["seen"])
        out["unevaluated"] = state["unevaluated"]
        if state["last"]:
            f = state["last"]
            entry = f.pop("entry")
            f["replayable"] = all(faithful(v) for v in entry)
            f["inputs"] = {p: (v if faithful(v) else repr(v)) for p, v in zip(params, entry)}
            out["failure"] = f
        finish(out)

    def one(data):
        nonlocal end
        if len(state["seen"]) >= wanted or time.time() > stop:
            report()
        SLOW[0] = state.get("slow", 0) or out.get("slow", 0)
        f = atheris.FuzzedDataProvider(data)
        args = tuple(s(f) for s in strategies)
        if not once(args):
            return
        # smaller inputs that fail too; state["last"] always holds one that did
        end, best, moved = time.time() + 60, state["last"], True
        limit = time.time() + 4
        while moved:
            moved = False
            now = best["entry"]
            for i in range(len(now)):
                for v in smaller(now[i]):
                    if time.time() > limit:
                        break
                    if once(copy.deepcopy(tuple(now[:i]) + (v,) + tuple(now[i + 1:]))):
                        best, moved = state["last"], True
                        break
                if moved:
                    break
        state["last"] = best
        report()

    for f in list(module.__dict__.values()):
        if isinstance(f, types.FunctionType) and f.__module__ == "anyproof_unit":
            atheris.instrument_func(f)
    atheris.Setup([sys.argv[0], "-seed=%d" % SEED, "-timeout=0", "-max_len=512", "-len_control=0", "-detect_leaks=0",
                   "-verbosity=0", "-runs=-1", "-use_value_profile=1"], one, enable_python_coverage=True)
    stop = end
    end += 60
    # a handler of libFuzzer's own must not take the place of ours
    if timed:
        signal.signal(signal.SIGALRM, alarm)
    atheris.Fuzz()


main()
'''


def driver(pool, seed, supplied):
    """The Hypothesis driver with Atheris as the source of inputs, or None when that driver has changed."""
    text = shared.DRIVER
    swaps = [('    import hypothesis\n    from hypothesis import HealthCheck, Phase, given, settings, strategies as st\n'
              '    out["library"] = getattr(hypothesis, "__file__", "")\n',
              "    import atheris\n    hypothesis, st = Reject, None\n"),
             ("    sys.exit(0)\n", "    sys.stderr.flush()\n    os._exit(0)\n"),
             ("import ast, contextlib,", "import os, ast, contextlib,"),
             # the names the gate accepts only where the file imports them from these modules, and then leaves to the runner
             ("    module.__file__ = path\n", "    module.__file__ = path\n    for space, given in %r:\n"
              "        module.__dict__.update((k, getattr(importlib.import_module(space), k)) for k in given)\n" % (supplied,)),
             ("\ndef faithful(v):", DECODE + "\ndef faithful(v):"),
             ("\nclass NoStrategy(Exception):", "\nPOOL, SEED, SLOW = %r, %d, [0]\n\n\nclass Reject:\n    class Rejected(Exception):\n        pass\n\n"
              "    @staticmethod\n    def reject():\n        raise Reject.Rejected()\n\n\nclass NoStrategy(Exception):" % (pool, seed))]
    for old, new in swaps:
        if text.count(old) != 1:
            return None
        text = text.replace(old, new)
    cut = text.find("\n    test = settings(")
    return text[:cut] + FUZZ if cut > 0 and "hypothesis." not in re.sub(r"hypothesis\.reject\(\)", "", text[text.find("def main"):cut]) else None


class Atheris(backends.Backend):
    name, langs, method, adapter = "atheris", ("python",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: libFuzzer's bytes decoded to values of the declared parameter types, guided by the "
             "branches and comparisons the function executed, the requires clauses used as a filter, and the contract's "
             "clauses evaluated as Python on what the real function did; a passing run says nothing about other inputs")
    install = "python -m venv ~/.anyproof/tools/atheris/venv, then pip install atheris in it (Linux wheels on PyPI)"
    EXAMPLES, SECONDS, EACH, SEED = 50000, 10.0, 0.25, 20261228
    _found = None

    def python(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            exe = os.path.join(base, "atheris", "venv", "bin", "python")
            if os.path.exists(exe):
                return exe
        return None

    def detect(self):
        if self._found is None:
            Atheris._found = ""
            exe = self.python()
            try:
                r = exe and procs.call([exe, "-I", "-c", "import atheris, importlib.metadata as m; print(m.version('atheris'))"],
                                           capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
                if r and r.returncode == 0 and r.stdout.strip():
                    Atheris._found = "atheris " + r.stdout.strip().split("\n")[-1]
            except (OSError, subprocess.TimeoutExpired):
                pass
        return self._found or None

    def check(self, text, lang, func, spec, options):
        if lang != "python" or "." in func or not spec or any(v for k, v in spec.items() if k not in ("requires", "ensures", "raises")):
            return None
        if not any(spec.get(k) for k in ("requires", "ensures", "raises")):
            return None
        from .. import names, universal
        try:
            # the gate of AnyProof's own tester: only a self-contained function is run on generated inputs
            reduced = universal.gate_python(text, func, None, set())
            tree = ast.parse(reduced)
            if names.python(ast.parse(text), tree.body) or not any(
                    isinstance(n, ast.FunctionDef) and n.name == func for n in tree.body):
                return None
        except (universal.Refused, SyntaxError, ValueError, RecursionError):
            return None
        literals = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) is int and abs(n.value) < 2 ** 70]
        pool = sorted({v + k for v in literals[:30] for k in (-1, 0, 1)} | {0, 1, -1, 2 ** 31 - 1, 2 ** 31, -2 ** 31, 2 ** 53 + 1,
                                                                            2 ** 63 - 1, 2 ** 63, -2 ** 63})
        made = driver(pool, self.SEED, sorted((m, sorted(k)) for m, k in universal.INJECTED.items()))
        if made is None:
            return {"status": "inconclusive", "reason": "Atheris: the driver in hypothesis.py has changed; this adapter must be adapted to it"}
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), float(options.get("seconds", self.SECONDS))
        tester = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "sym", "py_test.py")
        with tempfile.TemporaryDirectory() as work:
            path, script = os.path.join(work, "unit.py"), os.path.join(work, "anyproof_driver.py")
            for name, body in ((path, reduced), (script, made)):
                with open(name, "w", encoding="utf-8") as fh:
                    fh.write(body)
            try:
                r = procs.call([self.python(), "-I", script, path, func, json.dumps(spec), tester, str(wanted), str(seconds),
                                    str(self.EACH)], capture_output=True, text=True, errors="replace", timeout=seconds + 60,
                                   cwd=work, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "Atheris did not finish within %d seconds" % (seconds + 60)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "Atheris could not run: %s" % e}
        row = next((x for x in reversed(r.stdout.split("\n")) if x.startswith(MARK)), None)
        if row is None:
            tail = [x for x in r.stderr.strip().split("\n") if x.strip()][-1:] or [""]
            return {"status": "inconclusive", "reason": "the Atheris run ended without a result (exit %d): %s" % (r.returncode, tail[0][:160])}
        return self.verdict(json.loads(row[len(MARK):]), seconds)

    def verdict(self, got, seconds):
        if got.get("skipped"):
            return None                 # the contract or the inputs cannot be stated for this tool
        n, f = got.get("distinct", 0), got.get("failure")
        if f:
            what = ("ensures clause violated: " + f["clause"] if f.get("clause") and f["outcome"].startswith("returns ")
                    else "raised outside its stated condition: " + f["clause"] if f.get("clause")
                    else "undeclared exception " + f["outcome"])
            item = {"status": "potential_counterexample", "what": "%s (%s)" % (what, f["outcome"]), "line": f.get("line"),
                    "outcome": f["outcome"], "clause": f.get("clause"),
                    "reason": "found by Atheris after %d passing inputs, in its own process; not replayed by AnyProof" % n}
            item["inputs" if f.get("replayable") else "inputs_shown"] = f["inputs"]
            return {"status": "potential_counterexample", "failures": [item], "examples": n}
        if got.get("unevaluated"):
            return {"status": "inconclusive", "examples": n, "reason": "a clause could not be evaluated on a generated input, so "
                    "the contract was not tested as written: %s" % got["unevaluated"]}
        slow = "; %d ran longer than %g seconds each and were abandoned without a verdict%s" % (
            got["slow"], got["slow_limit"], ", and later integers were kept between -64 and 64" if got["slow"] >= 3 else "") if got.get("slow") else ""
        if not n:
            return {"status": "inconclusive", "reason": "Atheris made %d inputs and none was run to a verdict: they do not satisfy the "
                                                        "requires clauses%s" % (got.get("tried", 0), slow)}
        return {"status": "tested_no_violation", "examples": n, "abandoned_slow": got.get("slow", 0),
                "reason": "tested only: Atheris ran the real function on %d distinct inputs that satisfy the requires clauses%s, "
                          "guided by coverage; none raised an undeclared exception and every ensures clause held on each%s. "
                          "Not a proof" % (n, " in %d seconds" % seconds if got.get("out_of_time") else "", slow)}


BACKEND = Atheris()
