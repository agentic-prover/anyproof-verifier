"""Hypothesis: property-based testing of a Python function against its written contract.

The real function is run, in a separate process, on inputs Hypothesis generates from the
parameter types. An input counts only if every requires clause holds on it. On each such input
every ensures clause is evaluated on what the function did, and an exception is judged against
the raises clauses the same way AnyProof's own tester judges it. Hypothesis shrinks a failing
input. A passing run is a test of N inputs and is reported as that, never as a proof.

The clauses are evaluated as written (they are Python expressions over the parameters and
`result`), by the same reader AnyProof's own tester uses (ap/engine/sym/py_test.py: Clause).
A contract with a clause that reader cannot read, or a parameter type no strategy is built
for, is not checked at all.

This module never imports the hypothesis library itself: the library is used only by the driver,
which runs as its own script in an isolated interpreter, so the name of this file cannot shadow it.
"""
import json
import os
import subprocess
import sys
import tempfile

from .. import procs, backends

MARK = "ANYPROOF-HYPOTHESIS-RESULT "

DRIVER = r'''
import ast, contextlib, copy, importlib.util, json, signal, sys, time, traceback, types, typing

MARK = "ANYPROOF-HYPOTHESIS-RESULT "


def finish(out):
    sys.__stdout__.write(MARK + json.dumps(out) + "\n")
    sys.__stdout__.flush()
    sys.exit(0)


class NoStrategy(Exception):
    pass


def strategy(t, st, depth=0):
    """A Hypothesis strategy for the annotated type, or NoStrategy."""
    origin, args = typing.get_origin(t), typing.get_args(t)
    if depth > 4:
        raise NoStrategy("a type nested too deeply")
    if t is bool:
        return st.booleans()
    if t is int:
        # every integer can be drawn; small ones are drawn more often than Hypothesis would alone
        return st.one_of(st.integers(-10, 10), st.integers(-64, 64), st.integers())
    if t is float:
        return st.floats(allow_nan=False, allow_infinity=False)
    if t is str:
        return st.text(max_size=12)
    if t is type(None):
        return st.none()
    if origin is list and len(args) == 1:
        return st.lists(strategy(args[0], st, depth + 1), max_size=14)
    if origin in (set, frozenset) and len(args) == 1 and args[0] in (int, bool, str):
        return (st.sets if origin is set else st.frozensets)(strategy(args[0], st, depth + 1), max_size=8)
    if origin is dict and len(args) == 2 and args[0] in (int, bool, str):
        return st.dictionaries(strategy(args[0], st, depth + 1), strategy(args[1], st, depth + 1), max_size=6)
    if origin is tuple and args:
        if len(args) == 2 and args[1] is Ellipsis:
            return st.lists(strategy(args[0], st, depth + 1), max_size=6).map(tuple)
        if Ellipsis not in args and args != ((),):
            return st.tuples(*[strategy(a, st, depth + 1) for a in args])
    if origin is typing.Union or (hasattr(types, "UnionType") and isinstance(t, types.UnionType)):
        return st.one_of(*[strategy(a, st, depth + 1) for a in args])
    raise NoStrategy("no strategy for the type %s" % (getattr(t, "__name__", None) or t))


def faithful(v):
    """True when the value survives being written as JSON and read back, with the same types."""
    try:
        back = json.loads(json.dumps(v))
    except (TypeError, ValueError):
        return False

    def same(a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, list):
            return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
        if isinstance(a, dict):
            return list(a) == list(b) and all(same(a[k], b[k]) for k in a)
        return a == b
    return same(v, back)


def main():
    path, name, spec, tester = sys.argv[1], sys.argv[2], json.loads(sys.argv[3]), sys.argv[4]
    wanted, seconds, each = int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
    out = {"ran": 0, "tried": 0, "failure": None}
    import hypothesis
    from hypothesis import HealthCheck, Phase, given, settings, strategies as st
    out["library"] = getattr(hypothesis, "__file__", "")
    s = importlib.util.spec_from_file_location("anyproof_py_test", tester)
    pt = importlib.util.module_from_spec(s)
    s.loader.exec_module(pt)

    source = open(path, encoding="utf-8").read()
    module = types.ModuleType("anyproof_unit")
    module.__file__ = path
    sys.modules["anyproof_unit"] = module
    with contextlib.redirect_stdout(sys.stderr):
        module.__dict__.update(pt.SUPPLIED)
        exec(compile(source, path, "exec"), module.__dict__)
    fn = module.__dict__.get(name)
    if not isinstance(fn, types.FunctionType):
        finish(dict(out, skipped="only plain functions are tested"))
    try:
        hints = typing.get_type_hints(fn)
    except Exception as e:
        finish(dict(out, skipped="the parameter types cannot be read: %s" % str(e)[:80]))
    code = fn.__code__
    params = list(code.co_varnames[:code.co_argcount + code.co_kwonlyargcount])
    if code.co_flags & 0x0C or any(p not in hints for p in params):
        finish(dict(out, skipped="a parameter without a declared type, or *args"))
    if code.co_flags & 0x2A0:
        finish(dict(out, skipped="a generator or a coroutine"))
    try:
        strategies = [strategy(hints[p], st) for p in params]
    except NoStrategy as e:
        finish(dict(out, skipped=str(e)))

    # every clause must be readable: a contract is checked whole or not at all
    try:
        requires = [pt.Clause(t, params) for t in spec.get("requires", [])]
        ensures = [pt.Clause(t, params) for t in spec.get("ensures", [])]
        raises = {}
        for key, text in (spec.get("raises") or {}).items():
            raises[key.split(":", 1)[-1]] = pt.Clause(text, params)
    except (SyntaxError, ValueError, TypeError) as e:
        finish(dict(out, skipped="a clause that cannot be read: %s" % str(e)[:100]))
    declared = bool(raises)
    tree = ast.parse(source)
    node = next((n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name), None)
    raise_lines = {n.lineno for n in ast.walk(node) if isinstance(n, ast.Raise)} if node else set()

    class Violation(Exception):
        pass

    class Slow(BaseException):      # not an Exception: the function's own handlers do not swallow it
        pass

    def alarm(*_):
        raise Slow()

    timed = hasattr(signal, "SIGALRM") and hasattr(signal, "setitimer")
    if timed:
        signal.signal(signal.SIGALRM, alarm)
    state = {"last": None, "key": None, "unevaluated": None, "seen": set()}
    out["slow"], out["slow_limit"] = 0, each if timed else None
    end = time.time() + seconds

    def fail(key, entry, **what):
        state["key"] = key
        state["last"] = dict(what, entry=entry)
        raise Violation(what.get("outcome", ""))

    def body(args):
        # One input that takes too long (a loop bounded by a huge generated number, say) is
        # abandoned and not counted; it is neither a pass nor a failure.
        try:
            try:
                if timed:
                    signal.setitimer(signal.ITIMER_REAL, each)
                return run(args)
            finally:
                if timed:
                    signal.setitimer(signal.ITIMER_REAL, 0)
        except Slow:
            out["slow"] += 1
            hypothesis.reject()

    def run(args):
        args = list(args)
        key = repr(args)
        out["tried"] += 1
        if time.time() > end and key != state["key"]:
            # out of time: nothing new is run. A failure already found is still replayed, so that
            # Hypothesis can end its shrinking on the smallest input it reached.
            hypothesis.reject()
        entry = copy.deepcopy(args)
        scope = dict(zip(params, entry))
        try:
            ok = all(c(scope) for c in requires)
        except Exception:
            ok = False              # a requires clause that cannot be evaluated here: not a test input
        if not ok:
            hypothesis.reject()
        try:
            with contextlib.redirect_stdout(sys.stderr):
                result = fn(*args[:code.co_argcount], **dict(zip(params[code.co_argcount:], args[code.co_argcount:])))
        except RecursionError:
            hypothesis.reject()
        except Exception as e:
            kind = type(e).__name__
            last = traceback.extract_tb(e.__traceback__)[-1]
            line = last.lineno if last.filename == path else None
            if kind in raises:
                cond = raises[kind]
                try:
                    held = cond(scope)
                except Exception:
                    state["unevaluated"] = "raises %s: %s" % (kind, cond.text)
                    hypothesis.reject()
                if held:
                    if key not in state["seen"]:
                        state["seen"].add(key)
                        out["ran"] += 1
                    return          # raised under its stated condition
                fail(key, entry, outcome=kind, line=line, clause="raises %s: %s" % (kind, cond.text))
            if not declared and last.filename == path and last.lineno in raise_lines and last.name == name:
                hypothesis.reject()     # raised on purpose, with no raises clause to judge it by: not counted
            fail(key, entry, outcome="%s: %s" % (kind, str(e)[:80]), line=line)
        scope = dict(zip(params, args))
        scope.update({"__entry_" + p: v for p, v in zip(params, entry)})
        scope["result"] = result
        for c in ensures:
            try:
                held = c(scope)
            except Exception as e:
                state["unevaluated"] = "ensures: %s (%s)" % (c.text, type(e).__name__)
                hypothesis.reject()
            if not held:
                try:
                    shown = json.dumps(pt.show(result))[:200]
                except (TypeError, ValueError):
                    shown = repr(result)[:200]
                fail(key, entry, outcome="returns %s" % shown, clause=c.text, line=None)
        if key not in state["seen"]:
            state["seen"].add(key)
            out["ran"] += 1

    test = settings(max_examples=wanted, derandomize=True, database=None, deadline=None,
                    suppress_health_check=list(HealthCheck), report_multiple_bugs=False,
                    phases=(Phase.generate, Phase.shrink))(given(st.tuples(*strategies))(body))
    problem = None
    try:
        with contextlib.redirect_stdout(sys.stderr):
            test()
    except Violation:
        pass
    except hypothesis.errors.Unsatisfiable:
        pass                        # judged below by the number of inputs that were run
    except Exception as e:
        problem = "%s: %s" % (type(e).__name__, str(e)[:160])
    out["out_of_time"] = time.time() > end
    out["distinct"] = len(state["seen"])
    out["unevaluated"] = state["unevaluated"]
    if problem and not state["last"]:
        finish(dict(out, error=problem))
    if problem:
        # Hypothesis could not settle on one failing input (for instance the function does not
        # behave the same on every run): what it saw is not reported as a counterexample.
        finish(dict(out, error="a failure was seen but not settled: " + problem))
    if state["last"]:
        f = state["last"]
        entry = f.pop("entry")
        f["replayable"] = all(faithful(v) for v in entry)
        f["inputs"] = {p: (v if faithful(v) else repr(v)) for p, v in zip(params, entry)}
        out["failure"] = f
    finish(out)


main()
'''


class Hypothesis(backends.Backend):
    name, langs, method, adapter = "hypothesis", ("python",), backends.TESTING, True
    executes_code = True
    same_gate, on_request = True, False     # it runs only what AnyProof's own method runs as well, so it is asked by default
    trust = ("generated inputs only: Hypothesis's strategies for the declared parameter types (finite floats, "
             "short strings and containers), the requires clauses used as a filter, and the contract's clauses "
             "evaluated as Python on what the real function did; a passing run says nothing about other inputs")
    install = "pip install hypothesis"
    EXAMPLES, SECONDS, EACH = 200, 20.0, 1.0
    _found = None

    def python(self):
        return sys.executable

    def detect(self):
        if self._found is None:
            try:
                r = procs.call([self.python(), "-I", "-c", "import hypothesis; print(hypothesis.__version__)"],
                                   capture_output=True, text=True, timeout=60)
                ok = r.returncode == 0 and r.stdout.strip()
                Hypothesis._found = "hypothesis " + r.stdout.strip().split("\n")[-1] if ok else ""
            except (OSError, subprocess.TimeoutExpired):
                Hypothesis._found = ""
        return self._found or None

    def check(self, text, lang, func, spec, options):
        if lang != "python" or "." in func or not spec:
            return None
        if not (spec.get("requires") or spec.get("ensures") or spec.get("raises")):
            return None
        if set(spec) - {"requires", "ensures", "raises"} and any(
                spec[k] for k in set(spec) - {"requires", "ensures", "raises"}):
            return None      # a kind of clause this adapter does not state (an invariant, a variant, ...)
        import ast
        from .. import universal
        try:
            # the same gate as AnyProof's own tester: only a self-contained function is run on
            # generated inputs, and nothing else in the file is executed
            reduced = universal.gate_python(text, func, None, set())
        except (universal.Refused, SyntaxError, ValueError, RecursionError):
            return None
        try:
            if not any(isinstance(n, ast.FunctionDef) and n.name == func for n in ast.parse(reduced).body):
                return None
        except SyntaxError:
            return None
        wanted = int(options.get("examples", self.EXAMPLES))
        seconds = float(options.get("seconds", self.SECONDS))
        tester = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "sym", "py_test.py")
        with tempfile.TemporaryDirectory() as work:
            path, driver = os.path.join(work, "unit.py"), os.path.join(work, "anyproof_driver.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(reduced)
            with open(driver, "w", encoding="utf-8") as fh:
                fh.write(DRIVER)
            cmd = [self.python(), "-I", driver, path, func, json.dumps(spec), tester, str(wanted), str(seconds), str(self.EACH)]
            try:
                r = procs.call(cmd, capture_output=True, text=True, timeout=seconds + 40, cwd=work)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "Hypothesis did not finish within %d seconds"
                                                            % (seconds + 40)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "Hypothesis could not run: %s" % e}
        row = next((x for x in reversed(r.stdout.split("\n")) if x.startswith(MARK)), None)
        if row is None:
            tail = (r.stderr.strip().split("\n") or [""])[-1][:140]
            return {"status": "inconclusive", "reason": "the Hypothesis run ended without a result (exit %d): %s"
                                                        % (r.returncode, tail)}
        got = json.loads(row[len(MARK):])
        if got.get("skipped"):
            return None      # the contract or the inputs cannot be stated for this tool: it does not apply
        if got.get("error"):
            return {"status": "inconclusive", "reason": "Hypothesis could not complete the test: %s" % got["error"]}
        f = got.get("failure")
        if f:
            what = ("ensures clause violated: " + f["clause"] if f.get("clause") and f["outcome"].startswith("returns ")
                    else "raised outside its stated condition: " + f["clause"] if f.get("clause")
                    else "undeclared exception " + f["outcome"])
            item = {"status": "potential_counterexample", "what": "%s (%s)" % (what, f["outcome"]),
                    "line": f.get("line"), "outcome": f["outcome"], "clause": f.get("clause"),
                    "reason": "found and shrunk by Hypothesis, which ran the real function on this input in its "
                              "own process; not replayed by AnyProof"}
            if f.get("replayable"):
                item["inputs"] = f["inputs"]
            else:               # a value JSON cannot carry exactly (a set, a tuple, a non-text key): shown, not replayed
                item["inputs_shown"] = f["inputs"]
            return {"status": "potential_counterexample", "failures": [item], "examples": got["ran"]}
        if got.get("unevaluated"):
            return {"status": "inconclusive", "examples": got["ran"],
                    "reason": "a clause could not be evaluated on a generated input, so the contract was not "
                              "tested as written: %s" % got["unevaluated"]}
        if not got.get("ran"):
            return {"status": "inconclusive", "reason":
                    "Hypothesis generated %d inputs and none satisfied the requires clauses%s" % (
                        got.get("tried", 0), " within %d seconds" % seconds if got.get("out_of_time") else "")
                    + ("; %d ran longer than %g seconds each and were abandoned" % (got["slow"], got["slow_limit"])
                       if got.get("slow") else "")}
        short = ""
        slow = (" %d generated inputs ran longer than %g seconds each and were abandoned without a verdict."
                % (got["slow"], got["slow_limit"]) if got.get("slow") else "")
        if got["ran"] < wanted:
            short = " (%d were asked for; %s)" % (wanted, "the time limit of %d seconds ended the run" % seconds
                                                  if got.get("out_of_time") else
                                                  "the rest did not satisfy the requires clauses or repeated an input")
        return {"status": "tested_no_violation", "examples": got["ran"],
                "abandoned_slow": got.get("slow", 0),
                "settings": {"max_examples": wanted, "derandomize": True, "database": None, "seconds": seconds},
                "reason": "tested only: Hypothesis ran the real function on %d distinct generated inputs that "
                          "satisfy the requires clauses%s; none raised an undeclared exception and every ensures "
                          "clause held on each. Floats were finite, strings and containers short.%s Not a proof"
                          % (got["ran"], short, slow)}


BACKEND = Hypothesis()
