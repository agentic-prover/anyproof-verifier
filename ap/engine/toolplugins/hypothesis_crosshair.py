"""hypothesis-crosshair: CrossHair as the backend of Hypothesis, for a Python function and its written contract.

Two processes, both in the environment the package is installed in:

1. Hypothesis draws the arguments with `backend="crosshair"`: they are symbolic, the requires clauses, the real function and the
   ensures clauses run on them, and the solver picks a branch at each condition. At the end of each path the arguments
   CrossHair settled on are written down as plain values. No verdict of this process is used, not even a failure.
2. Each written input is given to the real function in a plain interpreter, and the clauses are evaluated there, by the judging
   code of hypothesis.py. Its answer is the only one that is reported.

So the result is a test on concrete inputs (one for each explored path, at most), and is reported as that. CrossHair can also say that
no path is left. Within the sizes that are drawn that would be a bounded result, but it rests on CrossHair's models of Python's
types; it is mentioned in the reason and changes nothing. deal.py uses the second process too.
"""
import ast
import json
import os
import re
import subprocess
import sys
import tempfile

from .. import backends, procs
from . import hypothesis as plain

MARK = plain.MARK

# what both programs start with: the function, its parameter types and its clauses; ends at once when they cannot be read
START = r'''
import ast, contextlib, importlib.util, json, sys, time, types, typing

MARK = "ANYPROOF-HYPOTHESIS-RESULT "


def finish(out):
    sys.__stdout__.write(MARK + json.dumps(out) + "\n")
    sys.__stdout__.flush()
    sys.exit(0)


@STRATEGY@

path, name, spec, tester = sys.argv[1], sys.argv[2], json.loads(sys.argv[3]), sys.argv[4]
wanted, seconds = int(sys.argv[5]), float(sys.argv[6])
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
    finish({"skipped": "only plain functions are tested"})
try:
    hints = typing.get_type_hints(fn)
except Exception as e:
    finish({"skipped": "the parameter types cannot be read: %s" % str(e)[:80]})
params = list(fn.__code__.co_varnames[:fn.__code__.co_argcount])
if fn.__code__.co_kwonlyargcount or fn.__code__.co_flags & 0x2AC or any(p not in hints for p in params) or not params:
    finish({"skipped": "a parameter without a declared type, no parameters, *args, a generator or a coroutine"})
try:
    requires = [pt.Clause(t, params) for t in spec.get("requires", [])]
    ensures = [pt.Clause(t, params) for t in spec.get("ensures", [])]
except (SyntaxError, ValueError, TypeError) as e:
    finish({"skipped": "a clause that cannot be read: %s" % str(e)[:100]})
inputs = []


def keep(args):
    """The arguments as text that reads back as the same values; others (a set, a number that is not finite) are left out."""
    text = repr(args)
    try:
        if len(text) < 100000 and repr(ast.literal_eval(text)) == text and text not in inputs:
            inputs.append(text)
    except (ValueError, SyntaxError, MemoryError, RecursionError):
        pass
'''

EXPLORE = START + r'''

import copy
from hypothesis import HealthCheck, Phase, given, settings, strategies as st
from crosshair import deep_realize


class Over(BaseException):
    pass


try:
    strategies = [strategy(hints[p], st) for p in params]
except NoStrategy as e:
    finish({"skipped": str(e)})
end, paths, note = time.time() + seconds, [0], None


def body(args):
    if time.time() > end:
        raise Over()
    paths[0] += 1
    entry = copy.deepcopy(args)
    try:
        scope = dict(zip(params, args))
        if all(c(scope) for c in requires):
            result = fn(*args)
            scope = dict(zip(params, args))
            scope.update({"__entry_" + p: v for p, v in zip(params, entry)})
            scope["result"] = result
            for c in ensures:
                if not c(scope):
                    break
    except Exception:
        pass                    # judged by the second process, on the plain values
    keep(list(deep_realize(entry)))


test = settings(backend="crosshair", max_examples=wanted, derandomize=True, database=None, deadline=None,
                suppress_health_check=list(HealthCheck), phases=(Phase.generate,))(given(st.tuples(*strategies))(body))
try:
    with contextlib.redirect_stdout(sys.stderr):
        test()
except Over:
    note = "the time limit ended the search"
except BaseException as e:
    note = "the search ended with %s: %s" % (type(e).__name__, str(e)[:160])
finish({"inputs": inputs, "paths": paths[0], "note": note})
'''


def judging(driver):
    """The driver of hypothesis.py, with the inputs read from a file in place of Hypothesis's loop; None if it has another form."""
    a, b = driver.find("    test = settings("), driver.find('    out["out_of_time"] = ')
    if not 0 < a < b:
        return None
    loop = '''    import warnings
    warnings.simplefilter("ignore")
    problem = None
    for text in json.load(open(sys.argv[8], encoding="utf-8")):
        try:
            body(ast.literal_eval(text))
        except Violation:
            break
        except hypothesis.errors.UnsatisfiedAssumption:
            pass
'''
    return driver[:a] + loop + driver[b:]


def strategy_code():
    """The strategies of hypothesis.py, where any integer is one symbolic integer."""
    a, b = plain.DRIVER.find("class NoStrategy("), plain.DRIVER.find("\ndef faithful(")
    code, wide = plain.DRIVER[a:b], "st.one_of(st.integers(-10, 10), st.integers(-64, 64), st.integers())"
    return code.replace(wide, "st.integers()") if 0 < a < b and code.count(wide) == 1 else None


class Harvest(plain.Hypothesis):
    """A tool that only makes inputs: `explore` is its program, `label` its name in sentences."""
    same_gate, on_request = False, True     # these do what Hypothesis or CrossHair already did: only when named
    folder = label = explore = None
    EXAMPLES, SECONDS, EACH, SPARE = 200, 30.0, 1.0, 45

    def python(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            exe = os.path.join(base, self.folder, "venv", "bin", "python")
            if os.path.exists(exe):
                return exe
        return sys.executable

    def versions(self, packages):
        """The versions of the packages in that environment, or None when one is missing."""
        code = "import importlib.metadata as m, json, sys; print(json.dumps([m.version(p) for p in sys.argv[1:]]))"
        try:
            r = procs.run([self.python(), "-I", "-c", code] + packages, 60)
            return json.loads(r.stdout) if r.returncode == 0 else None
        except (OSError, ValueError, subprocess.TimeoutExpired):
            return None

    def check(self, text, lang, func, spec, options):
        if lang != "python" or "." in func or not spec or not self.detect():
            return None
        if not (spec.get("requires") or spec.get("ensures")) or any(spec[k] for k in set(spec) - {"requires", "ensures"}):
            return None                 # a kind of clause this adapter does not state (raises, an invariant, ...)
        from .. import universal
        try:
            reduced = universal.gate_python(text, func, None, set())        # the same gate as AnyProof's own tester
            if not any(isinstance(n, ast.FunctionDef) and n.name == func for n in ast.parse(reduced).body):
                return None
        except (universal.Refused, SyntaxError, ValueError, RecursionError):
            return None
        judge, explore, strategy = judging(plain.DRIVER), self.explore, strategy_code()
        failed = lambda why: {"status": "inconclusive", "reason": "%s: %s" % (self.label, why)}
        if not judge or not strategy:
            return failed("hypothesis.py does not have the form this adapter was written for")
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), float(options.get("seconds", self.SECONDS))
        tester = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "sym", "py_test.py")
        with tempfile.TemporaryDirectory() as work:
            files = {"unit.py": reduced, "ap_explore.py": explore.replace("@STRATEGY@", strategy), "ap_judge.py": judge}
            for name, body in files.items():
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)

            def run(program, more, limit):
                cmd = [self.python(), "-I", os.path.join(work, program), os.path.join(work, "unit.py"), func, json.dumps(spec), tester,
                       str(wanted), str(seconds)] + more
                try:
                    r = procs.run(cmd, limit, work)
                except subprocess.TimeoutExpired:
                    return None, "the program did not end within %d seconds" % limit
                except (OSError, UnicodeDecodeError) as e:
                    return None, "the program could not run: %s" % str(e)[:140]
                row = next((x for x in reversed(r.stdout.split("\n")) if x.startswith(MARK)), None)
                if row is None:
                    return None, "the program ended without a result: %s" % (r.stderr.strip().split("\n") or [""])[-1][:160]
                return json.loads(row[len(MARK):]), None
            found, why = run("ap_explore.py", [], seconds + self.SPARE)
            if why:
                return failed(why)
            if found.get("skipped"):
                return None
            if not found["inputs"]:
                return failed("it gave no input%s" % (" (%s)" % found["note"] if found.get("note") else ""))
            with open(os.path.join(work, "inputs.json"), "w", encoding="utf-8") as fh:
                json.dump(found["inputs"], fh)
            got, why = run("ap_judge.py", [str(self.EACH), os.path.join(work, "inputs.json")], seconds + self.SPARE)
        if why:
            return failed(why)
        if got.get("skipped"):
            return None
        return self.verdict(got, found, failed)

    def verdict(self, got, found, failed):
        f = got.get("failure")
        if f:
            what = "ensures clause violated: %s (%s)" % (f["clause"], f["outcome"]) if f.get("clause") else "undeclared exception " + f["outcome"]
            item = {"status": "potential_counterexample", "what": what, "line": f.get("line"),
                    "outcome": f["outcome"], "clause": f.get("clause"),
                    "reason": "an input made by %s; the real function failed on it in a plain interpreter; not replayed by AnyProof" % self.label}
            item["inputs" if f.get("replayable") else "inputs_shown"] = f["inputs"]
            return {"status": "potential_counterexample", "failures": [item], "examples": got["ran"]}
        if got.get("unevaluated"):
            return failed("a clause could not be evaluated on a generated input, so the contract was not tested as written: %s" % got["unevaluated"])
        if got.get("error"):
            return failed(got["error"])
        if not got.get("ran"):
            return failed("it made %d inputs and none was accepted by the requires clauses and by the function" % len(found["inputs"]))
        slow = " %d ran longer than %g seconds and were abandoned without a verdict." % (got["slow"], got["slow_limit"]) if got.get("slow") else ""
        if got.get("out_of_time"):
            slow += " The time limit ended the run before all of its %d inputs were used." % len(found["inputs"])
        return {"status": "tested_no_violation", "examples": got["ran"], "abandoned_slow": got.get("slow", 0),
                "reason": "tested only: the real function ran on %d distinct inputs that satisfy the requires clauses, made by %s%s; none raised an "
                          "undeclared exception and every ensures clause held on each.%s Not a proof" % (got["ran"], self.label, self.told(found), slow)}

    def told(self, found):
        return " (%s)" % found["note"] if found.get("note") else ""


class HypothesisCrosshair(Harvest):
    name, langs, method, adapter = "hypothesis-crosshair", ("python",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: CrossHair chooses the arguments by solving the branch conditions of the function (strings of at most 12 "
             "characters, lists of at most 14 elements and other containers of at most 8), and the real function then runs on them in a plain interpreter, where the "
             "contract's clauses are evaluated; nothing CrossHair concludes is taken over; a passing run says nothing about other inputs")
    install = "a virtual environment in $ANYPROOF_TOOLS/hypothesis-crosshair/venv with the package hypothesis-crosshair"
    folder, label, explore = "hypothesis-crosshair", "Hypothesis with the CrossHair backend", EXPLORE
    _seen = None

    def detect(self):
        if self._seen is None:
            v = self.versions(["hypothesis-crosshair", "hypothesis", "crosshair-tool"])
            HypothesisCrosshair._seen = "hypothesis-crosshair %s (hypothesis %s, crosshair-tool %s)" % tuple(v) if v else ""
        return self._seen or None

    def told(self, found):
        return ", one for each of %d explored paths at most%s" % (found["paths"], " (%s)" % found["note"] if found.get("note") else "")


BACKEND = HypothesisCrosshair()
