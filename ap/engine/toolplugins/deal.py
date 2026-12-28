"""deal (github.com/life4/deal): its test-case generator, used only as a source of inputs for a Python function.

deal states contracts in decorators of its own. Those are not used to judge anything: `deal.cases` is given a stand-in with the
parameters and the types of the function, and the requires clauses as its precondition, and the arguments of the cases it makes are
written down. The stand-in is never called. A second process, that of hypothesis_crosshair.py with the judging code of hypothesis.py,
runs the real function on each input in a plain interpreter and evaluates the written clauses there.

deal builds the cases with Hypothesis, from the annotations alone, without a limit on sizes; an input that does not read back from its
text (a set, a float that is not finite) is left out. The seed is fixed. This module never imports the library itself, so its file name
does not hide it: the programs run with -I in the environment deal is installed in.
"""
from .. import backends
from .hypothesis_crosshair import START, Harvest

CASES = START + r'''

import inspect
import deal

try:
    from hypothesis import strategies as st
    for p in params:
        strategy(hints[p], st)          # the types the other Python adapters accept
except NoStrategy as e:
    finish({"skipped": str(e)})


def pre(*args, **kwargs):
    try:
        return all(c(dict(zip(params, args), **kwargs)) for c in requires)
    except Exception:
        return False


def stand_in(*args, **kwargs):
    raise AssertionError("never called")


stand_in.__signature__ = inspect.Signature([inspect.Parameter(p, inspect.Parameter.POSITIONAL_OR_KEYWORD, annotation=hints[p]) for p in params])
stand_in.__annotations__ = {p: hints[p] for p in params}
note, made = None, [0]
end = time.time() + seconds


def take(case):
    made[0] += 1
    if time.time() < end:
        values = dict(zip(params, case.args), **case.kwargs)
        if pre(**values):
            keep([values[p] for p in params])


try:
    with contextlib.redirect_stdout(sys.stderr):
        # small integers more often than Hypothesis would choose them alone
        st.register_type_strategy(int, st.one_of(st.integers(-10, 10), st.integers(-64, 64), st.integers()))
        deal.cases(deal.pre(pre)(stand_in), count=wanted, seed=20261228, check_types=False)(take)()
except Exception as e:
    note = "its generator ended with %s: %s" % (type(e).__name__, str(e)[:160])
finish({"inputs": inputs, "paths": made[0], "note": note})
'''


class Deal(Harvest):
    name, langs, method, adapter = "deal", ("python",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: deal's test-case generator (Hypothesis strategies made from the parameter types) chooses the arguments, "
             "the requires clauses are used as a filter, and the real function then runs on them in a plain interpreter, where AnyProof "
             "evaluates the contract's clauses; a passing run says nothing about other inputs")
    install = "a virtual environment in $ANYPROOF_TOOLS/deal/venv with the packages deal and hypothesis"
    folder, label, explore = "deal", "deal's test-case generator", CASES
    _seen = None

    def detect(self):
        if self._seen is None:
            v = self.versions(["deal", "hypothesis"])
            Deal._seen = "deal %s (hypothesis %s)" % tuple(v) if v else ""
        return self._seen or None


BACKEND = Deal()
