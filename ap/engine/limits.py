"""Bounded proofs by AnyProof's own method, for Python.

A function with a loop has a path for every length of its input, so the search never ends without an invariant. For
inputs up to a size it does end. The function is checked once more with that size added to its requires clauses, by the
same code as any other check. When that check is a proof on every path, the answer is a bounded proof, and it names the
sizes. Nothing here can make a full proof: the only status given is `bounded_proof`, or a failure that a real run showed.

Not attempted: a contract with a clause that could not be read, a parameter whose values are themselves only tried
(composite values), and loops with written invariants (their proof does not say that the loop ends)."""
import os
import signal
import threading
import time

from . import api

SIZES = (2, 3, 4, 5, 6, 8)      # how many elements or characters; the largest that is proved in time is reported
NUMBERS = 3                     # with sizes alone not enough: whole numbers up to this many times the size


def seconds():
    """The time for all attempts on one function. None right after an edit: a full check asks again."""
    if os.environ.get("ANYPROOF_QUICK"):
        return 0
    try:
        return max(0, int(os.environ.get("ANYPROOF_BOUNDED_SECONDS", "20")))
    except ValueError:
        return 0


def parameters(text, name):
    """(parameters with a length, whole-number parameters), or None when some parameter is of another form."""
    import ast
    from . import universal
    tree = ast.parse(text)
    fn = next((f for f in api.parse_source(text, "python") if f["name"] == name), None)
    kinds = fn and universal.python_kinds(tree, name, universal.class_table(tree))
    if not kinds or len(kinds) != len(fn["params"]):
        return None
    sized, whole = [], []
    for (p, _), k in zip(fn["params"], kinds):
        if not isinstance(k, str):
            return None
        optional, k = k.startswith("opt:"), k[4:] if k.startswith("opt:") else k
        if k == "str" or k.split(":")[0] in ("list", "dict"):
            sized.append((p, optional))
        elif k == "int":
            whole.append((p, optional))
        elif k not in ("bool", "float"):
            return None
    return sized, whole


def clause(p, optional, body):
    return "%s is None or %s" % (p, body) if optional else body


def added(sized, whole, size, number):
    out = [clause(p, o, "len(%s) <= %d" % (p, size)) for p, o in sized]
    if number is not None:
        for p, o in whole:
            out += [clause(p, o, "%s >= %d" % (p, -number)), clause(p, o, "%s <= %d" % (p, number))]
    return out


def within(sized, whole, size, number):
    names = lambda items: ", ".join(p for p, _ in items)
    out = ["%s with at most %d elements or characters" % (names(sized), size)] if sized else []
    if number is not None:
        out.append("%s from %d to %d" % (names(whole), -number, number))
    return "; ".join(out)


def bounded(res, text, lang, name, spec, timeout_ms=4000, sizes=SIZES):
    """`res`, or a bounded proof in its place, or the failure that the attempt met."""
    from . import universal
    total = seconds()
    if lang != "python" or not total or res.get("status") not in ("bounded_no_violation", "inconclusive") \
            or res.get("unchecked_clauses") or res.get("feedback") or res.get("loops_with_invariants") or res.get("partial_callees") \
            or not hasattr(signal, "SIGALRM") or threading.current_thread() is not threading.main_thread():
        return res
    try:
        found = parameters(text, name)
    except Exception:
        return res
    if not found or not (found[0] or found[1]):
        return res
    sized, whole = found
    end, best = time.monotonic() + total, None
    kept = os.environ.get("ANYPROOF_FUNCTION_SECONDS")

    def attempt(size, number):
        left = int(end - time.monotonic())
        if left < 1:
            return {}
        os.environ["ANYPROOF_FUNCTION_SECONDS"] = str(left)
        more = dict(spec or {}, requires=list((spec or {}).get("requires", [])) + added(sized, whole, size, number))
        try:
            return universal.check(text, lang, name, more, 2000, timeout_ms, infer=False)
        except Exception:       # no evidence either way
            return {}

    def proved(got):
        return got.get("status") == "paths_proved" and not got.get("unchecked_clauses") and not got.get("loops_with_invariants") and not got.get("partial_callees")

    try:
        for numbers in ([False] if sized else []) + ([True] if whole else []):
            for size in sizes:
                number = size * NUMBERS if numbers else None
                got = attempt(size, number)
                if got.get("status") == "counterexample_confirmed" and got.get("failures"):
                    return got          # a real run on an input that the contract allows
                if got.get("status") == "vacuous":
                    continue            # the contract asks for more elements than this
                if not proved(got):
                    break
                best = got, within(sized, whole, size, number)
            if best:
                break
    finally:
        if kept is None:
            os.environ.pop("ANYPROOF_FUNCTION_SECONDS", None)
        else:
            os.environ["ANYPROOF_FUNCTION_SECONDS"] = kept
    if not best:
        return res
    got, limits = best
    out = {k: v for k, v in got.items() if k not in ("cases", "callee_proofs")}
    return dict(out, status="bounded_proof", within=limits, reason=(
        "%s inside these limits. Nothing is claimed beyond them. Without limits: %s" % (
            got.get("reason", "").replace(", for every input", "").rstrip(". "), res.get("reason", ""))))
