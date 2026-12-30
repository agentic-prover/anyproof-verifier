"""The weakest level of evidence: the contract tested on generated inputs.

Used only for a function that the stronger methods could not decide or could not analyse. The
result says in words that it is a test: it is never a proof and is never counted as one. A
failure found here is an input on which the real function broke its contract or failed, and is
reported like any other reproduced failure.
"""
import ast
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sym")
OPEN = ("unsupported", "inconclusive")       # results that testing may add to


def imports_outside(text):
    """The file with each `import re` that stands inside a function moved to the end of the file, for a test run only: the runner
    takes imports of the file alone. Every line keeps its number. A name that means anything else in the file is left where it is,
    and so is an import that is not run first."""
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return text
    bound = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load)} | {
        n.arg for n in ast.walk(tree) if isinstance(n, ast.arg)} | {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.ExceptHandler))}
    every = {}
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            for a in n.names:
                every.setdefault(a.asname or a.name.split(".")[0], set()).add((getattr(n, "module", None), getattr(n, "level", 0), a.name, a.asname))
    lines, moved = text.split("\n"), []
    for f in tree.body:
        if not isinstance(f, ast.FunctionDef):
            continue
        for n in f.body:
            if not isinstance(n, (ast.Import, ast.ImportFrom)) or n.lineno != n.end_lineno or lines[n.lineno - 1].strip() != ast.unparse(n):
                continue
            names_ = {a.asname or a.name.split(".")[0] for a in n.names}
            if names_ & bound or any(len(every[k]) > 1 for k in names_) or any(
                    isinstance(x, ast.Name) and x.id in names_ and x.lineno < n.lineno for x in ast.walk(f)):
                continue
            moved.append(ast.unparse(n))
            lines[n.lineno - 1] = lines[n.lineno - 1][:n.col_offset] + "pass"
    return "\n".join(lines).rstrip("\n") + "\n" + "\n".join(dict.fromkeys(moved)) + "\n" if moved else text


def allowed(text, name, spec, gate):
    """(source, spec) in which the requires clauses that call functions of the file are one function that can be run, or None.
    `gate` cuts the file to one function and what it uses."""
    from . import simple
    try:
        tree = ast.parse(text)
        defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        mine = [c for c in spec.get("requires", []) if simple.called(c, defs)]
        f = defs.get(name)
        if not mine or f is None or f.args.vararg or f.args.kwarg or f.args.kwonlyargs or f.decorator_list:
            return None
        both, asks = name + "__run", name + "__allowed"
        if both in text or asks in text or {"result", "old"} & {n.id for c in mine for n in ast.walk(simple.tree_of(c)) if isinstance(n, ast.Name)}:
            return None
        head, given = ast.unparse(f.args), ", ".join(a.arg for a in f.args.posonlyargs + f.args.args)
        more = "\n\n\ndef %s(%s) -> bool:\n    return %s\n\n\ndef %s(%s):\n    return %s(%s) and %s(%s)\n" % (
            asks, head, " and ".join("bool(%s)" % ast.unparse(simple.tree_of(c)) for c in mine), both, head, asks, given, name, given)
        return gate(text.rstrip("\n") + more, both), dict(spec, requires=[c for c in spec["requires"] if c not in mine] + ["%s(%s)" % (asks, given)], asks=[asks])
    except Exception:       # the clauses stay unread
        return None


def python(text, name, spec, source=None, wanted=200, seconds=6.0, given=None, guessed=False):
    """{"ran": n, "failure": ..., "unread": [...]} or {"skipped": reason}. A run that fails shows nothing when a requires clause
    could not be evaluated: the clause may exclude that input."""
    got = _python(text, name, spec, source, wanted, seconds, given, guessed)
    lost = [u.split(": ", 1)[1] for u in got.get("unread") or [] if u.startswith("requires: ")]
    if got.get("failure") and lost:
        return {"skipped": "a run failed, but it could not be told whether the contract allows that input, because a requires clause cannot be evaluated: %s" % "; ".join(lost)}
    return got


def _python(text, name, spec, source, wanted, seconds, given, guessed):
    from . import names, universal
    try:
        # the same gate as for tracing: nothing that reads files, the network, the clock or
        # random numbers is run on generated inputs
        text = imports_outside(text)
        def gate(code, what):
            return universal.gate_python(code, what, universal.local_imports(ast.parse(code), source) if source else None, set(),
                                         running=True, wires=True)

        reduced = gate(text, name)
        reduced, spec = allowed(text, name, spec or {}, gate) or (reduced, spec)
        if any(isinstance(n, ast.Name) and n.id in universal.INJECTED["pathlib"] for n in ast.walk(ast.parse(reduced))):
            return {"skipped": "a function that uses paths is not run on generated inputs, because it could touch files"}
        orders = 4 if given is None and names.set_order(reduced) else 1      # each run of Python orders a set anew
    except universal.Refused as e:
        return {"skipped": "not run on generated inputs: %s" % e}
    except SyntaxError as e:
        return {"skipped": "the file does not parse: %s" % e}
    with tempfile.TemporaryDirectory() as work:
        path = os.path.join(work, "unit.py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(reduced)
        for _ in range(orders):
            try:
                r = procs.call([sys.executable, "-I", os.path.join(HERE, "py_test.py"), path, name,
                                    json.dumps(spec or {}), str(wanted), str(seconds / orders)] + (
                                        [json.dumps(given)] if given is not None else []),
                                   capture_output=True, text=True, timeout=seconds + 10,
                                   env=dict(os.environ, ANYPROOF_GUESSED="1" if guessed else ""))
            except subprocess.TimeoutExpired as e:
                # an input that could not be interrupted; what was finished before it was printed
                for x in reversed((e.stdout or b"").decode("utf-8", "replace").split("\n")[:-1]):
                    try:
                        got = json.loads(x)
                    except ValueError:
                        continue            # printed by the function under test
                    if isinstance(got, dict) and set(got) - {"outside", "left"} == {"ran", "tried", "slow", "big", "odd", "unread", "failure"}:
                        return dict(got, slow=got["slow"] + 1)
                return {"skipped": "a test run did not finish"}
            if r.returncode != 0 or not r.stdout.strip() or json.loads(r.stdout.strip().split("\n")[-1]).get("failure"):
                break
    if r.returncode != 0 or not r.stdout.strip():
        return {"skipped": "the tests could not be run: %s" % (r.stderr.strip().split("\n") or [""])[-1][:120]}
    return json.loads(r.stdout.strip().split("\n")[-1])


def other(lang):
    def run(text, name, spec, source=None):
        from . import langtest
        plug = langtest.LANGUAGES.get(lang) or langtest.EXTRA[lang]
        got = langtest.test(plug, text, name, spec)
        if lang == "go" and got.get("ran"):         # a generic function was run with one choice of types
            got["types"] = next((f.get("said") for f in plug.functions(text) if f["name"] == name), None)
        return got
    return run


RUNNERS = {"python": python}
from . import procs, langtest      # noqa: E402
RUNNERS.update({name: other(name) for name in list(langtest.LANGUAGES) + list(langtest.EXTRA)})


def confirm(text, lang, name, spec, inputs, seen=None, big=None):
    """Run the real function on one proposed input. The failure, or None when the run did not fail
    (or the language has no runner that takes a given input). `seen`, a list, gets the inputs that ran, met the requires
    clauses and did not fail; `big`, a list, those on which it only asked for more memory than there is (Python)."""
    from . import langtest
    if lang == "python":
        try:
            node = next(n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == name)
            case = [inputs[a.arg] for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs]
        except Exception:
            return None
        got = python(text, name, spec, given=[case])
        f = got.get("failure")
        if big is not None and not f and got.get("big"):
            big.append(inputs)
        return {"inputs": f["inputs"], "outcome": f["outcome"], "clause": f.get("clause")} if f else None
    if lang == "solidity":      # run in Foundry's EVM, where it is installed
        from .toolplugins import foundry
        return foundry.confirm(text, name, spec, inputs)
    plug = langtest.LANGUAGES.get(lang) or langtest.EXTRA.get(lang)
    if plug is None:
        return None
    try:
        fn = next((f for f in plug.functions(text) if f["name"] == name), None)
        case = [inputs[p] for p, _ in fn["params"]]
    except Exception:
        return None
    got = langtest.test(plug, text, name, spec, given=[case])
    f = got.get("failure")
    if seen is not None and not f and got.get("ran") and not got.get("skipped") and not got.get("unread"):
        seen.append(inputs)
    return {"inputs": f["inputs"], "outcome": f["outcome"], "clause": f.get("clause")} if f else None


def add(result, text, lang, name, spec, source=None, got=None):
    """`result` with what testing found, if the language has a test runner and the result was open."""
    # A bounded search follows branches; a value that matters without one (inside a library call) is easier to meet by
    # chance. Python alone: elsewhere it takes a second build.
    bounded = result.get("status") in ("bounded_no_violation", "bounded_proof") and lang == "python"
    # A clause that the proof could not read can still be run, on the values of real calls.
    partly = result.get("status") == "partly_proved"
    if lang not in RUNNERS or result.get("status") not in OPEN and not bounded and not partly:
        return result
    got = got or RUNNERS[lang](text, name, spec, source)
    why = result.get("reason", "")
    if got.get("slow") and not got.get("failure"):
        if not got.get("ran"):
            got = dict(got, skipped=got.get("skipped") or "no generated input finished in time")
        why = "%s. %d generated input%s took too long and %s stopped, so nothing is known about %s" % (
            (why.rstrip("."), got["slow"]) + (("s", "were", "them") if got["slow"] > 1 else ("", "was", "it")))
    if got.get("big") and not got.get("failure"):
        why = "%s. %d generated input%s asked for more memory than there is; that is not counted as a failure" % (
            why.rstrip("."), got["big"], "s" if got["big"] > 1 else "")
    if got.get("outside") and got.get("ran") and not got.get("failure"):
        why = "%s. %d more generated inputs lead into a part of the code that is not analysed, and say nothing" % (why.rstrip("."), got["outside"])
    if got.get("types"):
        why = "%s. %s" % (why.rstrip("."), got["types"])
    if got.get("left") and got.get("ran") and not got.get("failure"):
        why = "%s. In the generated calls %s stayed at the default or empty" % (why.rstrip("."), ", ".join(got["left"]))
    if partly and not got.get("failure"):
        # still partly proved: a test adds no proof, and the answer says which clauses were not even tested
        left, ran = result.get("unchecked_clauses") or [], got.get("ran") or 0
        unread = got.get("unread") or []
        never = [c for c in left if not ran or any(c.split(": ", 1)[-1] in u for u in unread)]
        note = ("not tested either: %s" % (got.get("skipped") or "no generated input satisfied the requires clauses") if not ran else
                "these clauses could not be tested either" if len(never) == len(left) else
                "they were tested instead, which is no proof: %d generated inputs were run and none failed%s" % (
                    ran, " (not tested: %s)" % "; ".join(never) if never else ""))
        return dict(result, tested={"ran": ran, "unread": unread}, reason="%s; %s" % (why.rstrip("."), note))
    if bounded and not got.get("failure"):
        if not got.get("ran"):
            return result
        return dict(result, tested={"ran": got["ran"], "unread": got.get("unread") or []}, reason=(
            "%s; %d generated inputs were run as well and none failed" % (why.rstrip("."), got["ran"])))
    reading = getattr(langtest.LANGUAGES.get(lang), "reading", "")
    if reading and (spec or {}):
        why = "%s. In the clauses, %s" % (why.rstrip("."), reading)
    if got.get("failure"):
        f = got["failure"]
        return dict(result, status="counterexample_confirmed", reason="", failures=[{
            "inputs": f["inputs"], "outcome": f["outcome"], "line": f.get("line"), "clause": f.get("clause"),
            "evidence": "found by testing; the real function was run on this input"}], not_proved_because=why)
    if got.get("skipped") or not got.get("ran"):
        note = got.get("skipped") or "no generated input satisfied the requires clauses"
        return dict(result, tested={"ran": 0, "note": note}, reason="%s. Not tested either: %s" % (why.rstrip("."), note))
    thrown = ""
    if got.get("threw"):
        t = got["threw"]
        thrown = " On %d of them it threw an error that the code or a library raises on purpose (%s, with %s)." % (
            t["times"], t["error"], ", ".join("%s=%s" % (k, json.dumps(v)[:60]) for k, v in t["inputs"].items()))
    unread = got.get("unread") or []
    promised = len((spec or {}).get("ensures", [])) + len((spec or {}).get("raises") or {})
    if promised and len(unread) >= promised:
        # nothing the contract promises was evaluated: saying "the contract held" would be false
        return dict(result, tested={"ran": got["ran"], "unread": unread}, reason=(
            "%s. %d generated inputs were run on the real function and none failed, but no clause of the "
            "contract could be evaluated (%s), so the contract was not tested" % (why.rstrip("."), got["ran"], "; ".join(unread))))
    if not promised:
        # no contract: all that was tested is that the function did not fail
        return dict(result, status="tested_no_violation", no_contract=True, tested={"ran": got["ran"], "unread": unread}, reason=(
            "%d generated inputs were run on the real function and none failed.%s The function has no ensures "
            "clause, so nothing about its result was checked. This is a test, not a proof. Not proved because: %s"
            % (got["ran"], thrown, why)))
    return dict(result, status="tested_no_violation", tested={"ran": got["ran"], "unread": unread}, reason=(
        "%d generated inputs that satisfy the requires clauses were run on the real function; none failed and "
        "every clause that could be evaluated held%s.%s This is a test, not a proof. Not proved because: %s"
        % (got["ran"], " (not evaluated: %s)" % "; ".join(unread) if unread else "", thrown, why)))
