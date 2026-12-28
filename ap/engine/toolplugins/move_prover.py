"""The Move Prover of the Aptos command line tool (Boogie and Z3) on one function of a .move file.

What is checked. The comment clauses above the function are added to the module as a spec block, in front
of its closing brace, so no line of the file moves:

    spec f { requires R; ... ensures D; ensures E; ... aborts_if false; }

and `aptos move prove --only m::f` is run on the user's file with this block. A spec block the function
already has stays in place: its clauses are part of what is proved, and the result names them.

Aborts. `aborts_if false` states that no input that meets the requires clauses makes the function abort, for
whatever reason. An overflow, a division by zero, a bad cast or index is therefore never passed over. An
abort the author wrote (`assert!(x > 3, 7)`, `abort 1`) is treated the same way here: the proof needs
requires clauses that exclude it, or an `aborts_if` in the function's own spec block, which then becomes part of
the claim. (The test runner is milder: there an abort of the author's is the function declining the input.)

How a clause is printed (`Clauses`). Arithmetic in a spec is on unbounded integers (`num`), as in the clause
language. Points that need care:
  - in a spec, `v[i]` out of range and `a / 0` silently have some value (`ensures a / 0 == a / 0` is proved).
    So for every clause that indexes or divides, the condition D under which it has a value is proved
    too: for an ensures clause as an ensures clause before it; for the requires clauses in a second
    run, on an empty function with the same parameters. If D is not proved, nothing is;
  - `/` and `%` in a spec round toward zero. Floor division and `tdiv`, `rem` are printed on absolute
    values, except where both operands cannot be negative by their form;
  - a `&mut` parameter is its value after the call, `old(v)` its value before it; `old` of any other
    parameter is the parameter.

What makes the result `tool_proved`:
  - the prover ended with success and reports exactly one verification root, the function, as "ok";
  - the same function with `ensures false` added is refuted. If it is proved as well, no input meets the
    requires clauses or no call returns, and nothing is claimed;
  - nothing is assumed: the file has none of the words in BANNED, no pragma that changes what is verified, no
    invariant outside a function body (those are assumed on entry), and no spec text that uses a recursive
    function. Functions of the file that the target calls are inlined by the prover, their own spec
    blocks are not relied on; a recursive one, which would need `pragma opaque`, is not provable here;
  - outside the file the function uses only the vector operations in VECTOR, which the prover models itself.
Termination is not proved by the Move Prover: the claim is about calls that return, and says so. Gas is not
modelled either.

A failed proof. The parameter values the prover prints are run on the real function. If that fails, they are
returned as a counterexample. If it does not, or the function cannot be run, the result is only `inconclusive`:
after a loop without an invariant, in a vector, or for `exists`, the printed values need not be a failing input.
"""
import ast
import concurrent.futures
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import move as plug
from ..langtest import Unreadable

SECONDS = 40            # soft limit of the solver for one verification condition
VECTOR = {"empty", "length", "borrow", "borrow_mut", "push_back", "pop_back", "destroy_empty", "swap",     # native
          "is_empty", "contains", "reverse", "append"}                     # intrinsic: a model in the prover's prelude
BANNED = re.compile(r"\b(?:assume|axiom|apply|include|schema|intrinsic|opaque|proof|lemma|trusted|native|update|aborts_with|"
                    r"verify_only|global)\b")
PRAGMA = re.compile(r"\bpragma\b([^;]*);?")
HARMLESS = re.compile(r"\s*(?:verify\s*=\s*true|aborts_if_is_strict(?:\s*=\s*true)?)\s*$")
LAMBDA = re.compile(r"=\s*(?:move\s*)?\|[^|]*\||\|\|\s*\{")


# ------------------------------------------------------------------ printing a clause exactly

def both(*conditions):
    held = [c for c in conditions if c]
    return "(%s)" % " && ".join(held) if len(held) > 1 else held[0] if held else None


class Clauses:
    """Clauses over the parameters `shapes` (name -> shape) and `result` (shape or None). `print` gives
    (code, type, condition under which the clause has a value or None, cannot be negative)."""

    def __init__(self, shapes, result, changed, before):
        self.shapes, self.result, self.changed, self.before = shapes, result, changed, before

    def clause(self, text):
        code, t, value, _ = self.print(langtest.clause_tree(text), {}, False)
        if t != ("bool",):
            raise Unreadable("a clause that is not a condition")
        return code, value

    @staticmethod
    def of(shape):
        if shape[0] == "int":
            return ("int",)
        return ("list", Clauses.of(shape[1]), shape[1][0] == "int" and shape[1][1] >= 0) if shape[0] == "list" else ("bool",)

    def number(self, n, bound, old):
        code, t, value, natural = self.print(n, bound, old)
        if t != ("int",):
            raise Unreadable("a value that is not an integer where a number is needed")
        return code, value, natural

    def truth(self, n, bound, old):
        code, t, value, _ = self.print(n, bound, old)
        if t != ("bool",):
            raise Unreadable("a value that is not a condition where one is needed")
        return code, value

    def print(self, n, bound, old):
        yes = ("bool",)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "true" if n.value else "false", yes, None, False
            if type(n.value) is int:
                return str(n.value), ("int",), None, True
            raise Unreadable("a constant that is not an integer or a truth value")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return n.id, ("int",), None, bound[n.id]
            if n.id == "result":
                if self.before or self.result is None:
                    raise Unreadable("result, where there is none of a supported type")
                return "result", self.of(self.result), None, self.result[0] == "int" and self.result[1] >= 0
            s = self.shapes.get(n.id)
            if s is None:
                raise Unreadable("the name %s (not a parameter of a supported type)" % n.id)
            return ("old(%s)" if old and n.id in self.changed else "%s") % n.id, self.of(s), None, s[0] == "int" and s[1] >= 0
        if isinstance(n, ast.BoolOp):
            every = isinstance(n.op, ast.And)
            codes, value = [], None
            for x in n.values:
                c, v = self.truth(x, bound, old)
                if v and codes:         # evaluated only when the ones before did not decide
                    v = "((%s) ==> %s)" % ((" && " if every else " || ").join(codes), v) if every else "((%s) || %s)" % (
                        " || ".join(codes), v)
                value = both(value, v)
                codes.append(c)
            return "(%s)" % (" && " if every else " || ").join(codes), yes, value, False
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                c, v = self.truth(n.operand, bound, old)
                return "(!%s)" % c, yes, v, False
            if isinstance(n.op, ast.USub):
                c, v, _ = self.number(n.operand, bound, old)
                return "(0 - %s)" % c, ("int",), v, False
        if isinstance(n, ast.BinOp):
            (a, va, na), (b, vb, nb) = self.number(n.left, bound, old), self.number(n.right, bound, old)
            if isinstance(n.op, (ast.Add, ast.Mult)):
                return "(%s %s %s)" % (a, "+" if isinstance(n.op, ast.Add) else "*", b), ("int",), both(va, vb), na and nb
            if isinstance(n.op, ast.Sub):
                return "(%s - %s)" % (a, b), ("int",), both(va, vb), False
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return self.divide("fdiv" if isinstance(n.op, ast.FloorDiv) else "fmod", a, b, va, vb, na, nb)
        if isinstance(n, ast.Compare):
            terms = [self.print(x, bound, old) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                sign = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}.get(type(op))
                if sign is None:
                    raise Unreadable("the comparison %s" % type(op).__name__)
                if a[1] != b[1] or sign not in ("==", "!=") and a[1] != ("int",):
                    raise Unreadable("a comparison of values of different types, or an order of values that are not numbers")
                parts.append("(%s %s %s)" % (a[0], sign, b[0]))
            return "(%s)" % " && ".join(parts), yes, both(*[t[2] for t in terms]), False
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            xs, t, vx, _ = self.print(n.value, bound, old)
            if t[0] != "list":
                raise Unreadable("an index into a value that is not a vector")
            i, vi, _ = self.number(n.slice, bound, old)
            return "%s[%s]" % (xs, i), t[1], both(vx, vi, "(0 <= %s && %s < len(%s))" % (i, i, xs)), t[1] == ("int",) and t[2]
        if isinstance(n, ast.IfExp):
            c, vc = self.truth(n.test, bound, old)
            a, b = self.print(n.body, bound, old), self.print(n.orelse, bound, old)
            if a[1] != b[1]:
                raise Unreadable("a conditional expression with values of different types")
            return "(if (%s) %s else %s)" % (c, a[0], b[0]), a[1], both(
                vc, a[2] and "(%s ==> %s)" % (c, a[2]), b[2] and "(%s || %s)" % (c, b[2])), a[3] and b[3]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                xs, t, v, _ = self.print(a[0], bound, old)
                if t[0] != "list":
                    raise Unreadable("the length of a value that is not a vector")
                return "len(%s)" % xs, ("int",), v, True
            if f == "old" and len(a) == 1:
                if self.before:
                    raise Unreadable("old in a requires clause")
                if any(isinstance(x, ast.Name) and x.id == "result" for x in ast.walk(a[0])):
                    raise Unreadable("old of the result")
                return self.print(a[0], bound, True)
            if f == "implies" and len(a) == 2:
                (p, vp), (q, vq) = self.truth(a[0], bound, old), self.truth(a[1], bound, old)
                return "(%s ==> %s)" % (p, q), yes, both(vp, vq and "(%s ==> %s)" % (p, vq)), False
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return self.ranged(a[0].id, a[1], a[2], a[3], f == "forall", bound, old)
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                it = g.iter
                if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" and len(
                        it.args) in (1, 2) and not it.keywords:
                    return self.ranged(g.target.id, it.args[0] if len(it.args) == 2 else ast.Constant(0), it.args[-1],
                                       a[0].elt, f == "all", bound, old)
                raise Unreadable("a quantifier over the elements of a vector (write it over the indices)")
            if f == "abs" and len(a) == 1:
                x, v, natural = self.number(a[0], bound, old)
                return x if natural else self.size(x, False), ("int",), v, True
            if f in ("min", "max") and len(a) >= 2:
                xs = [self.number(x, bound, old) for x in a]
                code = xs[0][0]
                for x, _, _ in xs[1:]:
                    code = "(if (%s %s %s) %s else %s)" % (code, "<=" if f == "min" else ">=", x, code, x)
                return code, ("int",), both(*[x[1] for x in xs]), all(x[2] for x in xs)
            if f in ("tdiv", "rem") and len(a) == 2:
                (x, vx, nx), (y, vy, ny) = self.number(a[0], bound, old), self.number(a[1], bound, old)
                return self.divide(f, x, y, vx, vy, nx, ny)
        raise Unreadable("the form %s" % type(n).__name__)

    def ranged(self, var, lo, hi, body, every, bound, old):
        if var in ("result", "len", "old", "num") or not re.fullmatch(r"[a-z]\w*", var):
            raise Unreadable("the bound name %s" % var)
        (a, va, na), (b, vb, _) = self.number(lo, bound, old), self.number(hi, bound, old)
        inner = dict(bound, **{var: na})
        c, vc = self.truth(body, inner, old)
        # the bounds are read outside the binder: a bound that names the same variable would be captured
        if any(isinstance(x, ast.Name) and x.id == var for e in (lo, hi) for x in ast.walk(e)):
            raise Unreadable("a bound that uses the bound name")
        within = "%s <= %s && %s < %s" % (a, var, var, b)
        value = vc and "(forall %s: num: ((%s) ==> %s))" % (var, within, vc)
        return "(%s %s: num: ((%s) %s %s))" % ("forall" if every else "exists", var, within, "==>" if every else "&&", c), (
            "bool",), both(va, vb, value), False

    @staticmethod
    def size(x, natural):
        return x if natural else "(if (%s < 0) (0 - %s) else %s)" % (x, x, x)

    def divide(self, op, a, b, va, vb, na, nb):
        """Division from the quotient of two numbers that are not negative, on which every rounding agrees."""
        value = both(va, vb, "(%s != 0)" % b)
        if na and nb:
            return "(%s %s %s)" % (a, "/" if op in ("fdiv", "tdiv") else "%", b), ("int",), value, True
        x, y = self.size(a, na), self.size(b, nb)
        same = "((%s >= 0) == (%s > 0))" % (a, b)
        if op in ("tdiv", "rem"):
            q = "(if (%s) (%s / %s) else (0 - (%s / %s)))" % (same, x, y, x, y)
        else:
            q = "(if (%s) (%s / %s) else (0 - ((%s + %s - 1) / %s)))" % (same, x, y, x, y, y)
        return (q if op in ("fdiv", "tdiv") else "(%s - %s * %s)" % (a, b, q)), ("int",), value, False


# ------------------------------------------------------------------ the tool

class MoveProver(backends.Backend):
    on_request = False      # the only proof method this language has: asked without being named
    name, langs, method, adapter = "move-prover", ("move",), backends.DEDUCTIVE, True
    trust = ("the Move Prover: its translation of the compiled module to Boogie, its models of the vector operations, and "
             "Boogie's and Z3's answers, accepted without a certificate; the comment clauses as printed in the Move "
             "Specification Language by AnyProof. Termination and gas are not covered")
    install = ("the release archives of the Aptos command line tool (github.com/aptos-labs/aptos-core), Boogie 3.5.6 "
               "(github.com/boogie-org/boogie, needs .NET) and Z3 4.13.0 (github.com/Z3Prover/z3), and the move-stdlib and "
               "aptos-stdlib folders of the same aptos-core tag, under $ANYPROOF_TOOLS/move")

    @staticmethod
    def tools():
        """{"aptos", "boogie", "z3", "framework"}: paths, or None when one is missing."""
        exe = backends.find_tool("aptos")
        if not exe:
            return None
        side = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(exe))), "bin")
        got = {"aptos": os.path.realpath(exe), "framework": plug.LANGUAGE.framework()}
        for tool, variable in (("boogie", "BOOGIE_EXE"), ("z3", "Z3_EXE")):
            near = os.path.join(side, tool)
            got[tool] = os.environ.get(variable) or (near if os.access(near, os.X_OK) else backends.find_tool(tool))
        return got if all(got.values()) else None

    def detect(self):
        t = self.tools()
        if not t:
            return None
        said = [backends._version([t["aptos"], "--version"]), backends._version([t["boogie"], "/version"]),
                backends._version([t["z3"], "--version"])]
        if not all(said):
            return None
        number = lambda s: (re.search(r"\d+(?:\.\d+)+", s) or [s])[0]
        return "aptos %s, Boogie %s, Z3 %s" % tuple(number(s) for s in said)

    def prove(self, unit, only, home, seconds, timeout):
        """One run: {"ok": bool, "failed": bool, "errors": [...], "said": text}, or {"error": why}."""
        t = self.tools()
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            plug.package(work, unit, t["framework"], [home["address"]] if home["named"] else [], whole=False)
            cmd = [t["aptos"], "move", "prove", "--skip-fetch-latest-git-deps", "--package-dir", work, "--filter", "unit",
                   "--only", "%s::%s" % (home["name"], only), "--vc-timeout", str(seconds), "--proc-cores", "2"]
            env = plug.environment(os.path.join(work, "home"), {"BOOGIE_EXE": t["boogie"], "Z3_EXE": t["z3"]})
            try:
                r = procs.call(cmd, capture_output=True, text=True, errors="replace", timeout=timeout, cwd=work, env=env,
                                   stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"error": "the Move Prover did not finish in %d seconds" % timeout}
            except OSError as e:
                return {"error": "the Move Prover could not run: %s" % e}
        return self.read(r.stdout + "\n" + r.stderr, r.returncode, home["name"], only)

    @staticmethod
    def read(out, code, mod, only):
        ends = re.findall(r"^\[INFO\]\s+[\d.]+s\s+(\S+)\s+(\S+)\s+\[verification\]\s*$", out, re.M)
        errors = []
        for part in re.split(r"(?m)^(?=error\b)", out)[1:]:
            part = re.split(r"(?m)^(?:warning|\[INFO\]|\{)", part)[0]
            at = re.search(r"unit\.move:(\d+):(\d+)", part)
            errors.append({"message": " ".join(part.split("\n")[0][len("error"):].lstrip(": ").split()), "text": part,
                           "line": int(at.group(1)) if at else None, "column": int(at.group(2)) if at else None})
        name = "%s::%s" % (mod, only)
        roots = re.search(r"^\[INFO\]\s+(\d+) verification roots?\s*$", out, re.M)
        alone = [n for _, n in ends] == [name] and roots is not None and roots.group(1) == "1"
        return {"ok": code == 0 and alone and ends[0][0] == "ok" and not errors and '"Error"' not in out,
                "failed": alone and ends[0][0] == "failed" and bool(errors), "errors": errors,
                "said": " ".join(x.strip() for x in out.split("\n") if '"Error"' in x)[:200] or "exit %d" % code}

    # --- what the proof would rest on ------------------------------------------------------
    @staticmethod
    def refusal(text, quiet, home, defs, target):
        """Why a proof about `target` in this file would rest on something not proved, or None."""
        line = lambda k: quiet.count("\n", 0, k) + 1
        m = BANNED.search(quiet)
        if m:
            return "the file uses `%s` (line %d), which can make the prover assume something" % (m.group(0), line(m.start()))
        for m in PRAGMA.finditer(quiet):
            if not all(HARMLESS.match(p) for p in m.group(1).split(",")):
                return "`pragma%s` (line %d) changes what is verified" % (m.group(1).rstrip(), line(m.start()))
        if re.search(r"\b(?:ap_\w*)\b", quiet):
            return "the file uses a name that starts with ap_"
        shell = list(quiet)
        for d in defs:
            if d["body"]:
                shell[d["body"][0]:d["body"][1]] = " " * (d["body"][1] - d["body"][0])
        m = re.search(r"\binvariant\b", "".join(shell))
        if m:
            return "an invariant outside a function body is assumed when a function starts"
        blocks = plug.specs(quiet)
        helpers = {}
        for s in blocks:
            for m in re.finditer(r"\bfun\s+(%s)" % plug.IDENT, quiet[s["start"]:s["end"]]):
                helpers[m.group(1)] = helpers.get(m.group(1), "") + quiet[s["start"] + m.end():s["end"]]
                if not re.match(r"[^{;]*\{", quiet[s["start"] + m.end():s["end"]]):
                    return "the spec function %s has no body" % m.group(1)
        if {"len", "old", "num"} & (set(helpers) | {d["name"] for d in defs} | {p for p, _ in target["params"]}):
            return "the file gives the name len, old or num another meaning"
        # a function a spec text uses becomes a logical definition: a recursive one can be contradictory
        bodies = dict(helpers)
        for d in defs:
            bodies[d["name"]] = bodies.get(d["name"], "") + (quiet[d["body"][0]:d["body"][1]] if d["body"] else "")
        words = lambda t: {w for w in re.findall(plug.IDENT, t) if w in bodies}
        todo = set()
        for s in blocks:
            todo |= words(quiet[s["open"]:s["end"]] if quiet[s["open"]] == "{" else quiet[s["start"]:s["end"]])
        todo |= set(helpers)
        for f in todo:
            seen, grow = set(), words(bodies[f])
            while grow - seen:
                seen |= grow
                grow = set().union(*(words(bodies[g]) for g in grow))
            if f in seen:
                return "a spec text uses the recursive function %s, whose definition the prover takes as given" % f
        for a, b in plug.paths(quiet):
            if (a, b) != ("std", "vector") and not (a == home["address"] and b == home["name"]):
                return "the file uses the module %s::%s, whose code or spec is not verified here" % (a, b)
        aliases = re.findall(r"\bvector\s+as\s+(%s)" % plug.IDENT, quiet)
        known = {d["name"] for d in defs}
        for m in re.finditer(r"\buse\s+std::vector::([^;]*);", quiet):
            names = [n.split()[0] for n in m.group(1).strip("{} \n").split(",") if n.strip()]
            if any(" as " in n for n in m.group(1).split(",")) or not set(names) <= VECTOR | {"Self"}:
                return "the file uses vector operations the prover does not model (%s)" % " ".join(m.group(1).split())[:80]
        for d in plug.reach(quiet, defs, target["name"]):
            code = quiet[d["start"]:d["end"]]
            if any("|" in (t or "") for _, t in d["params"]) or LAMBDA.search(code):
                return "%s uses function values" % d["name"]
            called = re.findall(r"\b(?:%s)\s*::\s*(%s)" % ("|".join(["vector"] + aliases), plug.IDENT), code)
            called += [f for f in re.findall(r"\.\s*(%s)\s*(?:<[^<>]*>)?\s*\(" % plug.IDENT, code) if f not in known]
            other = sorted(set(called) - VECTOR)
            if other:
                return "%s calls %s, which is not verified here" % (d["name"], ", ".join(other)[:80])
        return None

    def plan(self, text, func, spec):
        """The plan for one function, a result, or None when a clause cannot be stated exactly."""
        no = lambda why: {"status": "inconclusive", "reason": "not checked: %s" % why}
        L = plug.LANGUAGE
        quiet = plug.blank(text)
        found = [f for f in L.functions(text) if f["name"] == func]
        if not found:
            return None
        home, defs = plug.module(quiet), plug.definitions(text)
        if isinstance(home, str):
            return no(home)
        target = found[0]["move"]
        if len(found) > 1 or target["body"] is None:
            return no("%s has no body or is defined twice" % func)
        why = self.refusal(text, quiet, home, defs, target)
        if why:
            return no(why)
        types = dict(target["params"])
        shapes = {p: L.shape(t) for p, t in target["params"] if t and p != "result"}
        changed = {p for p, t in target["params"] if t and L.bare(t)[1] == "&mut"}
        result = L.shape(target["ret"]) if target["ret"] and "result" not in types else None
        try:
            before, after = Clauses(shapes, None, changed, True), Clauses(shapes, result, changed, False)
            req = [before.clause(c) for c in spec.get("requires", [])]
            ens = [after.clause(c) for c in spec.get("ensures", [])]
        except (Unreadable, SyntaxError, ValueError, RecursionError):
            return None             # never check a different claim from the one written
        rows, marks, at = [], [], 0
        for kind, items in (("requires", req), ("ensures", ens)):
            for k, (code, value) in enumerate(items):
                for what, c in ((("a value for ", value),) if kind == "ensures" and value else ()) + (("", code),):
                    row = " %s %s;" % (kind, c)
                    marks.append((what, kind, k, at, at + len(row)))
                    rows.append(row)
                    at += len(row)
        lemma, held = [], []
        for code, value in req:             # a requires clause is read only where the ones before it hold
            if value:
                lemma.append("((%s) ==> %s)" % (" && ".join(held), value) if held else value)
            held.append(code)
        used = [p for p in shapes if shapes[p]]
        return {"text": text, "quiet": quiet, "home": home, "func": func, "spec": spec, "clauses": "".join(rows), "marks": marks,
                "native": " ".join(plug.native(quiet, func).split()), "requires": [c for c, _ in req],
                "ensures": [c for c, _ in ens], "params": [(p, shapes.get(p)) for p, _ in target["params"]],
                "lemma": lemma and " fun ap_defined(%s) { } spec ap_defined {%s aborts_if false; }" % (
                    ", ".join("%s: %s" % (p, L.bare(types[p])[0]) for p in used), "".join(" ensures %s;" % c for c in lemma))}

    @staticmethod
    def unit(plan, extra="", instead=None):
        """(module text with the spec block, offset of the first added clause)."""
        at, head = plan["home"]["insert"], " spec %s {" % plan["func"]
        block = instead if instead is not None else head + plan["clauses"] + extra + " aborts_if false; } "
        return plan["text"][:at] + block + plan["text"][at:], at + len(head)

    # --- the result --------------------------------------------------------------------------
    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None             # what an abort means is then part of the contract: not stated here
        plan = self.plan(text, func, spec)
        if plan is None or "status" in plan:
            return plan
        seconds, timeout = int(options.get("verify_seconds", SECONDS)), options.get("timeout", 150)
        unit, start = self.unit(plan)
        absurd, _ = self.unit(plan, " ensures false;")
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(self.prove, u, f, plan["home"], seconds, timeout) for u, f in [(unit, func), (absurd, func)] + (
                [(self.unit(plan, instead=plan["lemma"])[0], "ap_defined")] if plan["lemma"] else [])]
            got = [j.result() for j in jobs]
        base = {"translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"], "aborts_if": ["false"]}}
        if plan["native"]:
            base["native_contract"] = plan["native"]
        no = lambda why: dict(base, status="inconclusive", reason=why[:700])
        main = got[0]
        if main.get("error"):
            return no(main["error"])
        if not main["ok"]:
            return self.failure(plan, unit, start, main, base, no)
        if len(got) > 2 and not got[2].get("ok"):
            return no("a requires clause may have no value on some input (an index out of range or a division by zero in the clause): "
                      "the Move Prover could not prove that it always has one (%s)" % (
                          got[2].get("error") or "; ".join(e["message"] for e in got[2]["errors"])[:160] or got[2]["said"]))
        if got[1].get("ok"):
            return no("the Move Prover also proves `ensures false` for %s: no input meets its requires clauses, or no call "
                      "returns, so the proof says nothing about the code" % func)
        if got[1].get("error") or not got[1]["failed"] or not all(
                e["message"].startswith("post-condition does not hold") for e in got[1]["errors"]):
            return no("the Move Prover verified %s, but the check that its contract is not empty gave no clear answer: %s" % (
                func, got[1].get("error") or "; ".join(e["message"] for e in got[1]["errors"])[:200] or got[1]["said"]))
        own = "aborts_if" in plan["native"]
        claim = "for every input that meets the requires clauses%s: a call that returns meets every ensures clause%s, and no " \
                "call aborts%s. Termination and gas are not covered" % (
                    " (comment clauses and the function's own spec block)" if "requires" in plan["native"] else "",
                    "" if plan["ensures"] or "ensures" in plan["native"] else " (there is none)",
                    " except where the aborts_if clauses of its own spec block say so" if own else
                    " (overflow, division, cast, index, or an abort of the author's)")
        return dict(base, status="tool_proved", claim=claim, reason="the Move Prover verified %s: %s. With `ensures false` added it "
                    "is refuted, so the contract is not empty" % (func, claim))

    def failure(self, plan, unit, start, got, base, no):
        func, spec = plan["func"], plan["spec"]
        if not got["failed"]:
            return no("the Move Prover did not verify the file: %s" % (
                "; ".join("%s (line %s)" % (e["message"], e["line"]) for e in got["errors"])[:400] or got["said"]))
        lines, told, undefined = unit.split("\n"), [], False
        for e in got["errors"]:
            what = e["message"]
            if e["line"] and e["column"]:
                k = sum(len(r) + 1 for r in lines[:e["line"] - 1]) + e["column"] - 1 - start
                mark = next((m for m in plan["marks"] if m[3] <= k < m[4]), None)
                if mark:
                    undefined = undefined or bool(mark[0])
                    what += " [%s%s clause '%s']" % (mark[0], mark[1], spec[mark[1]][mark[2]])
            own = re.search(r"abort happened here with code (\S+)", e["text"])
            if own:
                what = "the function can abort with its own code %s on an input the requires clauses allow; the proof is of a " \
                       "function that does not abort, so exclude the case in a requires clause" % own.group(1)
            elif "abort happened here" in e["text"]:
                what = "the function can fail while it runs (overflow, division by zero, cast or index out of range)"
            told.append((what, bool(own)))
        reason = "the Move Prover could not prove %s: %s. A failed proof is not a counterexample" % (
            func, "; ".join(dict.fromkeys(w for w, _ in told)))
        if any(re.search(r"time.?out|out of resource|resource", e["message"], re.I) for e in got["errors"]):
            return no(reason)
        if undefined:           # that a clause has no value is not a failure of the function
            return no("the Move Prover could not prove that every ensures clause has a value on every input (no index out of range "
                      "and no division by zero in the clause itself): %s" % reason)
        inputs = self.values(plan, got["errors"][0]["text"])
        if inputs is None:
            return no(reason)
        from .. import testing
        real = testing.confirm(plan["text"], "move", func, spec, inputs)
        if real is None:        # after a loop, in a vector or for `exists` the printed values need not be a failing input
            return no("%s; the values the prover printed (%s) did not make the real function fail" % (
                reason, ", ".join("%s = %s" % kv for kv in inputs.items())[:200]))
        return dict(base, status="potential_counterexample", failures=[{
            "status": "potential_counterexample", "what": told[0][0], "line": None, "inputs": inputs,
            "reason": "values from the Move Prover's model"}])

    @staticmethod
    def values(plan, text):
        """{parameter: value} from the first values the prover prints for the function, or None."""
        first = {}
        for m in re.finditer(r"^\s*=\s+([a-z_]\w*) = (.+?)\s*$", text, re.M):
            first.setdefault(m.group(1), m.group(2))

        def read(s):
            s = s.strip()
            if s in ("true", "false"):
                return s == "true"
            m = re.fullmatch(r"(-?\d+)(?:[ui]\d+)?", s) or re.fullmatch(r'<\? Literal\("(\d+)(?:bv\d+)?"\)>', s)
            if m:
                return int(m.group(1))
            m = re.fullmatch(r'<\? List\(\[Literal\("-"\), Literal\("(\d+)"\)\]\)>', s)
            if m:
                return -int(m.group(1))
            m = re.fullmatch(r"vector\s*(?:<[^{\[]*>)?\s*[\[{](.*)[\]}]", s)
            if m:
                items, size, default = [], None, None       # vector{(size): 3, 7, default: 0}
                for x in plug.common.split(m.group(1)):
                    if x.startswith("(size):"):
                        size = int(x[7:])
                    elif x.startswith("default:"):
                        default = x[8:].strip()
                    else:
                        items.append(read(x))
                size = len(items) if size is None else size
                if not len(items) <= size <= 64 or len(items) < size and default is None:
                    raise ValueError(s)
                return items + [0 if default == "undef" else read(default) for _ in range(size - len(items))]
            raise ValueError(s)
        out = {}
        for p, shape in plan["params"]:
            try:
                out[p] = read(first[p])
                if shape is None or not plug.common.fits(out[p], shape):
                    return None
            except (KeyError, ValueError):
                return None
        return out


BACKEND = MoveProver()
