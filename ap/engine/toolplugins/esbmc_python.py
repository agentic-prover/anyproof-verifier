"""ESBMC on Python: k-induction, which can prove a loop without a written invariant (github.com/esbmc/esbmc, 8 or later).

ESBMC does not get the user's file. It gets a program printed here from the syntax tree, when every construct of the function
is in a small part of Python whose reading by ESBMC was tried out (docs/engineering/attacks/esbmc_python.py): parameters and
locals of type int and bool; + - * // %, comparisons, and, or, not, if-else, abs, min, max; if, while, `for` over a range,
break, continue, assert, raise, return; int and bool constants of the module; loop-free or looping helper functions of the
file that do not recurse. No list, string, float, class, library.

ESBMC's integers have 64 bits and Python's have no limit. So

  * every int argument is taken from -2**31 to 2**31 - 1, and
  * every operation is checked for overflow of 64 bits. Where one is possible nothing is claimed.

The result is a bounded proof with that limit named, or a proof when the requires clauses themselves keep every int argument
inside it (`0 <= n <= 1000`).

Written invariants are printed as assertions at the loop head. ESBMC checks them there and may use them in its induction step;
none is assumed. `raise` ends a run without a judgement, as in AnyProof's other tools; `1 // 0` is a failure. A proof under
requires clauses is asked again for an impossible result (backends.assist), so that an empty contract proves nothing.
"""
import ast
import os
import re
import subprocess
import sys
import tempfile

from .. import backends, procs

LOW, HIGH = -2 ** 31, 2 ** 31 - 1
OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%"}
COMPARE = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}

MARK = "  # a written invariant"


class Refused(Exception):
    pass


def kind_of(note):
    if isinstance(note, ast.Name) and note.id in ("int", "bool"):
        return note.id
    raise Refused("a type other than int and bool")


class Unit:
    """The functions to print, reached from the one that is asked about."""

    def __init__(self, text, reduced, invariants=True):
        tree = ast.parse(reduced)
        self.defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        self.constants, twice = {}, set()
        for n in tree.body:
            if isinstance(n, (ast.Assign, ast.AnnAssign)):
                for t in n.targets if isinstance(n, ast.Assign) else [n.target]:
                    if isinstance(t, ast.Name):
                        twice |= {t.id} & set(self.constants)
                        v = n.value
                        try:
                            v = ast.literal_eval(v)
                        except (ValueError, TypeError):
                            continue
                        if type(v) in (int, bool):
                            self.constants[t.id] = v
        for t in twice:
            self.constants.pop(t)
        from .. import universal
        self.invariants = universal.loop_invariants(text, {"line": 0, "end_line": len(text.split("\n"))}, "python") if invariants else {}
        self.done, self.open = {}, []

    def signature(self, f):
        a = f.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or f.decorator_list or f.returns is None:
            raise Refused("the form of %s" % f.name)
        return [(p.arg, kind_of(p.annotation)) for p in a.args], kind_of(f.returns)

    def function(self, name):
        if name in self.open:
            raise Refused("recursion")
        if name not in self.done:
            if name not in self.defs:
                raise Refused("the function %s" % name)
            self.open.append(name)
            self.done[name] = Body(self, self.defs[name]).text()
            self.open.pop()
        return self.signature(self.defs[name])


class Expr:
    """An expression of the code or of a clause: (text, kind). `names`: {source name: (printed name, kind)}."""

    def __init__(self, unit, names, defined=None, code=True):
        self.unit, self.names, self.defined, self.code = unit, names, defined, code

    def bool(self, n):
        t, k = self.go(n)
        return t if k == "bool" else "(%s != 0)" % t

    def int(self, n):
        t, k = self.go(n)
        return t if k == "int" else "(1 if %s else 0)" % t

    def go(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return repr(n.value), "bool"
            if type(n.value) is int and abs(n.value) < 2 ** 62:
                return str(n.value), "int"
            raise Refused("a constant that is not a small int or a bool")
        if isinstance(n, ast.Name):
            if n.id in self.names:
                if self.defined is not None and n.id not in self.defined:
                    raise Refused("%s may be read before it has a value" % n.id)
                return self.names[n.id]
            if n.id in self.unit.constants:
                return self.go(ast.Constant(self.unit.constants[n.id]))
            raise Refused("the name %s" % n.id)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(not %s)" % self.bool(n.operand), "bool"
            if isinstance(n.op, ast.USub):
                return "(0 - %s)" % self.int(n.operand), "int"
            if isinstance(n.op, ast.UAdd):
                return self.int(n.operand), "int"
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            return "(%s %s %s)" % (self.int(n.left), OPS[type(n.op)], self.int(n.right)), "int"
        if isinstance(n, ast.BoolOp):
            parts = [self.go(v) for v in n.values]
            if any(k != "bool" for _, k in parts):
                raise Refused("and/or between numbers")
            return "(%s)" % (" and " if isinstance(n.op, ast.And) else " or ").join(t for t, _ in parts), "bool"
        if isinstance(n, ast.Compare):
            sides, out = [n.left] + n.comparators, []
            if any(type(o) not in COMPARE for o in n.ops):
                raise Refused("a comparison other than == != < <= > >=")
            for a, o, b in zip(sides, n.ops, sides[1:]):
                out.append("(%s %s %s)" % (self.int(a), COMPARE[type(o)], self.int(b)))
            return out[0] if len(out) == 1 else "(%s)" % " and ".join(out), "bool"
        if isinstance(n, ast.IfExp):
            a, b = self.go(n.body), self.go(n.orelse)
            if a[1] != b[1]:
                a, b = (self.int(n.body), "int"), (self.int(n.orelse), "int")
            return "(%s if %s else %s)" % (a[0], self.bool(n.test), b[0]), a[1]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords and not any(isinstance(a, ast.Starred) for a in n.args):
            f, a = n.func.id, n.args
            if f in self.names or f in self.unit.constants:
                raise Refused("a call of a value")
            if f in self.unit.defs:
                if not self.code:
                    raise Refused("a clause that calls a function")
                params, ret = self.unit.function(f)
                if len(a) != len(params):
                    raise Refused("a call with another number of arguments")
                out = []
                for x, (_, k) in zip(a, params):
                    t, had = self.go(x)
                    if had != k:
                        raise Refused("an argument of another type")
                    out.append(t)
                return "f_%s(%s)" % (f, ", ".join(out)), ret
            if f == "abs" and len(a) == 1:
                self.plain(a)
                t = self.int(a[0])
                return "(%s if %s >= 0 else (0 - %s))" % (t, t, t), "int"
            if f in ("min", "max") and len(a) >= 2:
                self.plain(a)
                out, k = self.go(a[0])
                for x in a[1:]:
                    t, kx = self.go(x)
                    if "bool" in (k, kx):
                        raise Refused("min or max of bools")
                    out = "(%s if %s %s %s else %s)" % (t, t, "<" if f == "min" else ">", out, out)
                return out, "int"
            if f == "int" and len(a) == 1:
                return self.int(a[0]), "int"
            if f == "bool" and len(a) == 1:
                return self.bool(a[0]), "bool"
            if not self.code and f in ("implies",) and len(a) == 2:
                return "((not %s) or %s)" % (self.bool(a[0]), self.bool(a[1])), "bool"
        raise Refused("the form %s" % type(n).__name__)

    def plain(self, nodes):
        """These are printed more than once: a call among them would run more than once."""
        for n in nodes:
            if any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id in self.unit.defs for x in ast.walk(n)):
                raise Refused("a call inside abs, min or max")


class Body:
    def __init__(self, unit, f):
        self.unit, self.f, self.fresh = unit, f, 0
        self.counted = {}       # {line of a for loop: its variable}
        params, self.ret = unit.signature(f)
        self.names = {p: ("v_" + p, k) for p, k in params}
        self.params = params
        for n in ast.walk(f):
            if isinstance(n, (ast.FunctionDef, ast.Lambda, ast.ClassDef, ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Try, ast.With)) and n is not f:
                raise Refused("the form %s" % type(n).__name__)

    def text(self):
        self.written = set()        # locals that were declared with their type
        lines, defined = self.block(self.f.body, set(self.names), "    ", None)
        if defined is not None:
            raise Refused("a path without a return")
        head = "def f_%s(%s) -> %s:" % (self.f.name, ", ".join("v_%s: %s" % p for p in self.params), self.ret)
        # every local exists from the start: which path gives it its value is checked here, not by ESBMC
        local = ["    %s: %s = %s" % (t, k, "0" if k == "int" else "False") for v, (t, k) in self.names.items() if v not in dict(self.params)]
        return "\n".join([head] + local + lines)

    def expr(self, defined):
        return Expr(self.unit, self.names, defined)

    def assign(self, name, text, kind, pad):
        if name in self.names:
            if self.names[name][1] != kind:
                raise Refused("%s holds an int at one time and a bool at another" % name)
        else:
            self.names[name] = ("v_" + name, kind)
        return pad + "%s = %s" % (self.names[name][0], text)

    def invariant(self, line, defined, pad):
        out = []
        for c in self.unit.invariants.get(line, []):
            try:
                tree = clause(c)
                # between two rounds of a for loop its variable still has the last round's value
                if "old(" in c or any(isinstance(x, ast.Name) and x.id == self.counted.get(line) for x in ast.walk(tree)):
                    raise Refused("old(...) or the variable of the loop")
                out.append(pad + "assert %s%s" % (Expr(self.unit, self.names, defined, code=False).bool(tree), MARK))
            except Refused:
                pass            # it only helps the induction, so one that cannot be printed is left out
        return out

    def block(self, body, defined, pad, loop):
        """(lines, names that surely have a value afterwards, or None when the end is not reached)."""
        out = []
        for n in body:
            if defined is None:
                break           # nothing after a return is ever run
            e = self.expr(defined)
            if isinstance(n, ast.Pass) or isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant):
                continue
            if isinstance(n, (ast.Assign, ast.AnnAssign)):
                targets = n.targets if isinstance(n, ast.Assign) else [n.target]
                if n.value is None or not all(isinstance(t, ast.Name) for t in targets):
                    pairs = self.tuple(n, targets)
                    held = []
                    for t, v in pairs:          # all values first, as Python does
                        text, k = e.go(v)
                        self.fresh += 1
                        tmp = "t%d_%s" % (self.fresh, self.f.name)
                        self.names["%" + tmp] = (tmp, k)
                        out.append(pad + "%s = %s" % (tmp, text))
                        held.append((t.id, tmp, k))
                    for t, tmp, k in held:
                        out.append(self.assign(t, tmp, k, pad))
                        defined = defined | {t}
                    continue
                text, k = e.go(n.value)
                if isinstance(n, ast.AnnAssign) and kind_of(n.annotation) != k:
                    raise Refused("a local with another type than its note")
                for t in targets:
                    out.append(self.assign(t.id, text if t is targets[0] else self.names[targets[0].id][0], k, pad))
                    defined = defined | {t.id}
            elif isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name):
                v = ast.copy_location(ast.BinOp(ast.Name(n.target.id, ast.Load()), n.op, n.value), n)
                text, k = e.go(v)
                out.append(self.assign(n.target.id, text, k, pad))
            elif isinstance(n, ast.Return):
                if n.value is None:
                    raise Refused("a return without a value")
                text, k = e.go(n.value)
                if k != self.ret:
                    raise Refused("a result of another type than declared")
                out.append(pad + "return " + text)
                defined = None
            elif isinstance(n, ast.Raise):
                out += [pad + "__ESBMC_assume(False)", pad + "return " + ("0" if self.ret == "int" else "False")]
                defined = None
            elif isinstance(n, ast.Assert):
                out.append(pad + "assert " + e.bool(n.test))
            elif isinstance(n, ast.If):
                test = e.bool(n.test)
                a, da = self.block(n.body, defined, pad + "    ", loop)
                b, db = self.block(n.orelse, defined, pad + "    ", loop)
                out += [pad + "if %s:" % test] + (a or [pad + "    pass"]) + ([pad + "else:"] + b if b else [])
                defined = da if db is None else db if da is None else da & db
            elif isinstance(n, (ast.Break, ast.Continue)):
                if loop is None:
                    raise Refused("break outside a loop")
                if isinstance(n, ast.Continue):
                    out += self.invariant(loop, defined, pad)
                out.append(pad + ("break" if isinstance(n, ast.Break) else "continue"))
                return out, None
            elif isinstance(n, ast.While) and not n.orelse:
                out += self.invariant(n.lineno, defined, pad)
                test = e.bool(n.test)
                inner, d = self.block(n.body, defined, pad + "    ", n.lineno)
                out += [pad + "while %s:" % test] + (inner or [pad + "    pass"])
                if d is not None:
                    out += self.invariant(n.lineno, defined, pad + "    ")
            elif isinstance(n, ast.For) and not n.orelse and isinstance(n.target, ast.Name) and isinstance(n.iter, ast.Call) \
                    and isinstance(n.iter.func, ast.Name) and n.iter.func.id == "range" and "range" not in self.unit.defs and not n.iter.keywords \
                    and 1 <= len(n.iter.args) <= 3:
                a = n.iter.args
                step = 1
                if len(a) == 3:
                    try:
                        step = ast.literal_eval(a[2])
                    except ValueError:
                        raise Refused("a step that is not a constant")
                    if type(step) is not int or step == 0:
                        raise Refused("a step that is not a constant")
                self.fresh += 1
                c, stop = "c%d_%s" % (self.fresh, self.f.name), "s%d_%s" % (self.fresh, self.f.name)
                self.names["%" + c], self.names["%" + stop] = (c, "int"), (stop, "int")
                out += [pad + "%s = %s" % (c, "0" if len(a) == 1 else e.int(a[0])), pad + "%s = %s" % (stop, e.int(a[0] if len(a) == 1 else a[1]))]
                self.counted[n.lineno] = n.target.id
                out += self.invariant(n.lineno, defined, pad)
                out += [pad + "while %s %s %s:" % (c, "<" if step > 0 else ">", stop), self.assign(n.target.id, c, "int", pad + "    "),
                        pad + "    %s = (%s + %d)" % (c, c, step)]
                inner, d = self.block(n.body, defined | {n.target.id}, pad + "    ", n.lineno)
                out += inner
                if d is not None:
                    out += self.invariant(n.lineno, defined, pad + "    ")
            else:
                raise Refused("the form %s" % type(n).__name__)
        return out, defined

    @staticmethod
    def tuple(n, targets):
        t = targets[0]
        if isinstance(n, ast.Assign) and len(targets) == 1 and isinstance(t, ast.Tuple) and isinstance(n.value, ast.Tuple) \
                and len(t.elts) == len(n.value.elts) and all(isinstance(x, ast.Name) for x in t.elts):
            return list(zip(t.elts, n.value.elts))
        raise Refused("an assignment to something other than names")


def clause(text):
    from .. import langtest
    try:
        return langtest.clause_tree(text)
    except (langtest.Unreadable, ValueError, RecursionError, SyntaxError):
        raise Refused("a clause that cannot be read")


def confined(requires, ints):
    """True when the clauses keep every int parameter between two constants inside the limit."""
    low, high = set(), set()

    def number(n):
        try:
            v = ast.literal_eval(n)
        except (ValueError, TypeError):
            return None
        return v if type(v) is int else None

    def look(n):
        if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
            for v in n.values:
                look(v)
        if isinstance(n, ast.Compare):
            sides = [n.left] + n.comparators
            for i, a in enumerate(sides):
                if not isinstance(a, ast.Name):
                    continue
                for j, b in enumerate(sides):
                    v, between = number(b), n.ops[min(i, j):max(i, j)]
                    if v is None or i == j or not LOW <= v <= HIGH:
                        continue
                    up = all(isinstance(o, (ast.Lt, ast.LtE)) for o in between)
                    down = all(isinstance(o, (ast.Gt, ast.GtE)) for o in between)
                    same = all(isinstance(o, ast.Eq) for o in between)
                    if same or (up if i < j else down):
                        high.add(a.id)
                    if same or (down if i < j else up):
                        low.add(a.id)
    for r in requires:
        look(r)
    return all(p in low and p in high for p in ints)


def program(text, func, spec, invariants=True):
    """(the program, parameters with kinds, whether the requires clauses confine the integers)."""
    from .. import universal
    if "." in func or not spec or any(v for k, v in spec.items() if k not in ("requires", "ensures")):
        raise Refused("a method, or a contract with other clauses")
    if not spec.get("ensures"):
        raise Refused("no ensures clause")
    try:
        reduced = universal.gate_python(text, func)
    except (universal.Refused, SyntaxError, ValueError, RecursionError) as e:
        raise Refused(str(e))
    unit = Unit(text, reduced, invariants)
    params, ret = unit.function(func)
    if not params:
        raise Refused("no parameters")
    names = {p: ("ap_" + p, k) for p, k in params}
    trees = [clause(c) for c in spec.get("requires", [])]
    if "result" in names or any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "old" for t in trees for x in ast.walk(t)):
        raise Refused("a name that has a meaning in clauses")
    lines = list(unit.done.values()) + [""]
    for p, k in params:
        lines.append("ap_%s: %s = nondet_%s()" % (p, k, k))
        if k == "int":
            lines.append("__ESBMC_assume(ap_%s >= %d and ap_%s <= %d)" % (p, LOW, p, HIGH))
    for t in trees:             # in order: a later one is read only where the earlier hold
        lines.append("__ESBMC_assume(%s)" % Expr(unit, names, code=False).bool(t))
    lines.append("ap_result: %s = f_%s(%s)" % (ret, func, ", ".join("ap_" + p for p, _ in params)))
    after = dict(names, result=("ap_result", ret))

    class Old(ast.NodeTransformer):
        def visit_Call(self, n):        # the parameters are plain values: their value on entry is their value
            return self.visit(n.args[0]) if isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1 else self.generic_visit(n)
    for c in spec["ensures"]:
        lines.append("assert %s" % Expr(unit, after, code=False).bool(Old().visit(clause(c))))
    return "\n".join(lines) + "\n", params, confined(trees, [p for p, k in params if k == "int"])


class EsbmcPython(backends.Backend):
    name, langs, method, adapter, on_request = "esbmc-python", ("python",), backends.BOUNDED, True, False
    trust = ("ESBMC's Python frontend and its SMT solver, on a program that AnyProof prints from the function; integers of 64 bits "
             "with every operation checked for overflow")
    install = "release 8 or later from github.com/esbmc/esbmc, unpacked under ~/.anyproof/tools/esbmc"
    SECONDS = 20
    turn = 0        # it can prove: asked before the tools that only search

    def detect(self):
        exe = backends.find_tool("esbmc")
        v = exe and backends._version([exe, "--version"])
        m = re.search(r"version (\d+)", v or "")
        return v if m and int(m[1]) >= 8 else None

    def check(self, text, lang, func, spec, options, invariants=True):
        if lang != "python":
            return None
        try:
            code, params, whole = program(text, func, spec, invariants)
        except Refused:
            return None
        except (SyntaxError, ValueError, KeyError, AttributeError, TypeError, RecursionError):
            return None
        seconds = 5 if os.environ.get("ANYPROOF_QUICK") else min(int((options or {}).get("timeout") or self.SECONDS), self.SECONDS)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "ap_unit.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(code)
            try:
                r = procs.call([backends.find_tool("esbmc"), path, "--overflow-check", "--k-induction", "--max-k-step", "30"] + (
                               ["--memlimit", "4g"] if sys.platform.startswith("linux") else []),      # macOS refuses the limit
                               capture_output=True, text=True, timeout=seconds, cwd=d, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "ESBMC did not decide it within %d seconds" % seconds}
            except OSError as e:
                return {"status": "inconclusive", "reason": "ESBMC could not run: %s" % e}
        said = r.stdout + r.stderr
        if r.returncode == 0 and "VERIFICATION SUCCESSFUL" in said and "VERIFICATION FAILED" not in said and re.search(
                r"Solution found by the (inductive step|forward condition)", said):
            if whole:
                return {"status": "tool_proved", "reason": "ESBMC proved the contract by k-induction for every input the requires clauses allow; "
                        "no operation leaves 64 bits. Termination is not claimed"}
            limit = "integer arguments from -2147483648 up to 2147483647" if any(k == "int" for _, k in params) else None
            return {"status": "bounded_no_violation", "within": limit, "reason": "ESBMC proved the contract by k-induction for integer arguments from "
                    "-2147483648 to 2147483647; no operation leaves 64 bits. Termination is not claimed"} if limit else {
                    "status": "tool_proved", "reason": "ESBMC proved the contract by k-induction. Termination is not claimed"}
        if "VERIFICATION FAILED" in said and "Violated property" in said:
            what = said.split("Violated property:")[-1].strip().split("\n")
            at = re.search(r" line (\d+)", what[0])
            if at and invariants and MARK in code.split("\n")[int(at[1]) - 1]:
                # the invariant is wrong, which says nothing about the contract
                return self.check(text, lang, func, spec, options, invariants=False)
            if "overflow" in " ".join(what[:4]):
                return {"status": "inconclusive", "reason": "an operation could leave the 64 bits of ESBMC's integers, so its answer would not be about Python's"}
            inputs = {}
            for p, k in params:
                m = re.findall(r"^\s*ap_%s = (-?\w+)" % re.escape(p), said, re.M)
                if not m:           # not mentioned: its value plays no part
                    inputs[p] = False if k == "bool" else 0
                    continue
                v = m[0]
                inputs[p] = (v in ("TRUE", "True", "true", "1")) if k == "bool" else int(v) if re.fullmatch(r"-?\d+", v) else None
            item = {"status": "potential_counterexample", "what": what[1].strip()[:160] if len(what) > 1 else "a failure", "line": None,
                    "reason": "reported by ESBMC; not replayed by AnyProof"}
            if len(inputs) == len(params) and None not in inputs.values():
                item["inputs"] = inputs
            return {"status": "potential_counterexample", "failures": [item], "reason": "ESBMC reports an input that breaks the contract"}
        return {"status": "inconclusive", "reason": "ESBMC could not decide it (%s)" % next(
            (l.strip()[:120] for l in reversed(said.split("\n")) if "VERIFICATION" in l or "ERROR" in l), "no answer")}


BACKEND = EsbmcPython()
