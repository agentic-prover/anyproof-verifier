"""CrossHair: symbolic execution of the real Python function with an SMT solver.

What is sent to the tool is a temporary module: the file reduced by AnyProof's own gate to the
function and what it uses (nothing else in the file is executed), and two wrapper functions that
state the written contract as Python:

    _ap_check   returns at once when a requires clause is false, calls the real function,
                evaluates every ensures clause, and raises when one is false, when the function
                raises an exception it did not raise on purpose (one that does not come from a
                `raise` statement of the function itself), or when a clause cannot be evaluated;
    _ap_reach   the same, but raises only when the call returned and every clause held, so that
                "no violation" is never reported for a contract no explored input satisfies.

`crosshair check` is run on that module with a time limit for each of the two. A counterexample is
the call CrossHair prints; its arguments are returned as inputs and AnyProof runs the real function
on them. Nothing found within the limit is "bounded_no_violation": CrossHair searches paths, it
does not prove. Its own "Confirmed over all paths" is reported in the reason and still as bounded.

The contract is stated exactly or not at all (check returns None):
  - only requires and ensures clauses (no raises clauses, no separate(...));
  - parameters of type int, bool, str, and lists, dicts, tuples and Optional of these;
  - no float anywhere (CrossHair reasons about floats approximately);
  - a clause is evaluated as Python. An index below zero, or any clause that raises while being
    evaluated, makes the result inconclusive: there Python's reading and the
    clause language's reading differ, so neither a pass nor a failure is reported.
"""
import ast
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

from .. import procs, names
from ..backends import BOUNDED, Backend, find_tool

PREFIX = "_ap_"
# names a clause may use besides the parameters, `result` and the variables it binds itself
BUILTINS = {"len", "abs", "min", "max", "all", "any", "range", "sum", "ord", "chr", "sorted", "set", "list", "tuple",
            "str", "int", "bool", "enumerate", "zip", "reversed", "isinstance", "dict", "frozenset", "divmod"}
HELPERS = {"implies", "tdiv", "rem"}
# methods that read a value and change nothing
METHODS = {"startswith", "endswith", "upper", "lower", "strip", "lstrip", "rstrip", "count", "index", "find", "rfind",
           "keys", "values", "items", "get", "isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower",
           "split", "join", "replace", "title", "capitalize", "swapcase"}
NODES = (ast.Expression, ast.BoolOp, ast.UnaryOp, ast.BinOp, ast.Compare, ast.IfExp, ast.Constant, ast.Name,
         ast.Subscript, ast.Slice, ast.Call, ast.Attribute, ast.GeneratorExp, ast.ListComp, ast.SetComp,
         ast.comprehension, ast.Tuple, ast.List, ast.Set, ast.Dict, ast.Load, ast.Store,
         ast.And, ast.Or, ast.Not, ast.USub, ast.UAdd, ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Pow,
         ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.In, ast.NotIn, ast.Is, ast.IsNot,
         ast.BitAnd, ast.BitOr, ast.BitXor, ast.LShift, ast.RShift, ast.Invert)
FLOATY = {"float", "round", "complex", "math", "cmath", "statistics", "fractions", "decimal", "Fraction", "Decimal"}

PRELUDE = '''

import builtins as _ap_b
import copy as _ap_copy


class _ApFail(Exception):
    pass


class _ApUneval(Exception):
    pass


def _ap_implies(a, b):
    return (not a) or b


def _ap_tdiv(a, b):
    q = _ap_b.abs(a) // _ap_b.abs(b)
    return q if (a < 0) == (b < 0) else -q


def _ap_rem(a, b):
    return a - b * _ap_tdiv(a, b)


def _ap_at(x, i):
    # an index below zero counts from the end in Python and is no element in the clause language
    if _ap_b.isinstance(i, _ap_b.int) and not _ap_b.isinstance(x, _ap_b.dict) and i < 0:
        raise _ApUneval("index below zero")
    return x[i]


def _ap_meant(e):
    """True when the exception comes from a `raise` statement of the function itself."""
    tb = e.__traceback__
    if tb is None:
        return False
    while tb.tb_next is not None:
        tb = tb.tb_next
    return tb.tb_frame.f_code is _ap_fn.__code__ and tb.tb_lineno in _AP_RAISE_LINES
'''


class Unstatable(Exception):
    pass


def split_implies(text):
    """`A ==> B` at any bracket depth becomes _ap_implies((A), (B)); the arrow binds weakest
    inside its bracket and to the right."""
    if "==>" not in text:
        return text
    if '"' in text or "'" in text:
        raise Unstatable("==> in a clause with a string literal")
    depth, at = 0, None
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith("==>", i):
            at = i
            break
    if at is not None:
        return "%simplies((%s), (%s))" % (PREFIX, split_implies(text[:at]), split_implies(text[at + 3:]))
    # the arrow is inside brackets: rewrite the bracket part that holds the first one
    first = text.index("==>")
    depth, start = 0, None
    for i in range(first - 1, -1, -1):
        ch = text[i]
        if ch in ")]}":
            depth += 1
        elif ch in "([{":
            if depth == 0:
                start = i + 1
                break
            depth -= 1
        elif ch == "," and depth == 0:
            start = i + 1
            break
    depth, end = 0, None
    for i in range(first, len(text)):
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth == 0:
                end = i
                break
            depth -= 1
        elif ch == "," and depth == 0:
            end = i
            break
    if start is None or end is None:
        raise Unstatable("unbalanced brackets")
    return split_implies(text[:start] + " " + split_implies(text[start:end]) + text[end:])


class Clause(ast.NodeTransformer):
    """One clause as a Python expression of the wrapper. Raises Unstatable for anything outside
    the forms listed in this module."""

    def __init__(self, params):
        self.params, self.bound, self.in_old, self.uses_old = params, [], False, set()

    def convert(self, text):
        try:
            tree = ast.parse(split_implies(text.strip()), mode="eval")
        except SyntaxError:
            raise Unstatable("the clause does not parse")
        for n in ast.walk(tree):
            if not isinstance(n, NODES):
                raise Unstatable("the form %s" % type(n).__name__)
            if isinstance(n, ast.Constant) and type(n.value) not in (bool, int, str, type(None)):
                raise Unstatable("a constant that is not an integer, a bool, a str or None")
            if isinstance(n, ast.comprehension) and (n.is_async or not isinstance(n.target, ast.Name)):
                raise Unstatable("a 'for' that does not bind one plain name")
        return ast.unparse(ast.fix_missing_locations(self.visit(tree)))

    @staticmethod
    def builtin(name):
        return ast.Attribute(value=ast.Name(id=PREFIX + "b", ctx=ast.Load()), attr=name, ctx=ast.Load())

    def binding(self, names, visit):
        for v in names:
            if v.startswith(PREFIX) or v == "result":
                raise Unstatable("a bound variable named %s" % v)
        self.bound.append(set(names))
        try:
            return visit()
        finally:
            self.bound.pop()

    def visit_Name(self, n):
        if any(n.id in b for b in self.bound):
            return n
        if n.id in self.params:
            if self.in_old:
                self.uses_old.add(n.id)
                return ast.Name(id=PREFIX + "old_" + n.id, ctx=ast.Load())
            return n
        if n.id == "result":
            return n
        if n.id in BUILTINS:
            return self.builtin(n.id)
        raise Unstatable("the name %s" % n.id)

    def visit_Attribute(self, n):
        raise Unstatable("an attribute outside a method call")

    def visit_Subscript(self, n):
        value = self.visit(n.value)
        if isinstance(n.slice, ast.Slice):
            return ast.Subscript(value=value, slice=self.generic_visit(n.slice), ctx=ast.Load())
        return ast.Call(func=ast.Name(id=PREFIX + "at", ctx=ast.Load()), args=[value, self.visit(n.slice)], keywords=[])

    def comprehension(self, n):
        # one generator at a time: the iterable is read outside the scope of its own variable
        def go(gens):
            if not gens:
                elt = self.visit(n.elt)
                return elt, []
            g = gens[0]
            it = self.visit(g.iter)

            def inner():
                ifs = [self.visit(c) for c in g.ifs]
                elt, rest = go(gens[1:])
                return elt, [ast.comprehension(target=g.target, iter=it, ifs=ifs, is_async=0)] + rest
            return self.binding([g.target.id], inner)
        elt, gens = go(n.generators)
        return type(n)(elt=elt, generators=gens)

    visit_GeneratorExp = visit_ListComp = visit_SetComp = comprehension

    def visit_Call(self, n):
        if n.keywords or any(isinstance(a, ast.Starred) for a in n.args):
            raise Unstatable("a call with keywords or a starred argument")
        if isinstance(n.func, ast.Attribute):
            if n.func.attr not in METHODS:
                raise Unstatable("the method %s" % n.func.attr)
            return ast.Call(func=ast.Attribute(value=self.visit(n.func.value), attr=n.func.attr, ctx=ast.Load()),
                            args=[self.visit(a) for a in n.args], keywords=[])
        if not isinstance(n.func, ast.Name) or any(n.func.id in b for b in self.bound) or n.func.id in self.params:
            raise Unstatable("a call of something that is not a known function")
        f, a = n.func.id, n.args
        if f == PREFIX + "implies":         # written by split_implies for `==>`
            f = "implies"
        if f == "old":
            if len(a) != 1 or self.in_old:
                raise Unstatable("old(...) with other than one argument, or inside old(...)")
            # a parameter inside old(...) is its value on entry; a bound variable is itself
            self.in_old = True
            try:
                return self.visit(a[0])
            finally:
                self.in_old = False
        if f in ("forall", "exists"):
            if len(a) != 4 or not isinstance(a[0], ast.Name):
                raise Unstatable("%s(...) not of the form %s(k, lo, hi, condition)" % (f, f))
            k = a[0].id
            if k in self.params:
                raise Unstatable("a bound variable with the name of a parameter")
            lo, hi = self.visit(a[1]), self.visit(a[2])
            body = self.binding([k], lambda: self.visit(a[3]))
            span = ast.Call(func=ast.Name(id=PREFIX + "span", ctx=ast.Load()), args=[lo, hi], keywords=[])
            gen = ast.GeneratorExp(elt=body, generators=[ast.comprehension(
                target=ast.Name(id=k, ctx=ast.Store()), iter=span, ifs=[], is_async=0)])
            return ast.Call(func=self.builtin("all" if f == "forall" else "any"), args=[gen], keywords=[])
        if f in HELPERS:
            if len(a) != 2:
                raise Unstatable("%s(...) with other than two arguments" % f)
            return ast.Call(func=ast.Name(id=PREFIX + f, ctx=ast.Load()), args=[self.visit(x) for x in a], keywords=[])
        if f in BUILTINS:
            return ast.Call(func=self.builtin(f), args=[self.visit(x) for x in a], keywords=[])
        raise Unstatable("the function %s" % f)


SPAN = '''

def _ap_span(lo, hi):
    # forall(k, lo, hi, ...) ranges over integers: anything else has no meaning here
    if not (_ap_b.isinstance(lo, _ap_b.int) and _ap_b.isinstance(hi, _ap_b.int)):
        raise _ApUneval("bounds that are not integers")
    return _ap_b.range(lo, hi)
'''


def annotation(n, typing_names):
    """The parameter type as text for the wrapper (built-in generics only), or Unstatable."""
    if isinstance(n, ast.Constant) and n.value is None:
        return "None"
    if isinstance(n, ast.Name):
        if n.id in ("int", "bool", "str"):
            return n.id
        raise Unstatable("a parameter of type %s" % n.id)
    if isinstance(n, ast.Subscript) and isinstance(n.value, ast.Name):
        head = n.value.id
        args = list(n.slice.elts) if isinstance(n.slice, ast.Tuple) else [n.slice]
        if head in ("List", "Dict", "Tuple", "Optional") and head not in typing_names:
            raise Unstatable("%s is not imported from typing" % head)
        if head in ("list", "List") and len(args) == 1:
            return "list[%s]" % annotation(args[0], typing_names)
        if head in ("dict", "Dict") and len(args) == 2:
            key = annotation(args[0], typing_names)
            if key not in ("int", "str"):
                raise Unstatable("a dict whose keys are not integers or strings")
            return "dict[%s, %s]" % (key, annotation(args[1], typing_names))
        if head in ("tuple", "Tuple") and args:
            if len(args) == 2 and isinstance(args[1], ast.Constant) and args[1].value is Ellipsis:
                return "tuple[%s, ...]" % annotation(args[0], typing_names)
            return "tuple[%s]" % ", ".join(annotation(a, typing_names) for a in args)
        if head == "Optional" and len(args) == 1:
            return "%s | None" % annotation(args[0], typing_names)
    raise Unstatable("a parameter type outside int, bool, str, list, dict, tuple and Optional of these")


def floaty(tree):
    for n in ast.walk(tree):
        if isinstance(n, ast.Div) or (isinstance(n, ast.Constant) and type(n.value) in (float, complex)):
            return True
        if isinstance(n, ast.Name) and n.id in FLOATY:
            return True
    return False


def build(text, func, spec):
    """(module text, first line of _ap_check, first line of _ap_reach, parameter names)."""
    from .. import universal
    if not spec or set(k for k, v in spec.items() if v) - {"requires", "ensures"}:
        raise Unstatable("a contract with clauses other than requires and ensures")
    requires, ensures = list(spec.get("requires") or []), list(spec.get("ensures") or [])
    if not requires and not ensures:
        raise Unstatable("no contract")
    if "." in func or re.search(r"\b_(?:ap_|Ap|AP_)", text):
        raise Unstatable("a method, or a file that uses the wrapper's own names")
    try:
        # AnyProof's gate for running a function on chosen inputs: it reads nothing but its
        # arguments, constants of the file, harmless built-ins and other such functions. What
        # comes back is the file with everything else blanked out.
        reduced = universal.gate_python(text, func)
        whole, tree = ast.parse(text), ast.parse(reduced)
        why = names.set_order(reduced)
        if why:
            raise Unstatable(why)
    except universal.Refused as e:
        raise Unstatable("the function reaches outside itself: %s" % e)
    except (SyntaxError, ValueError, RecursionError) as e:
        raise Unstatable("the file cannot be read: %s" % e)
    node = next((n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == func), None)
    if node is None:
        raise Unstatable("not a function at the top of the file")
    a = node.args
    if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or node.decorator_list:
        raise Unstatable("parameters other than plain positional ones")
    params = [p.arg for p in a.args]
    if not params or any(p.annotation is None for p in a.args):
        raise Unstatable("no parameters, or a parameter without a declared type")
    if any(p in ("result", func) or p in BUILTINS or p in HELPERS or p in ("old", "forall", "exists") for p in params):
        raise Unstatable("a parameter whose name has a meaning in clauses")
    if floaty(tree):
        raise Unstatable("floating-point arithmetic, which CrossHair models approximately")
    for n in tree.body:
        # an exception raised on purpose by a helper: whether that is a failure is not CrossHair's to say
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n is not node and any(
                isinstance(x, (ast.Raise, ast.Assert)) for x in ast.walk(n)):
            raise Unstatable("a helper that raises")
    typing_names = set()
    for n in whole.body:
        if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "typing":
            typing_names.update(x.name for x in n.names if x.asname is None)
    typing_names -= {n.name for n in whole.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    types = [annotation(p.annotation, typing_names) for p in a.args]
    clause = Clause(set(params))
    req, ens = [], []
    for c in requires:
        if re.match(r"^\s*separate\(", c):
            raise Unstatable("separate(...)")
        req.append(clause.convert(c))
        if clause.uses_old:
            raise Unstatable("old(...) in a requires clause")
        if any(isinstance(x, ast.Name) and x.id == "result" for x in ast.walk(ast.parse(req[-1]))):
            raise Unstatable("result in a requires clause")
    ens = [clause.convert(c) for c in ensures]
    if floaty(ast.parse("\n".join(req + ens) or "0")):
        raise Unstatable("floating-point arithmetic in a clause")
    head = "from __future__ import annotations\n"
    shift = 1                               # every line of the reduced file moved down by one
    raise_lines = sorted({ln + shift for x in ast.walk(node) if isinstance(x, ast.Raise)
                          for ln in range(x.lineno, (x.end_lineno or x.lineno) + 1)})
    sig = ", ".join("%s: %s" % (p, t) for p, t in zip(params, types))
    call = "%sfn(%s)" % (PREFIX, ", ".join(params))

    def wrapper(name, reach):
        quiet = "return" if reach else None
        rows = ["def %s(%s) -> None:" % (name, sig), '    """', "    post: True", '    """']
        for j, c in enumerate(req):
            # clauses in the order written: a later one is read only where the earlier ones hold
            rows += ["    try:", "        %sheld = True if (%s) else False" % (PREFIX, c),
                     "    except Exception:",
                     "        " + (quiet or 'raise _ApFail("anyproof unreq %d")' % j),
                     "    if not %sheld:" % PREFIX, "        return"]
        for p in sorted(clause.uses_old):
            rows.append("    %sold_%s = %scopy.deepcopy(%s)" % (PREFIX, p, PREFIX, p))
        rows += ["    try:", "        result = " + call,
                 "    except RecursionError:",
                 "        " + (quiet or 'raise _ApFail("anyproof recursion")'),
                 "    except Exception as %se:" % PREFIX,
                 "        if %smeant(%se):" % (PREFIX, PREFIX), "            return",
                 "        " + (quiet or 'raise _ApFail("anyproof raised " + type(%se).__name__)' % PREFIX)]
        for j, c in enumerate(ens):
            rows += ["    try:", "        %sheld = True if (%s) else False" % (PREFIX, c),
                     "    except Exception:",
                     "        " + (quiet or 'raise _ApFail("anyproof uneval %d")' % j),
                     "    if not %sheld:" % PREFIX,
                     "        " + (quiet or 'raise _ApFail("anyproof ensures %d")' % j)]
        if reach:
            rows.append('    raise _ApFail("anyproof reached")')
        return rows

    top = head + reduced.rstrip("\n") + "\n" + PRELUDE + SPAN + "\n\n%sfn = %s\n_AP_RAISE_LINES = frozenset(%r)\n\n\n" % (
        PREFIX, func, raise_lines)
    first = top.count("\n") + 1
    check = wrapper(PREFIX + "check", False)
    second = first + len(check) + 2
    module = top + "\n".join(check) + "\n\n\n" + "\n".join(wrapper(PREFIX + "reach", True)) + "\n"
    ast.parse(module)                       # a wrapper that is not Python is never sent
    return module, first, second, params


def call_inputs(row, name, params):
    """{parameter: value} from `... when calling name(...)`, or None when the call cannot be read."""
    at = row.find("when calling %s(" % name)
    if at < 0:
        return None
    text = row[at + len("when calling "):].strip()
    for cut in (None, text.rfind(" (which ")):
        try:
            call = ast.parse(text if cut is None else text[:cut], mode="eval").body
            break
        except SyntaxError:
            call = None
        if cut is not None and cut < 0:
            break
    if not isinstance(call, ast.Call):
        return None
    try:
        got = {p: ast.literal_eval(v) for p, v in zip(params, call.args)}
        got.update({k.arg: ast.literal_eval(k.value) for k in call.keywords})
    except (ValueError, SyntaxError, TypeError, MemoryError, RecursionError):
        return None
    return got if set(got) == set(params) else None


class CrossHair(Backend):
    name, langs, method, adapter = "crosshair", ("python",), BOUNDED, True
    executes_code = True
    same_gate, on_request = True, False     # it runs only what AnyProof's own method runs as well, so it is asked by default
    trust = ("CrossHair's symbolic execution of the real Python function and its SMT solver; a search over paths "
             "within a time limit, so absence of a violation is not a proof; the contract as restated in Python "
             "by AnyProof")
    install = "pip install crosshair-tool"
    SECONDS = 5                 # CPU seconds for each of the two conditions (--per_condition_timeout)

    def command(self):
        """How CrossHair is started: as a module of this Python when it is installed here (the
        `crosshair` script is not relied on: its first line names one interpreter path), else
        the script on the PATH."""
        try:
            found = importlib.util.find_spec("crosshair")       # looked up, not imported
            here = found is not None and bool(found.submodule_search_locations)
        except (ImportError, ValueError, AttributeError):
            here = False
        if here:
            return [sys.executable, "-I", "-m", "crosshair"]
        exe = find_tool("crosshair", extra=[os.path.dirname(sys.executable)])
        return [exe] if exe else None

    def detect(self):
        cmd = self.command()
        if not cmd:
            return None
        try:
            if len(cmd) > 1:
                r = procs.call(cmd[:2] + ["-c", "import importlib.metadata as m; "
                                              "print('crosshair-tool', m.version('crosshair-tool'))"],
                                   capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
                return r.stdout.strip()[:80] if r.returncode == 0 and r.stdout.strip() else None
            r = procs.call(cmd + ["check", "--help"], capture_output=True, text=True, timeout=60,
                               stdin=subprocess.DEVNULL)
            return "crosshair-tool (version not reported)" if r.returncode == 0 else None
        except (OSError, subprocess.TimeoutExpired):
            return None

    def seconds(self, options):
        try:
            if os.environ.get("ANYPROOF_QUICK"):
                return 2
            return max(1, int(options.get("timeout") or os.environ.get("ANYPROOF_CROSSHAIR_SECONDS") or self.SECONDS))
        except (TypeError, ValueError):
            return self.SECONDS

    def check(self, text, lang, func, spec, options):
        if lang != "python":
            return None
        try:
            module, first, second, params = build(text, func, spec)
        except Unstatable:
            return None             # never check a different claim from the one written
        except (SyntaxError, ValueError, RecursionError, KeyError, AttributeError, TypeError):
            return None
        cmd = self.command()
        if not cmd:
            return None
        limit = self.seconds(options)
        bound = "%d CPU seconds of path search" % limit
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            path = os.path.join(d, "ap_unit_under_check.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(module)
            env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
            try:
                r = procs.call(cmd + ["check", "--report_all", "--analysis_kind", "PEP316",
                                          "--per_condition_timeout", str(limit), path],
                                   capture_output=True, text=True, timeout=4 * limit + 60, cwd=d,
                                   stdin=subprocess.DEVNULL, env=env)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "CrossHair did not finish within %d seconds" % (4 * limit + 60)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "CrossHair could not run: %s" % e}
        rows = {"check": [], "reach": []}
        for line in r.stdout.split("\n"):
            m = re.match(r"^(.*):(\d+): (error|info|warning): (.*)$", line)
            if m and os.path.basename(m.group(1)) == "ap_unit_under_check.py":
                n = int(m.group(2))
                rows["reach" if n >= second else "check"].append((n >= first, m.group(3), m.group(4)))
        errors = {k: [t for inside, kind, t in v if kind == "error"] for k, v in rows.items()}
        outside = [t for k in rows for inside, kind, t in rows[k] if kind == "error" and not inside]
        if r.returncode not in (0, 1) or outside or not (rows["check"] and rows["reach"]):
            said = (outside or [x for x in (r.stderr or r.stdout).strip().split("\n") if x.strip()][-1:] or [""])[0]
            return {"status": "inconclusive", "reason": "CrossHair could not analyse this function: %s" % said[:200]}
        for t in errors["check"]:
            inputs = call_inputs(t, PREFIX + "check", params)
            shown = (" on %r" % (inputs,))[:200] if inputs is not None else ""
            m = re.match(r"^_ApFail: anyproof (ensures|uneval|unreq|raised|recursion)\s*(\S*)", t)
            if not m:
                return {"status": "inconclusive", "reason": "CrossHair reported something that is not a result "
                        "about the contract: %s" % t[:200]}
            kind, arg = m.group(1), m.group(2)
            if kind == "uneval":
                return {"status": "inconclusive", "reason": "the ensures clause '%s' cannot be evaluated as Python%s, "
                        "so CrossHair's search says nothing about it" % (spec["ensures"][int(arg)], shown)}
            if kind == "unreq":
                return {"status": "inconclusive", "reason": "the requires clause '%s' cannot be evaluated as Python%s, "
                        "so it does not say whether that input is allowed" % (spec["requires"][int(arg)], shown)}
            if kind == "recursion":
                return {"status": "inconclusive", "reason": "the function exceeded the recursion limit%s" % shown}
            what = ("ensures clause violated: " + spec["ensures"][int(arg)]) if kind == "ensures" else (
                "raises %s" % arg)
            item = {"status": "potential_counterexample", "what": what, "line": None,
                    "reason": "reported by CrossHair; not replayed by AnyProof"}
            if inputs is not None:
                item["inputs"] = inputs
            else:
                item["reason"] = "reported by CrossHair, in a call whose arguments could not be read: %s" % t[:160]
            return {"status": "potential_counterexample", "failures": [item],
                    "reason": "CrossHair reports an input that breaks the contract: %s" % what}
        if not any(t.startswith("_ApFail: anyproof reached") for t in errors["reach"]):
            if errors["reach"]:
                return {"status": "inconclusive", "reason": "CrossHair reported something that is not a result "
                        "about the contract: %s" % errors["reach"][0][:200]}
            return {"status": "inconclusive", "reason": "CrossHair found no input that meets the requires clauses "
                    "and on which the function returns, within %s" % bound}
        all_paths = any(kind == "info" and t.startswith("Confirmed over all paths") for _, kind, t in rows["check"])
        return {"status": "bounded_no_violation", "bound": limit, "reason": (
            "CrossHair found no input that breaks the contract or raises an unexpected exception, within %s%s; "
            "this is not a proof" % (bound, " (it reports that it explored every path it models, which AnyProof "
                                            "does not count as a proof)" if all_paths else ""))}


BACKEND = CrossHair()

# When this module is the first thing imported from ap.engine, backends is loaded from the import
# above and looks for BACKEND here before it exists. The row is then put in place from this side.
from .. import backends as _registry      # noqa: E402
for _i, _old in enumerate(_registry.REGISTRY):
    if _old.name == BACKEND.name and _old is not BACKEND:
        _registry.REGISTRY[_i] = BACKEND
        _registry._cache.pop(BACKEND.name, None)
