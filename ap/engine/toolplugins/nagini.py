"""Nagini: deductive proof of a Python function through Viper (github.com/marcoeilers/nagini).

Nagini is not given the user's file. It is given a program printed here from the function's syntax tree, and only
when every construct of the function is in a small part of Python whose meaning in Nagini was checked by experiment
(tests/test_tool_nagini.py); anything else makes the tool not apply. That part is: parameters and locals of type int,
bool, list[int] and list[bool]; + - * // % and comparisons on ints; and, or, not, if-else on bools; len, abs, min, max;
reading, writing and appending to a list; if, while, `for` over a range or over a list, break, continue, assert, return;
module constants that are ints or bools; calls of itself and of loop-free helper functions of the file that do not
recurse. No float, no string, no exception handling, no class, no library.

What is changed on the way, and why each change is exact:

  * every name gets a prefix, so none can collide with a word of Nagini or Viper;
  * `for i in range(a, b)` becomes a while loop over a counter that is advanced before the body runs, and
    `for x in xs` one over an index compared with len(xs) at each step, which is how Python's list iterator works;
  * a parameter the body assigns to is copied first, so in a clause its name keeps meaning the value on entry;
  * Nagini 1.3.1 divides as Viper does: it proves 7 // -2 == -3 and 7 % -2 == 1, where Python gives -4 and -1. For a
    positive divisor both agree, so a // b is printed as `a // b if b > 0 else (-a) // (-b)`, and % likewise;
  * abs, min and max become conditional expressions.

What a proof rests on:

  * Nothing is assumed beyond the requires clauses and the declared parameter types. The printed program never holds
    `Assume`, `ContractOnly` or a predicate. The one addition is permission to the lists: a list the function only
    reads is asked for with a fraction, which two parameters naming one list can both have; a function that writes to
    a list is taken only if that is its only list parameter, since full permission to two would exclude that case.
  * An index in a clause is an element only from 0 to len - 1, while Nagini also reads negative ones. Every clause is
    printed with the condition under which it has a value in front of it.
  * A helper is printed as a `@Pure` function, whose body callers see. Nagini accepts a pure function that calls itself
    without end, and from it proves anything, so helpers must not recurse. Nagini proves their contracts in the same run.
  * Every run holds functions that must be refused: a copy of the function that promises False, and one each for division
    by zero, an index out of range, a failing assert and a wrong postcondition. A proof is reported only if exactly
    these are refused. The copy also shows that some input meets the requires clauses and that the function can return.
  * `terminates` is stated only when a further copy, with Nagini's obligation MustTerminate, is proved as well. It is
    made for functions without recursion whose loops are all `for` loops over a range or a list that does not grow.

Nagini gives no counterexample here: a proof that fails is inconclusive. One JVM runs at a time on a machine (a lock
file), on two cores.
"""
import ast
import builtins
import contextlib
import os
import re
import shutil
import signal
import subprocess
import tempfile
import time

from .. import procs, backends

INT, BOOL = "int", "bool"
LISTS = ("list:int", "list:bool")
READ = "1/100"


class Refused(Exception):
    """Outside what is stated exactly for Nagini."""


def kind_of(note, typing_names):
    if isinstance(note, ast.Name) and note.id in (INT, BOOL):
        return note.id
    if isinstance(note, ast.Constant) and note.value is None:
        return "None"
    if isinstance(note, ast.Subscript) and isinstance(note.value, ast.Name) and (
            note.value.id == "list" or note.value.id == "List" and "List" in typing_names) \
            and isinstance(note.slice, ast.Name) and note.slice.id in (INT, BOOL):
        return "list:" + note.slice.id
    raise Refused("a type outside int, bool and lists of them")


def shown(kind):
    return "List[%s]" % kind[5:] if kind.startswith("list:") else kind


class Term:
    """text, kind, wd (the condition under which it has a value, or None), pure (no call of the target)."""
    def __init__(self, text, kind, wd=None, pure=True):
        self.text, self.kind, self.wd, self.pure = text, kind, wd, pure


def conj(*wds):
    parts = []
    for w in wds:
        if w and w not in parts:
            parts.append(w)
    return None if not parts else parts[0] if len(parts) == 1 else "(%s)" % " and ".join(parts)


def given(guard, wd):
    return "Implies(%s, %s)" % (guard, wd) if wd else None


OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%"}
COMPARE = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}


class Expr:
    """Prints an expression of the body (mode "code") or of a clause ("requires", "ensures", "invariant")."""

    def __init__(self, unit, names, mode="code", entry=None, ret=None, defined=None):
        # names: {source name: (printed name, kind)}; entry: the same for the values on entry
        self.unit, self.names, self.mode = unit, names, mode
        self.entry, self.ret, self.defined = entry or {}, ret, defined
        self.bound, self.fresh = {}, 0

    def clause(self, text):
        from .. import langtest
        try:
            tree = langtest.clause_tree(text)
        except (langtest.Unreadable, ValueError, RecursionError):
            raise Refused("a clause that cannot be read")
        t = self.go(tree)
        if t.kind != BOOL:
            raise Refused("a clause that is not a condition")
        return "(%s) and (%s)" % (t.wd, t.text) if t.wd else t.text

    def want(self, n, kind, **kw):
        t = self.go(n, **kw)
        if t.kind != kind:
            raise Refused("a %s where a %s is needed" % (t.kind, kind))
        return t

    def name(self, ident, old):
        if ident in self.bound:
            return Term(self.bound[ident], INT)
        if ident == "result" and self.mode == "ensures":
            if old or self.ret in (None, "None"):
                raise Refused("result is not available here")
            return Term("Result()", self.ret)
        if old:
            if ident not in self.entry:
                raise Refused("old(...) of something that is not a parameter")
            return Term(*self.entry[ident])
        if ident in self.names:
            if self.defined is not None and ident not in self.defined:
                raise Refused("%s may be read before it is assigned" % ident)
            return Term(*self.names[ident])
        if self.mode == "code" and ident in self.unit.constants:
            v = self.unit.constants[ident]
            return Term("(%r)" % v, BOOL if type(v) is bool else INT)
        raise Refused("the name %s" % ident)

    def listed(self, n, old):
        """(printed list, element kind, old) of a list a clause or the code reads."""
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1 \
                and self.mode in ("ensures", "invariant") and not old:
            return self.listed(n.args[0], True)
        if not isinstance(n, ast.Name):
            raise Refused("only a named list is read")
        t = self.name(n.id, old)
        if t.kind not in LISTS:
            raise Refused("%s is not a list" % n.id)
        return t.text, t.kind[5:], old

    def length(self, n, old):
        xs, _, was = self.listed(n, old)
        return ("Old(len(%s))" if was else "len(%s)") % xs

    def go(self, n, old=False, neg=False):
        """neg: the term's truth does not only strengthen the clause (under not, left of ==>, in a comparison)."""
        go = lambda x, k=None, ng=neg: self.go(x, old, ng) if k is None else self.want(x, k, old=old, neg=ng)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return Term(repr(n.value), BOOL)
            if type(n.value) is int:
                return Term(str(n.value), INT)
            raise Refused("a constant that is not an int or a bool")
        if isinstance(n, ast.Name):
            return self.name(n.id, old)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            a = go(n.operand, BOOL, True)
            return Term("(not %s)" % a.text, BOOL, a.wd, a.pure)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            a = go(n.operand, INT)
            return Term("(-%s)" % a.text, INT, a.wd, a.pure)
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            a, b = go(n.left, INT), go(n.right, INT)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)) and not re.fullmatch(r"[1-9]\d*", b.text):
                self.pure(a, b)
                form = "((%s // %s) if (%s > 0) else ((-%s) // (-%s)))" if isinstance(n.op, ast.FloorDiv) else (
                    "((%s %% %s) if (%s > 0) else (-((-%s) %% (-%s))))")
                return Term(form % (a.text, b.text, b.text, a.text, b.text), INT, conj(a.wd, b.wd, "(%s != 0)" % b.text))
            return Term("(%s %s %s)" % (a.text, OPS[type(n.op)], b.text), INT, conj(a.wd, b.wd), a.pure and b.pure)
        if isinstance(n, ast.BoolOp):
            parts = [go(v, BOOL) for v in n.values]
            self.pure(*parts)
            every, out = isinstance(n.op, ast.And), parts[0]
            for p in parts[1:]:
                wd = conj(out.wd, given(out.text if every else "(not %s)" % out.text, p.wd))
                out = Term("(%s %s %s)" % (out.text, "and" if every else "or", p.text), BOOL, wd)
            return out
        if isinstance(n, ast.Compare):
            if any(type(o) not in COMPARE for o in n.ops):
                raise Refused("a comparison other than == != < <= > >=")
            if len(n.ops) == 1 and isinstance(n.ops[0], (ast.Eq, ast.NotEq)) and self.mode != "code":
                same = self.same_lists(n, old, neg)
                if same:
                    return same
            vals = [go(x, None, True) for x in [n.left] + n.comparators]
            if len(vals) > 2:
                self.pure(*vals)            # the middle ones are printed twice
            rows = []
            for o, a, b in zip(n.ops, vals, vals[1:]):
                if a.kind != b.kind or a.kind not in (INT, BOOL) or a.kind == BOOL and not isinstance(o, (ast.Eq, ast.NotEq)):
                    raise Refused("a comparison of %s with %s" % (a.kind, b.kind))
                rows.append("(%s %s %s)" % (a.text, COMPARE[type(o)], b.text))
            return Term(rows[0] if len(rows) == 1 else "(%s)" % " and ".join(rows), BOOL,
                        conj(*[v.wd for v in vals]), all(v.pure for v in vals))
        if isinstance(n, ast.IfExp):
            c, a, b = go(n.test, BOOL, True), go(n.body), go(n.orelse)
            return self.choice(c, a, b)
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            xs, elem, was = self.listed(n.value, old)
            e = go(n.slice, INT)
            if self.mode == "code":
                self.pure(e)
                return Term("%s[%s]" % (xs, e.text), elem)
            if was and "Result()" in e.text:
                raise Refused("an index into an old list that depends on the result")
            size = ("Old(len(%s))" if was else "len(%s)") % xs
            return Term(("Old(%s[%s])" if was else "%s[%s]") % (xs, e.text), elem,
                        conj(e.wd, "(0 <= %s and %s < %s)" % (e.text, e.text, size)))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords and not any(
                isinstance(a, ast.Starred) for a in n.args):
            return self.call(n.func.id, n.args, old, neg)
        raise Refused("the form %s" % type(n).__name__)

    @staticmethod
    def pure(*terms):
        if not all(t.pure for t in terms):
            raise Refused("a recursive call inside a larger expression")

    def choice(self, c, a, b):
        self.pure(c, a, b)
        if a.kind != b.kind or a.kind not in (INT, BOOL):
            raise Refused("branches of different kinds")
        return Term("(%s if %s else %s)" % (a.text, c.text, b.text), a.kind,
                    conj(c.wd, given(c.text, a.wd), given("(not %s)" % c.text, b.wd)))

    def call(self, f, args, old, neg):
        go = lambda x, k: self.want(x, k, old=old, neg=neg)
        if f == "len" and len(args) == 1:
            return Term(self.length(args[0], old), INT)
        if f == "abs" and len(args) == 1:
            a = go(args[0], INT)
            return self.choice(Term("(%s >= 0)" % a.text, BOOL, a.wd, a.pure), a, Term("(-%s)" % a.text, INT, a.wd))
        if f in ("min", "max") and len(args) == 2:
            a, b = go(args[0], INT), go(args[1], INT)
            return self.choice(Term("(%s %s %s)" % (a.text, "<=" if f == "min" else ">=", b.text), BOOL,
                                    conj(a.wd, b.wd), a.pure and b.pure), a, b)
        if self.mode == "code":
            made = self.unit.signatures.get(f)
            if made is None:
                raise Refused("a call of %s" % f)
            kinds, ret, target = made
            if len(args) != len(kinds) or ret == "None":
                raise Refused("a call of %s with other arguments than it takes, or for no result" % f)
            vals = [self.go(a) if k in (INT, BOOL) else Term(self.listed(a, False)[0], "list:" + self.listed(a, False)[1])
                    for a, k in zip(args, kinds)]
            if [v.kind for v in vals] != kinds:
                raise Refused("an argument of another type")
            self.pure(*vals)
            return Term("f_%s(%s)" % (f, ", ".join(v.text for v in vals)), ret, pure=not target)
        if f == "old" and len(args) == 1 and self.mode in ("ensures", "invariant") and not old:
            return self.go(args[0], True, neg)
        if f == "implies" and len(args) == 2:
            a, b = self.want(args[0], BOOL, old=old, neg=True), go(args[1], BOOL)
            return Term("Implies(%s, %s)" % (a.text, b.text), BOOL, conj(a.wd, given(a.text, b.wd)))
        if f in ("forall", "exists") and len(args) == 4 and isinstance(args[0], ast.Name):
            return self.quantified(args[0].id, go(args[1], INT), go(args[2], INT), args[3], f == "forall", old, neg)
        if f in ("all", "any") and len(args) == 1 and isinstance(args[0], ast.GeneratorExp) and len(args[0].generators) == 1:
            g = args[0].generators[0]
            if g.ifs or g.is_async or not isinstance(g.target, ast.Name):
                raise Refused("a generator with a condition")
            it = g.iter
            if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" and len(it.args) in (1, 2) \
                    and not it.keywords:
                lo = go(it.args[0], INT) if len(it.args) == 2 else Term("0", INT)
                return self.quantified(g.target.id, lo, go(it.args[-1], INT), args[0].elt, f == "all", old, neg)
            raise Refused("a generator over something other than a range")
        raise Refused("a call of %s in a clause" % f)

    def quantified(self, var, lo, hi, body, every, old, neg):
        if var in self.bound or var in self.names or var in self.entry or var == "result":
            raise Refused("a bound variable that hides another name")
        self.fresh += 1
        k = "k_%d_%s" % (self.fresh, var)
        self.bound[var] = k
        try:
            b = self.want(body, BOOL, old=old, neg=neg)
        finally:
            del self.bound[var]
        if b.wd and self.mode == "requires" and (neg or not every):
            # evaluation stops at the first element that decides it, so asking that every element has a value
            # would exclude inputs the clause allows
            raise Refused("a requires clause whose definedness depends on where a search stops")
        rng = "(%s <= %s and %s < %s)" % (lo.text, k, k, hi.text)
        text = ("Forall(int, lambda %s: Implies(%s, %s))" if every else "Exists(int, lambda %s: (%s and %s))") % (k, rng, b.text)
        wd = conj(lo.wd, hi.wd, b.wd and "Forall(int, lambda %s: Implies(%s, %s))" % (k, rng, b.wd))
        return Term(text, BOOL, wd)

    def same_lists(self, n, old, neg):
        """`xs == ys` between lists in a clause: equal lengths and equal elements."""
        sides = []
        for x in (n.left, n.comparators[0]):
            try:
                sides.append(self.listed(x, old))
            except Refused:
                return None
        (a, ka, oa), (b, kb, ob) = sides
        if ka != kb:
            raise Refused("lists of different element types")
        self.fresh += 1
        k = "k_%d" % self.fresh
        at = lambda xs, was: ("Old(%s[%s])" if was else "%s[%s]") % (xs, k)
        size = lambda xs, was: ("Old(len(%s))" if was else "len(%s)") % xs
        text = "(%s == %s and Forall(int, lambda %s: Implies((0 <= %s and %s < %s), %s == %s)))" % (
            size(a, oa), size(b, ob), k, k, k, size(a, oa), at(a, oa), at(b, ob))
        return Term("(not %s)" % text if isinstance(n.ops[0], ast.NotEq) else text, BOOL)


class Body:
    """Prints the statements of one function. Rows are (indent, text, source line)."""

    def __init__(self, unit, node, kinds, ret, written, pure=False, terminate=False):
        self.unit, self.node, self.ret, self.written, self.is_pure, self.terminate = unit, node, ret, written, pure, terminate
        self.params = kinds
        self.entry = {p: ("v_" + p, k) for p, k in kinds.items()}
        self.names = dict(self.entry)
        stores = [x.id for x in ast.walk(node) if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load)]
        self.copied = [p for p in kinds if p in stores]
        if any(kinds[p] in LISTS for p in self.copied) or pure and self.copied:
            raise Refused("a list parameter, or a parameter of a helper, that is assigned to")
        self.changed, self.grown = set(), set()
        for x in ast.walk(node):
            if isinstance(x, ast.Subscript) and not isinstance(x.ctx, ast.Load) and isinstance(x.value, ast.Name):
                self.changed.add(x.value.id)
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and isinstance(x.func.value, ast.Name):
                self.changed.add(x.func.value.id)
                self.grown.add(x.func.value.id)
        lists = [p for p, k in kinds.items() if k in LISTS]
        self.written_lists = [p for p in lists if p in self.changed]
        if self.written_lists and len(lists) > 1:
            raise Refused("a function that changes a list and has another list parameter, which could be the same list")
        self.rows, self.loops, self.dropped = [], 0, []
        for p in self.copied:
            self.names[p] = ("w_" + p, kinds[p])
            self.put(1, "w_%s = v_%s" % (p, p), node.lineno)
        end = self.block(node.body, 1, set(kinds))
        if end is not None and ret != "None":
            raise Refused("a path that ends without a return")
        if end is not None and not self.rows:
            self.put(1, "pass", node.lineno)

    def put(self, depth, text, line):
        self.rows.append((depth, text, line))

    def permission(self, p):
        return "Acc(list_pred(v_%s)%s)" % (p, "" if p in self.written_lists else ", " + READ)

    def expr(self, n, defined, kind=None):
        t = Expr(self.unit, self.names, "code", self.entry, self.ret, defined).go(n)
        if kind and t.kind != kind:
            raise Refused("a %s where a %s is needed" % (t.kind, kind))
        if self.is_pure and not t.pure:
            raise Refused("a helper that calls the function under proof")
        return t.text if kind else t

    def local(self, name, kind):
        known = self.names.get(name)
        if known and known[1] != kind:
            raise Refused("%s holds values of two types" % name)
        if name in self.unit.signatures or name in self.unit.constants or hasattr(builtins, name) or name == "result":
            raise Refused("a local named %s" % name)
        if not known:
            self.names[name] = ("v_" + name, kind)
        return self.names[name][0]

    def block(self, body, depth, defined):
        """The names defined after the block, or None when it does not end normally."""
        for i, n in enumerate(body):
            if defined is None:
                raise Refused("statements that are never reached")
            defined = self.statement(n, depth, defined, i == 0 and depth == 1)
        return defined

    def statement(self, n, depth, defined, first):
        line = n.lineno
        if isinstance(n, ast.Pass):
            self.put(depth, "pass", line)
            return defined
        if isinstance(n, ast.Expr):
            if isinstance(n.value, ast.Constant) and isinstance(n.value.value, str):
                if not first or len(self.node.body) == 1:
                    self.put(depth, "pass", line)
                return defined
            c = n.value
            if isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute) and c.func.attr == "append" and len(c.args) == 1 \
                    and not c.keywords and isinstance(c.func.value, ast.Name) and not self.is_pure:
                t = self.expr(c.func.value, defined)
                if t.kind not in LISTS or isinstance(c.args[0], ast.Starred):
                    raise Refused("append to something that is not a list")
                self.put(depth, "%s.append(%s)" % (t.text, self.expr(c.args[0], defined, t.kind[5:])), line)
                return defined
            raise Refused("an expression used as a statement")
        if isinstance(n, ast.Return):
            if self.ret == "None":
                if n.value is not None and not (isinstance(n.value, ast.Constant) and n.value.value is None):
                    raise Refused("a value returned from a function declared to return None")
                self.put(depth, "return", line)
            elif n.value is None:
                raise Refused("a return without a value")
            elif isinstance(n.value, ast.List):
                self.put(depth, "return %s" % self.literal(n.value, self.ret, defined), line)
            else:
                self.put(depth, "return %s" % self.expr(n.value, defined, self.ret), line)
            return None
        if isinstance(n, ast.Assert) and not self.is_pure:
            t = self.expr(n.test, defined)
            if t.kind != BOOL or not t.pure:
                raise Refused("an assert of something that is not a plain condition")
            self.put(depth, "assert %s" % t.text, line)
            return defined
        if isinstance(n, ast.If):
            self.put(depth, "if %s:" % self.expr(n.test, defined, BOOL), line)
            a = self.block(n.body, depth + 1, set(defined))
            b = set(defined)
            if n.orelse:
                self.put(depth, "else:", line)
                b = self.block(n.orelse, depth + 1, set(defined))
            return b if a is None else a if b is None else a & b
        if isinstance(n, (ast.Assign, ast.AnnAssign)):
            return self.assign(n, depth, defined)
        if self.is_pure:
            raise Refused("a helper with a loop or a change of state")
        if isinstance(n, ast.AugAssign) and type(n.op) in OPS:
            at = n.target
            load = ast.Name(id=at.id, ctx=ast.Load()) if isinstance(at, ast.Name) else ast.Subscript(
                value=at.value, slice=at.slice, ctx=ast.Load()) if isinstance(at, ast.Subscript) else None
            if load is None:
                raise Refused("an assignment to an attribute")
            same = ast.copy_location(ast.Assign(targets=[at], value=ast.BinOp(left=load, op=n.op, right=n.value)), n)
            return self.assign(same, depth, defined)
        if isinstance(n, (ast.Break, ast.Continue)):
            self.put(depth, "break" if isinstance(n, ast.Break) else "continue", line)
            return None
        if isinstance(n, (ast.While, ast.For)) and not n.orelse:
            return self.loop(n, depth, defined)
        raise Refused("the statement %s" % type(n).__name__)

    def literal(self, n, kind, defined):
        if kind not in LISTS or self.is_pure:
            raise Refused("a list where none is expected")
        return "[%s]" % ", ".join(self.expr(e, defined, kind[5:]) for e in n.elts)

    def assign(self, n, depth, defined):
        targets = n.targets if isinstance(n, ast.Assign) else [n.target]
        if len(targets) != 1 or n.value is None:
            raise Refused("an assignment with several targets, or a declaration without a value")
        at = targets[0]
        if isinstance(at, ast.Tuple):
            if not isinstance(n.value, ast.Tuple) or len(at.elts) != len(n.value.elts) or not all(
                    isinstance(e, ast.Name) for e in at.elts) or len({e.id for e in at.elts}) != len(at.elts):
                raise Refused("a tuple assignment other than names = values")
            vals = [self.expr(v, defined) for v in n.value.elts]
            Expr.pure(*vals)
            if any(v.kind not in (INT, BOOL) for v in vals):
                raise Refused("a second name for a list")
            # one at a time through temporaries: every value is read before the first name changes
            self.loops += 1
            for i, v in enumerate(vals):
                self.put(depth, "t_%d_%d = %s" % (self.loops, i, v.text), n.lineno)
            for i, (e, v) in enumerate(zip(at.elts, vals)):
                self.put(depth, "%s = t_%d_%d" % (self.local(e.id, v.kind), self.loops, i), n.lineno)
            return defined | {e.id for e in at.elts}
        if isinstance(at, ast.Subscript) and isinstance(at.value, ast.Name) and not isinstance(at.slice, ast.Slice) \
                and not self.is_pure:
            t = self.expr(at.value, defined)
            if t.kind not in LISTS:
                raise Refused("an element of something that is not a list")
            v, i = self.expr(n.value, defined), self.expr(at.slice, defined)
            Expr.pure(v, i)
            if v.kind != t.kind[5:] or i.kind != INT:
                raise Refused("an element of another type")
            self.put(depth, "%s[%s] = %s" % (t.text, i.text, v.text), n.lineno)
            return defined
        if not isinstance(at, ast.Name):
            raise Refused("an assignment to something other than a name or an element")
        noted = kind_of(n.annotation, self.unit.typing) if isinstance(n, ast.AnnAssign) else None
        if isinstance(n.value, ast.List):
            if at.id in defined:
                raise Refused("a list variable that is assigned twice")
            kind = noted or (self.names.get(at.id) or (0, None))[1] or (
                "list:int" if n.value.elts and type(getattr(n.value.elts[0], "value", None)) is not bool else self.ret)
            text = self.literal(n.value, kind, defined)
            self.put(depth, "%s = %s  # type: %s" % (self.local(at.id, kind), text, shown(kind)), n.lineno)
            return defined | {at.id}
        t = self.expr(n.value, defined)
        if t.kind not in (INT, BOOL) or noted and noted != t.kind:
            raise Refused("a second name for a list, or a value of another type than declared")
        self.put(depth, "%s = %s" % (self.local(at.id, t.kind), t.text), n.lineno)
        return defined | {at.id}

    def loop(self, n, depth, defined):
        self.loops += 1
        mark, line, own, var = self.loops, n.lineno, {}, None
        before = set(defined)
        if isinstance(n, ast.For):
            if not isinstance(n.target, ast.Name):
                raise Refused("a loop over several variables")
            it, var, i = n.iter, n.target.id, "i_%d" % mark
            if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" and not it.keywords \
                    and len(it.args) in (1, 2):
                lo = self.expr(it.args[0], defined, INT) if len(it.args) == 2 else "0"
                self.put(depth, "lo_%d = %s" % (mark, lo), line)
                self.put(depth, "hi_%d = %s" % (mark, self.expr(it.args[-1], defined, INT)), line)
                self.put(depth, "%s = lo_%d" % (i, mark), line)
                test, value, kind = "%s < hi_%d" % (i, mark), i, INT
                auto = ["lo_%d <= %s" % (mark, i), "(%s <= hi_%d or %s == lo_%d)" % (i, mark, i, mark)]
                measure = "hi_%d - %s" % (mark, i)
            else:
                t = self.expr(it, defined) if isinstance(it, ast.Name) else None
                if t is None or t.kind not in LISTS:
                    raise Refused("a loop over something other than a range or a named list")
                self.put(depth, "%s = 0" % i, line)
                test, value, kind = "%s < len(%s)" % (i, t.text), "%s[%s]" % (t.text, i), t.kind[5:]
                auto = ["0 <= %s" % i, "%s <= len(%s)" % (i, t.text)]
                measure = "len(%s) - %s" % (t.text, i)
                if it.id in self.grown:
                    measure = None
            head = self.local(var, kind)
            if any(isinstance(x, ast.Name) and x.id == var and not isinstance(x.ctx, ast.Load)
                   for s in n.body for x in ast.walk(s)):
                raise Refused("a loop whose body assigns to the loop variable")
            if kind == INT and value == i:
                own = {var: (i, INT)}           # at the head of the loop: the next value it takes
        else:
            test, auto, measure = self.expr(n.test, defined, BOOL), [], None
            if self.terminate:
                raise Refused("a while loop, for which no measure is known")
        if self.terminate:
            if measure is None:
                raise Refused("a loop over a list that grows")
            auto.append("MustTerminate(%s)" % measure)
        self.put(depth, "while %s:" % test, line)
        for c in self.lists(defined) + auto:
            self.put(depth + 1, "Invariant(%s)" % c, line)
        names = dict({k: v for k, v in self.names.items() if k in defined}, **own)
        for c in self.written.get(line, []):
            try:
                text = Expr(self.unit, names, "invariant", self.entry).clause(c)
            except Refused as e:
                self.dropped.append("invariant: %s (%s)" % (c, e))
                continue
            self.put(depth + 1, "Invariant(%s)" % text, line)
        if isinstance(n, ast.For):
            self.put(depth + 1, "%s = %s" % (head, value), line)
            self.put(depth + 1, "%s = %s + 1" % (i, i), line)
        self.block(n.body, depth + 1, set(defined) | ({var} if var else set()))
        return before

    def lists(self, defined):
        """What always holds of the lists at a loop head; checked by Nagini like any invariant."""
        out = []
        for name, (text, kind) in sorted(self.names.items()):
            if kind not in LISTS or name not in defined:
                continue
            if name in self.params:
                out.append(self.permission(name))
                if name not in self.changed:
                    out.append("ToSeq(%s) == Old(ToSeq(%s))" % (text, text))
                elif name not in self.grown:
                    out.append("len(%s) == Old(len(%s))" % (text, text))
            else:
                out.append("Acc(list_pred(%s))" % text)
        return out


# Each of these must be refused in every run; "@" marks the line. They use no name of the user's program.
CANARY = """
def ap_canary_1(x: int, y: int) -> int:
    return x // y  # @


def ap_canary_2(xs: List[int], i: int) -> int:
    Requires(Acc(list_pred(xs), 1/100))
    Requires(i >= 0)
    Ensures(Acc(list_pred(xs), 1/100))
    return xs[i]  # @


def ap_canary_3(x: int) -> int:
    assert x > 0  # @
    return x


def ap_canary_4(x: int) -> int:
    Ensures(Result() > x)  # @
    return x
""".strip("\n").split("\n")

HEAD = ["from typing import List",
        "from nagini_contracts.contracts import (Acc, Ensures, Exists, Forall, Implies, Invariant, Old, Pure, Requires, "
        "Result, ToSeq, list_pred)",
        "from nagini_contracts.obligations import MustTerminate", "", ""]


class Unit:
    """The program for one function. `source` is its text; `places` {line: (part, what it states)}."""

    def __init__(self, text, func, spec):
        from .. import names, project, universal
        if "." in func or not spec or not (spec.get("requires") or spec.get("ensures")):
            raise Refused("a method, or no contract")
        if any(v for k, v in spec.items() if k not in ("requires", "ensures")):
            raise Refused("clauses other than requires and ensures")
        try:
            tree = ast.parse(text)
            reduced = ast.parse(universal.gate_python(text, func, None, set()))
        except (universal.Refused, SyntaxError, ValueError, RecursionError) as e:
            raise Refused("the function reaches outside itself: %s" % e)
        kept = [n for n in reduced.body if not (isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant))]
        why = names.python(tree, kept)
        if why:
            raise Refused(why)
        self.constants, fns, self.typing = {}, {}, set()
        for n in kept:
            if isinstance(n, ast.FunctionDef):
                fns[n.name] = n
            elif isinstance(n, ast.ImportFrom) and n.level == 0 and n.module in ("typing", "__future__"):
                pass
            else:
                at = n.targets[0] if isinstance(n, ast.Assign) and len(n.targets) == 1 else getattr(n, "target", None)
                try:
                    v = ast.literal_eval(n.value)
                except (ValueError, TypeError, SyntaxError, AttributeError, MemoryError, RecursionError):
                    raise Refused("a module value that is not an int or a bool")
                if not isinstance(at, ast.Name) or type(v) not in (int, bool):
                    raise Refused("a module value that is not an int or a bool")
                self.constants[at.id] = v
        for n in tree.body:
            if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "typing":
                self.typing.update(a.name for a in n.names if a.asname is None)
        if func not in fns:
            raise Refused("not a function at the top of the file")
        if any(hasattr(builtins, x) for x in [*fns, *self.constants]):     # abs, min, max, len and range are printed by name
            raise Refused("the file gives a built-in name a meaning of its own")
        calls = {f: {x.func.id for x in ast.walk(n) if isinstance(x, ast.Call) and isinstance(x.func, ast.Name)} & set(fns)
                 for f, n in fns.items()}
        order, state = [], {}

        def visit(f):
            if state.get(f) == 1:
                raise Refused("helpers that recurse")
            if f in state or f == func:
                return
            state[f] = 1
            for g in sorted(calls[f]):
                if g == func:
                    raise Refused("a helper that calls the function under proof")
                visit(g)
            state[f] = 2
            order.append(f)
        for g in sorted(calls[func]):
            visit(g)
        self.helpers, self.signatures, self.recursive = order, {}, func in calls[func]
        kinds = {}
        for f in order + [func]:
            n = fns[f]
            a = n.args
            if n.decorator_list or a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or n.returns is None \
                    or any(p.annotation is None for p in a.args) or getattr(n, "type_params", None):
                raise Refused("a decorator, or parameters other than plain ones with declared types")
            kinds[f] = {p.arg: kind_of(p.annotation, self.typing) for p in a.args}
            if "None" in kinds[f].values() or any(p in fns or p in self.constants or hasattr(builtins, p) or p == "result"
                                                  or p in ("old", "forall", "exists", "implies") for p in kinds[f]):
                raise Refused("a parameter whose name or type has another meaning")
            self.signatures[f] = (list(kinds[f].values()), kind_of(n.returns, self.typing), f == func)
        self.lines, self.places, self.dropped = list(HEAD), {}, []
        specs = project.source_specs(text, "python")
        for f in order:
            self.helper(fns[f], kinds[f], specs.get(f) or {})
        node, ret = fns[func], self.signatures[func][1]
        written = universal.loop_invariants(text, {"line": node.lineno, "end_line": node.end_lineno}, "python")
        body = Body(self, node, kinds[func], ret, written)
        self.dropped += body.dropped
        entry = body.entry
        self.requires = [Expr(self, entry, "requires").clause(c) for c in spec.get("requires") or []]
        self.ensures = [Expr(self, entry, "ensures", entry, ret).clause(c) for c in spec.get("ensures") or []]
        sound, before, after = [], [], []
        for p, k in kinds[func].items():
            if k in LISTS:
                before.append(body.permission(p))
                after.append(body.permission(p))
                if p not in body.changed:
                    after.append("ToSeq(v_%s) == Old(ToSeq(v_%s))" % (p, p))
                elif p not in body.grown:
                    after.append("len(v_%s) == Old(len(v_%s))" % (p, p))
        if ret in LISTS:
            after.append("Acc(list_pred(Result()))")
        self.function("f_" + func, node, kinds[func], ret, body, "main", before, after,
                      list(zip(self.requires, spec.get("requires") or [])), list(zip(self.ensures, spec.get("ensures") or [])))
        self.function("ap_reach", node, kinds[func], ret, body, "reach", before, after,
                      [(c, None) for c in self.requires], [("False", None)])
        self.term = False
        if not self.recursive:
            try:
                ending = Body(self, node, kinds[func], ret, written, terminate=True)
                self.function("ap_ends", node, kinds[func], ret, ending, "ends", before + ["MustTerminate(1)"], after,
                              [(c, None) for c in self.requires], [])
                self.term = True
            except Refused:
                pass
        for row in CANARY:
            self.lines.append(row)
            if row.startswith("def "):
                self.open = len(self.lines)
            self.places[len(self.lines)] = ("canary", "must be refused" if row.endswith("# @") else "canary")
        self.source = "\n".join(self.lines) + "\n"

    def add(self, text, part, what):
        self.lines.append(text)
        self.places[len(self.lines)] = (part, what)

    def signature(self, name, kinds, ret):
        return "def %s(%s) -> %s:" % (name, ", ".join("v_%s: %s" % (p, shown(k)) for p, k in kinds.items()), shown(ret))

    def function(self, name, node, kinds, ret, body, part, before, after, requires, ensures):
        self.add(self.signature(name, kinds, ret), part, "line %d" % node.lineno)
        for c in before:
            self.add("    Requires(%s)" % c, part, "permission")
        for c, said in requires:
            self.add("    Requires(%s)" % c, part, "'requires: %s'" % said if said else "requires")
        for c in after:
            self.add("    Ensures(%s)" % c, part, "permission")
        for c, said in ensures:
            self.add("    Ensures(%s)" % c, part, "'ensures: %s'" % said if said else "false")
        for depth, text, line in body.rows:
            self.add("    " * depth + text, part, "line %d" % line)
        self.lines += ["", ""]

    def helper(self, node, kinds, spec):
        """A helper as a pure function. Any contract is sound here: Nagini proves it for the helper and checks it
        at each call, so a clause that cannot be stated is left out."""
        if any(k in LISTS for k in kinds.values()) or self.signatures[node.name][1] not in (INT, BOOL):
            raise Refused("a helper with a list or without a result")
        body = Body(self, node, kinds, self.signatures[node.name][1], {}, pure=True)
        rows = []
        for kind, word in (("requires", "Requires"), ("ensures", "Ensures")):
            for c in spec.get(kind) or []:
                try:
                    rows.append("    %s(%s)" % (word, Expr(self, body.entry, kind, body.entry, body.ret).clause(c)))
                except Refused:
                    self.dropped.append("%s: %s of %s" % (kind, c, node.name))
        self.add("@Pure", "helper", node.name)
        self.add(self.signature("f_" + node.name, kinds, body.ret), "helper", node.name)
        for r in rows:
            self.add(r, "helper", node.name)
        for depth, text, line in body.rows:
            self.add("    " * depth + text, "helper", "line %d, in %s" % (line, node.name))
        self.lines += ["", ""]


class Nagini(backends.Backend):
    name, langs, method, adapter = "nagini", ("python",), backends.DEDUCTIVE, True
    trust = ("Nagini's encoding of Python into Viper, Viper's verifier and Z3; the function as reprinted by AnyProof in a "
             "small part of Python (ints, bools, lists of them, no library), with its contract; arguments of the declared "
             "types; Python's limits on memory and recursion depth are not modelled")
    install = ("python -m venv ~/.anyproof/tools/nagini/venv, then pip install nagini in it (it pins versions of z3-solver "
               "and mypy that must not replace AnyProof's), and Java 11 or later")
    TIMEOUT, WAIT = 180, 900
    ERROR = re.compile(r"^(.*)\s\(unit\.py@(\d+)\.\d+(?:--\d+\.\d+)?\)\.?\s*$")
    _found = None

    def python(self):
        base = [os.path.join(b, "nagini", "venv", "bin") for b in filter(None, [
            os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")])]
        for d in base:
            if os.path.exists(os.path.join(d, "nagini")) and os.path.exists(os.path.join(d, "python")):
                return os.path.join(d, "python")
        exe = backends.find_tool("nagini")
        own = exe and os.path.join(os.path.dirname(os.path.realpath(exe)), "python")
        return own if own and os.path.exists(own) else None

    @staticmethod
    def java():
        home = os.environ.get("JAVA_HOME")
        return bool(home and os.path.isdir(home) or shutil.which("java"))

    def detect(self):
        if Nagini._found is None:
            Nagini._found = ""
            exe = self.python()
            if exe and self.java():
                try:
                    r = procs.call([exe, "-I", "-c", "import importlib.metadata as m; print('nagini', m.version('nagini'))"],
                                       capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
                    Nagini._found = r.stdout.strip()[:60] if r.returncode == 0 else ""
                except (OSError, subprocess.TimeoutExpired):
                    pass
        return Nagini._found or None

    @contextlib.contextmanager
    def alone(self):
        """One JVM at a time on this machine: Viper takes much memory, and too many at once fail in odd ways."""
        import fcntl
        with open(os.path.join(tempfile.gettempdir(), "anyproof-nagini-%d.lock" % os.getuid()), "w") as fh:
            end = time.time() + self.WAIT
            while True:
                try:
                    fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except OSError:
                    if time.time() > end:
                        raise TimeoutError()
                    time.sleep(0.5)
            yield

    def run(self, source, seconds):
        """(exit status or None on a timeout, output, seconds taken)."""
        exe = self.python()
        env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "MYPY")) and k not in (
            "CLASSPATH", "VIPERJAR", "BOOGIE_EXE", "Z3_EXE", "JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS")}
        env["JAVA_TOOL_OPTIONS"] = "-XX:ActiveProcessorCount=2"
        z3 = os.path.join(os.path.dirname(exe), "z3")
        with tempfile.TemporaryDirectory() as d, self.alone():
            d = os.path.realpath(d)
            with open(os.path.join(d, "unit.py"), "w", encoding="utf-8") as fh:
                fh.write(source)
            began = time.time()
            p = procs.Popen([exe, "-I", "-m", "nagini_translation.main", "--z3", z3,
                                  "--disable-branch-conditions", "unit.py"], cwd=d, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 start_new_session=True)
            try:
                out, _ = p.communicate(timeout=seconds)
                code = p.returncode
            except subprocess.TimeoutExpired:
                code = None
                try:                # the solver processes too
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    p.kill()
                out, _ = p.communicate()
        return code, out.decode("utf-8", "replace"), time.time() - began

    def errors(self, out):
        """[(line, message)] of a run that verified and refused something, or None when the output is anything else."""
        rows = [x.strip() for x in out.split("\n") if x.strip() and not x.startswith("Picked up JAVA_TOOL_OPTIONS")]
        if len(rows) < 3 or rows[0] != "Verification failed" or rows[1] != "Errors:" or not re.match(
                r"Verification took [\d.]+ seconds\.$", rows[-1]):
            return None
        found = [self.ERROR.match(x) for x in rows[2:-1]]
        return [(int(m.group(2)), m.group(1).strip()) for m in found] if all(found) else None

    def check(self, text, lang, func, spec, options):
        if lang != "python":
            return None
        try:
            unit = Unit(text, func, spec)
            ast.parse(unit.source)
        except (Refused, SyntaxError, ValueError, KeyError, AttributeError, TypeError, RecursionError):
            return None             # never check a different claim from the one written
        if not self.python():
            return None
        seconds = int(options.get("nagini_timeout", self.TIMEOUT))
        try:
            code, out, took = self.run(unit.source, seconds)
        except TimeoutError:
            return {"status": "inconclusive", "reason": "Nagini was not run: another run of it did not end within %d seconds" % self.WAIT}
        except OSError as e:
            return {"status": "inconclusive", "reason": "Nagini could not run: %s" % e}
        base = {"translated_contract": {"requires": unit.requires, "ensures": unit.ensures}, "seconds": round(took, 1),
                "functions_verified": unit.helpers + [func]}
        if unit.dropped:
            base["notes"] = ["not passed to Nagini (cannot be stated for it): " + "; ".join(unit.dropped[:6])]
        if code is None:
            return dict(base, status="inconclusive", reason="Nagini timed out after %d seconds" % seconds)
        found = self.errors(out)
        if code != 1 or found is None:
            rows = [x.strip() for x in out.split("\n") if x.strip() and not x.startswith("Picked up")]
            told = next((x for x in rows if x.startswith(("Type error", "Not supported", "Invalid"))), rows[0] if rows else "")
            return dict(base, status="inconclusive", reason="Nagini could not analyse this function (exit %s): %s" % (code, told[:200]))
        by = {}
        for line, msg in found:
            part, what = unit.places.get(line, ("unknown", ""))
            by.setdefault(part, []).append((line, what, msg))
        must = {line for line, (part, what) in unit.places.items() if part == "canary" and what == "must be refused"}
        if {line for line, _, _ in by.get("canary", [])} != must or "unknown" in by:
            return dict(base, status="inconclusive", reason="Nagini was not used: it did not refuse exactly the functions of "
                        "the self-check that must fail")
        open_goals = by.get("main", []) + by.get("helper", [])
        if open_goals:
            rows = []
            for line, what, msg in open_goals[:6]:
                rows.append("it could not prove %s" % what if what.startswith("'ensures") and "ostcondition" in msg
                            else "%s (%s)" % (re.sub(r"\b[vw]_(?=\w)", "", msg).rstrip(". ")[:160], what))
            return dict(base, status="inconclusive", open_goals=rows,
                        reason="Nagini did not prove the contract: %s. A failed proof is not a counterexample" % "; ".join(rows))
        reach = by.get("reach", [])
        if not reach or any(what != "false" for _, what, _ in reach):
            return dict(base, status="inconclusive", reason=(
                "Nagini proved the contract, but it did not refuse a copy of the function that promises False: no input "
                "meets the requires clauses, or the function never returns, so the proof would say nothing"))
        ends = unit.term and not by.get("ends")
        what = ("every ensures clause, and no " if unit.ensures else "no ") + (
            "division by zero, index out of range or failing assert")
        where = "for every input of the declared types" + (" that meets the requires clauses" if unit.requires else "")
        done = dict(base, status="tool_proved", claim="%s, %s; %s" % (what, where, (
            "every call returns" if ends else "termination is not claimed")),
            reason="Nagini proved %s, %s%s. %s" % (what, where, (
                "; the helpers it calls (%s) were proved too" % ", ".join(unit.helpers)) if unit.helpers else "", (
                "It also proved that every call returns" if ends else "Termination is not claimed")))
        if ends:
            done["terminates"] = True
        return done


BACKEND = Nagini()
