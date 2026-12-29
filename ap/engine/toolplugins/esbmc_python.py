"""ESBMC on Python: k-induction, which can prove a loop without a written invariant (github.com/esbmc/esbmc, 8 or later).

ESBMC does not get the user's file. It gets a program printed here from the syntax tree, when every construct of the function
is in a part of Python whose reading by ESBMC was attacked (docs/engineering/attacks/esbmc_python.py and esbmc_lists.py):
int, bool, float, str, lists of these, and tuples of up to four values of one type. Sets inside a function are kept as lists without
repeats; inner functions, lambdas as sort keys, ranges as values and the longer comprehensions become functions with plain loops
(HELPERS, Expr.lift). Refused among others: dict, class, recursion, try, `chr` (ESBMC 9.0.0 "proves" that no text holds a character
beyond ASCII), the order in which a set is walked, and for floats `//`, `%`, `**`, `sum` (its rounding depends on the Python version),
`round` to a number of digits, and texts of them.

Numbers. ESBMC's integers have 64 bits and Python's have no limit. So every int argument is taken from -2**31 to 2**31 - 1, and
every operation is checked for overflow of 64 bits; where one is possible nothing is claimed. Floats are doubles in both. Where an int
becomes a float it has to be one that a double holds exactly (LEAVES), or nothing is claimed; float arguments are finite and inside FAR.

Lists and strings. ESBMC's own "any list" and "any string" leave cases out without a word (long ones, NUL, DEL, all beyond ASCII).
The unknown ones are therefore built here, up to a length (Size) and with the characters of ALPHABET, and the result names both. With them
only a complete run of all rounds of all loops counts, never an induction step.

Before a proof about lists or strings is accepted, the real function is run on sample inputs, and ESBMC has to compute the same
results and the same truth of every clause on them (`agrees`). A model that is wrong about what this function uses shows up there.

The result is a bounded proof with its limits named, or a proof when there are only numbers and the requires clauses themselves
keep every one inside the limit (`0 <= n <= 1000`).

Written invariants are printed as assertions at the loop head. ESBMC checks them there and may use them in its induction step;
none is assumed. `raise` ends a run without a judgement, as in AnyProof's other tools; `1 // 0` is a failure. A proof under
requires clauses is asked again for an impossible result (backends.assist), so that an empty contract proves nothing.
"""
import ast
import collections
import copy
import json
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

from .. import backends, procs

LOW, HIGH = -2 ** 31, 2 ** 31 - 1
# limits of one try. length: elements of a list, characters of a text; words, word: texts in a list of texts, and characters of each;
# rounds: how often a loop is written out (ESBMC reports a loop that needs more, and then nothing is claimed)
Size = collections.namedtuple("Size", "low high length words word rounds")
FULL = Size(LOW, HIGH, 4, 3, 3, 6)
LESS = Size(LOW, HIGH, 3, 2, 2, 5)
FEW = Size(-10, 10, 3, 2, 2, 14)            # for loops that count to an argument
ALPHABET = set("\t\n\v\f\r") | {chr(c) for c in range(32, 127)}
FAR = 1000000.0
SINGLE = ("int", "str", "bool", "float")
LISTS = tuple("list:" + k for k in SINGLE)
SETS = tuple("set:" + k for k in ("int", "str"))
TUPLES = tuple("tuple:%s:%d" % (k, n) for k in SINGLE for n in (2, 3, 4))
# a set is a list without repeats and a tuple a list of a known length; what they do differently is kept apart by their kinds
SAY = dict({k: k for k in SINGLE}, **{k: "list[%s]" % k.split(":")[1] for k in LISTS + SETS + TUPLES})
EMPTY = dict({"int": "0", "bool": "False", "str": "''", "float": "0.0"}, **{k: "[]" for k in LISTS + SETS + TUPLES})
# How a variable is declared. A text that starts as '' keeps the size of that constant in ESBMC 9.0.0, and a longer value given
# to it later is misread; one that starts unknown is right. Nothing reads it before it is set: that is checked here.
START = dict(EMPTY, str="nondet_str()")
# methods without an effect: {name: (kinds of the arguments, kind of the result)}
TEXT = dict({n: ((), "str") for n in ("lower", "casefold", "upper", "swapcase", "strip", "lstrip", "rstrip")},
            **{n: ((), "bool") for n in ("isalpha", "isdigit", "isdecimal", "isnumeric", "isalnum", "isupper", "islower", "isspace")},
            startswith=(("str",), "bool"), endswith=(("str",), "bool"), find=(("str",), "int"), count=(("str",), "int"),
            replace=(("str", "str"), "str"), join=(("list:str",), "str"))
SAME = {"casefold": "lower", "isdecimal": "isdigit", "isnumeric": "isdigit"}      # the same on ASCII, and no text here holds anything else
OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^"}
COMPARE = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}

MARK = "  # a written invariant"
LEAVES = "  # outside what the model holds exactly"       # an assertion that says nothing about the contract when it fails

# Operations written out in the part of Python that is printed. {T}: int or str. ESBMC 9.0.0 has `in` for lists, and `==` and `+` for
# lists of texts, but needs minutes where it needs a second for these loops.
HELPERS = '''
def ap_range(a: int, b: int, s: int) -> list[int]:
    out: list[int] = []
    i = a
    if s > 0:
        while i < b:
            out.append(i)
            i = i + s
    else:
        while i > b:
            out.append(i)
            i = i + s
    return out

def ap_power(a: int, n: int) -> int:
    out = 1
    i = 0
    while i < n:
        out = out * a
        i = i + 1
    return out

def ap_times(a: str, n: int) -> list[str]:
    out: list[str] = []
    i = 0
    while i < n:
        out.append(a)
        i = i + 1
    return out

def ap_same_str(xs: list[str], ys: list[str]) -> bool:
    if len(xs) != len(ys):
        return False
    for x, y in zip(xs, ys):
        if x != y:
            return False
    return True

def ap_plus_str(xs: list[str], ys: list[str]) -> list[str]:
    out: list[str] = []
    for x in xs:
        out.append(x)
    for y in ys:
        out.append(y)
    return out

def ap_ordered(xs: list[float]) -> bool:
    for x in xs:
        if x != x:
            return False
    return True
''' + "".join('''
def ap_distinct_{T}(xs: list[{T}]) -> list[{T}]:
    out: list[{T}] = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out

def ap_within_{T}(xs: list[{T}], ys: list[{T}]) -> bool:
    for x in xs:
        if x not in ys:
            return False
    return True

def ap_both_{T}(xs: list[{T}], ys: list[{T}]) -> list[{T}]:
    out: list[{T}] = []
    for x in xs:
        if x in ys:
            out.append(x)
    return out

def ap_less_{T}(xs: list[{T}], ys: list[{T}]) -> list[{T}]:
    out: list[{T}] = []
    for x in xs:
        if x not in ys:
            out.append(x)
    return out
'''.replace("{T}", t) for t in ("int", "str")) + "".join('''
def ap_has_{T}(v: {T}, xs: list[{T}]) -> bool:
    for x in xs:
        if x == v:
            return True
    return False
'''.replace("{T}", t) for t in SINGLE)
SORTED = '''
def f(ap_xs):
    ap_keys = []
    ap_out = []
    for ap_x in ap_xs:
        ap_k = KEY
        ap_i = 0
        while ap_i < len(ap_keys) and ap_keys[ap_i] <= ap_k:
            ap_i = ap_i + 1
        ap_keys = ap_keys[:ap_i] + [ap_k] + ap_keys[ap_i:]
        ap_out = ap_out[:ap_i] + [ap_x] + ap_out[ap_i:]
    return ap_out
'''


def loads(*nodes):
    return {x.id for n in nodes for x in ast.walk(n) if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Load)}


def stores(*nodes):
    return {x.id for n in nodes for x in ast.walk(n) if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load)}


def targets_inside(*nodes):
    """The names that comprehensions and lambdas have for themselves."""
    return {v for n in nodes for x in ast.walk(n) if isinstance(x, (ast.comprehension, ast.Lambda))
            for v in (stores(x.target) if isinstance(x, ast.comprehension) else {a.arg for a in x.args.args})}


class Put(ast.NodeTransformer):
    """The name ELT replaced by an expression."""
    def __init__(self, n):
        self.n = n

    def visit_Name(self, x):
        return self.n if x.id == "ELT" else x


class Renamed(ast.NodeTransformer):
    def __init__(self, names):
        self.names = names

    def visit_Name(self, n):
        return ast.copy_location(ast.Name(self.names.get(n.id, n.id), n.ctx), n)


class Refused(Exception):
    pass


class Unknown(Exception):
    """An empty list whose elements are not known yet."""


def kind_of(note):
    if isinstance(note, ast.Name) and note.id in SINGLE:
        return note.id
    if isinstance(note, ast.Subscript) and isinstance(note.value, ast.Name):
        of, a = note.value.id.lower(), note.slice
        if of in ("list", "set") and isinstance(a, ast.Name) and "%s:%s" % (of, a.id) in SAY:
            return "%s:%s" % (of, a.id)
        if of == "tuple" and isinstance(a, ast.Tuple) and all(isinstance(x, ast.Name) for x in a.elts) and len({x.id for x in a.elts}) == 1 \
                and "tuple:%s:%d" % (a.elts[0].id, len(a.elts)) in SAY:
            return "tuple:%s:%d" % (a.elts[0].id, len(a.elts))
    raise Refused("a type other than int, bool, float, str and lists or short tuples of one of these")


def element(k):
    return k.split(":")[1]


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
                        if type(v) in (int, bool, str):
                            self.constants[t.id] = v
        for t in twice:
            self.constants.pop(t)
        from .. import universal
        self.invariants = universal.loop_invariants(text, {"line": 0, "end_line": len(text.split("\n"))}, "python") if invariants else {}
        self.changing = set()   # functions that may change a list they did not make
        self.ops = {}           # {text of an operation's function: its name}
        self.count, self.made = 0, []      # functions printed for comprehensions, inner ones first
        self.done, self.open, self.rich = {}, [], False
        self.kinds = {}         # {name of a function made here: its signature}
        if any((getattr(n, "id", None) or getattr(n, "arg", None) or getattr(n, "name", None) or "").startswith("ap_") for n in ast.walk(tree)):
            raise Refused("a name that is used here")

    def helper(self, name):
        if name not in self.defs:
            self.defs[name] = next(n for n in ast.parse(HELPERS).body if n.name == name)
        return self.function(name)

    def signature(self, f):
        if f.name in self.kinds:
            return self.kinds[f.name]
        a = f.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or f.decorator_list or f.returns is None:
            raise Refused("the form of %s" % f.name)
        return [(p.arg, kind_of(p.annotation)) for p in a.args], kind_of(f.returns)

    def function(self, name, called=True):
        if name in self.open:
            raise Refused("recursion")
        if name not in self.done:
            if name not in self.defs:
                raise Refused("the function %s" % name)
            self.open.append(name)
            body = Body(self, self.defs[name])
            self.done[name] = body.text()
            self.open.pop()
            if body.changed & body.shared:
                self.changing.add(name)
        if called and name in self.changing:        # then the order in which an expression is evaluated would matter
            raise Refused("a call of a function that changes a list it was given")
        return self.signature(self.defs[name])


class Expr:
    """An expression of the code or of a clause: (text, kind). `names`: {source name: (printed name, kind)}."""

    CALL = re.compile(r"\b[ofc]_\w+\(")

    def __init__(self, unit, names, defined=None, code=True, new=None, out=None, pad="", inner=None):
        self.inner = inner or {}        # {inner function: its node, or None where it is not defined yet}
        self.unit, self.names, self.defined, self.code = unit, names, defined, code
        # `out` receives lines that have to run before the expression, `new(kind)` makes a variable for them
        self.new, self.out, self.pad = new, out, pad

    def hold(self, t, k):
        """The value in a variable of its own."""
        v = self.new(k)
        self.out.append(self.pad + "%s = %s" % (v, t))
        return v

    def flat(self, t, k):
        return (self.hold(t, k) if self.CALL.search(t) else t), k

    def apart(self, f, *args):
        """(what f gives, the lines it needs), the lines one step deeper: for a part that Python may not evaluate."""
        was = self.out, self.pad
        self.out, self.pad = [], self.pad + "    "
        try:
            return f(*args), self.out
        finally:
            self.out, self.pad = was

    def chain(self, word, parts):
        """a and b and c, or with or; `parts` are functions that print each."""
        text = parts[0]()
        for f in parts[1:]:
            t, lines = self.apart(f)
            if not lines:
                text = "(%s %s %s)" % (text, word, t)
                continue
            text = self.hold(text, "bool")
            self.out += [self.pad + "if %s%s:" % ("" if word == "and" else "not ", text)] + lines + [self.pad + "    %s = %s" % (text, t)]
        return text

    def either(self, n):
        test = self.bool(n.test)
        (a, la), (b, lb) = self.apart(self.go, n.body), self.apart(self.go, n.orelse)
        k = a[1]
        if k != b[1]:       # an int or a float, whichever the run gives, is refused in asint
            a, b, k = (self.asint(*a), "int"), (self.asint(*b), "int"), "int"
        if not la and not lb and k in ("int", "bool"):
            return "(%s if %s else %s)" % (a[0], test, b[0]), k
        v = self.new(k)
        self.out += [self.pad + "if %s:" % test] + la + [self.pad + "    %s = %s" % (v, a[0]), self.pad + "else:"] + lb + [self.pad + "    %s = %s" % (v, b[0])]
        return v, k

    def leaves(self, test):
        """Nothing is claimed when `test` can be false."""
        self.out.append(self.pad + "assert %s%s" % (test, LEAVES))

    def asfloat(self, t, k):
        if k == "float":
            return t
        t = self.hold(self.asint(t, k), "int")
        self.leaves("%s >= -%d and %s <= %d" % (t, 2 ** 53, t, 2 ** 53))
        return self.via("{0} * 1.0", "float", (t, "int"))[0]

    def help(self, name, ret, *args):
        """One of HELPERS on values; `ret` is the kind that its result has here."""
        self.unit.rich = True
        self.unit.helper(name)
        return self.hold("f_%s(%s)" % (name, ", ".join(self.flat(*a)[0] for a in args)), ret), ret

    def lift(self, args, body, rets, own=()):
        """The statements `body` as a function of its own, called here. `args`: [(name in the body, text, kind)]; what else it reads of
        the names here is handed to it as well, with the values of this moment. `rets`: kinds of the result, tried in this order."""
        self.unit.rich = True
        read = loads(*body)
        if read & set(self.inner) or not self.code and read & set(self.unit.defs) or targets_inside(*body) & (set(self.names) - set(own)):
            raise Refused("this inner function")
        caught = sorted((read & set(self.names)) - {a for a, _, _ in args} - set(own))
        given = [(t, k) for _, t, k in args] + [self.go(ast.Name(v, ast.Load())) for v in caught]
        new = {v: "ap_w%d" % i for i, v in enumerate([a for a, _, _ in args] + caught)}
        body = [ast.fix_missing_locations(Renamed(new).visit(copy.deepcopy(n))) for n in body]
        given = [self.flat(*g) for g in given]
        why = None
        for ret in rets:
            self.unit.count += 1
            name, opened = "ap_l%d" % self.unit.count, list(self.unit.open)
            f = ast.parse("def %s(%s): pass" % (name, ", ".join(new.values()))).body[0]
            f.body = body
            self.unit.defs[name], self.unit.kinds[name] = f, ([(w, k) for w, (_, k) in zip(new.values(), given)], ret)
            try:
                self.unit.function(name)
            except Refused as e:
                why = why or e
                self.unit.open[:] = opened
                continue
            return self.hold("f_%s(%s)" % (name, ", ".join(t for t, _ in given)), ret), ret
        raise why

    def nested(self, n):
        """A call of a function that is defined inside this one. What it reads of the outer names has the value of this moment, as in Python."""
        g = self.inner[n.func.id]
        if g is None or not self.code or n.keywords or any(isinstance(a, ast.Starred) for a in n.args):
            raise Refused("this call of an inner function")
        params, ret = self.unit.signature(g)
        if len(params) != len(n.args):
            raise Refused("a call with another number of arguments")
        args = []
        for x, (p, k) in zip(n.args, params):
            t, had = self.go(x)
            if had != k:
                raise Refused("an argument of another type")
            args.append((p, self.hold(t, k), k))
        own = {p for p, _ in params} | stores(*g.body)
        if own & targets_inside(*g.body) & set(self.names):
            raise Refused("a name with two meanings")
        return self.lift(args, g.body, [ret], own)

    def untyped(self, g, args):
        """A call of a function without type notes: read with the types that it is given here."""
        a = g.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or g.decorator_list or len(a.args) != len(args) or g.name in self.unit.open or targets_inside(*g.body) & {p.arg for p in a.args}:
            raise Refused("the form of %s" % g.name)
        given = []
        for x, p in zip(args, a.args):
            t, k = self.go(x)
            given.append((p.arg, self.hold(t, k), k))
        self.unit.open.append(g.name)
        try:
            here = Expr(self.unit, {}, None, True, self.new, self.out, self.pad)        # it sees none of the names of this function
            return here.lift(given, g.body, [kind_of(g.returns)] if g.returns else SINGLE + LISTS)
        finally:
            self.unit.open.remove(g.name)

    def feed(self, n):
        """What is given to something that takes every element: a generator is read as a list, a range written out."""
        if isinstance(n, ast.GeneratorExp):
            return self.go(ast.ListComp(n.elt, n.generators))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("map", "filter") and len(n.args) == 2 and not n.keywords \
                and not {n.func.id} & (set(self.names) | set(self.unit.defs) | set(self.inner)):
            f, seq = n.args
            if isinstance(f, ast.Lambda) and len(f.args.args) == 1 and not (f.args.defaults or f.args.vararg or f.args.kwarg or f.args.kwonlyargs or f.args.posonlyargs):
                v, e = f.args.args[0].arg, f.body
            elif isinstance(f, ast.Name) and f.id not in self.names:
                v, e = "ap_v", ast.Call(f, [ast.Name("ap_v", ast.Load())], [])
            else:
                raise Refused("this form of %s" % n.func.id)
            if v in loads(seq):
                raise Refused("a name with two meanings")
            return self.go(ast.ListComp(e if n.func.id == "map" else ast.Name(v, ast.Load()), [ast.comprehension(ast.Name(v, ast.Store()), seq, [] if n.func.id == "map" else [e], 0)]))
        if self.ranged(n):
            a = [self.int(x) for x in n.args]
            step = 1 if len(a) < 3 else self.constant(n.args[2])
            return self.help("ap_range", "list:int", ("0" if len(a) == 1 else a[0], "int"), (a[0] if len(a) == 1 else a[1], "int"), (str(step), "int"))
        return self.go(n)

    def ranged(self, n):
        return isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "range" and not {"range"} & (set(self.names) | set(self.unit.defs) | set(self.inner)) \
            and not n.keywords and 1 <= len(n.args) <= 3 and not any(isinstance(a, ast.Starred) for a in n.args)

    @staticmethod
    def constant(n):
        try:
            v = ast.literal_eval(n)
        except ValueError:
            v = None
        if type(v) is not int or not v:
            raise Refused("a step that is not a constant")
        return v

    def row(self, n):
        """What is walked from its first element to its last."""
        t, k = self.fed(n, "str", *LISTS + TUPLES)
        return t, "list:" + element(k) if k in TUPLES else k

    def times(self, a, n):
        """[v] * n and "text" * n."""
        a, n = self.flat(*a), self.hold(n, "int")
        if a[1] == "str":
            many = self.help("ap_times", "list:str", a, (n, "int"))
            return self.via("''.join({0})", "str", many)
        self.unit.count += 1
        return self.lift([("ap_a", a[0], a[1]), ("ap_n", n, "int")], ast.increment_lineno(ast.parse("ap_r = []\nfor ap_i in range(ap_n):\n    ap_r.extend(ap_a)\nreturn ap_r"), 10 ** 6).body, [a[1]], own={"ap_r", "ap_i"})

    def fed(self, n, *kinds):
        t, k = self.feed(n)
        if k not in kinds:
            raise Refused("a %s in this place" % k)
        return t, k

    def by_key(self, f, n):
        """sorted, min or max with a key: an insertion sort that keeps equal ones in order, as Python's does."""
        given = {k.arg: k.value for k in n.keywords}
        key, back = given.pop("key"), given.pop("reverse", ast.Constant(False))
        if given or len(n.args) != 1 or not isinstance(back, ast.Constant) or type(back.value) is not bool or f != "sorted" and "reverse" in {k.arg for k in n.keywords}:
            raise Refused("this form of %s" % f)
        if isinstance(key, ast.Name) and (key.id in ("len", "abs") or key.id in self.unit.defs) and key.id not in self.names and key.id not in self.inner:
            key = ast.Lambda(ast.arguments([], [ast.arg("ap_v")], None, [], [], None, []), ast.Call(key, [ast.Name("ap_v", ast.Load())], []))
        if not isinstance(key, ast.Lambda) or len(key.args.args) != 1 or key.args.defaults or key.args.vararg or key.args.kwarg or key.args.kwonlyargs or key.args.posonlyargs:
            raise Refused("this key")
        x = self.fed(n.args[0], *LISTS)
        if key.args.args[0].arg in targets_inside(key.body):
            raise Refused("a name with two meanings")
        if isinstance(key.body, ast.Tuple) and key.body.elts:       # by the last part first; each later sort keeps the order of equal ones
            t = x
            for part in reversed(key.body.elts):
                t = self.sort(t, key.args.args[0].arg, part, back.value or f == "max")
        else:
            t = self.sort(x, key.args.args[0].arg, key.body, back.value or f == "max")
        return t if f == "sorted" else self.via("{0}[0]", element(x[1]), t)

    def sort(self, x, arg, key, back):
        tree = ast.increment_lineno(ast.parse(SORTED).body[0], 10 ** 6)        # no line of the user's, where an invariant could stand
        value = Renamed({arg: "ap_x"}).visit(copy.deepcopy(key))
        for m in ast.walk(tree):
            if isinstance(m, ast.Assign) and isinstance(m.value, ast.Name) and m.value.id == "KEY":
                m.value = value
            if isinstance(m, ast.Compare) and isinstance(m.ops[0], ast.LtE) and m.left is not value and any(isinstance(y, ast.Name) and y.id == "ap_keys" for y in ast.walk(m.left)) and back:
                m.ops = [ast.GtE()]
        return self.lift([("ap_xs", self.hold(*x), x[1])], tree.body, [x[1]], own={"ap_x", "ap_k", "ap_i", "ap_keys", "ap_out"})

    def distinct(self, x):
        return self.help("ap_distinct_" + element(x[1]), "set:" + element(x[1]), x)

    def joined(self, a, op, b):
        """a | b and the like, of two sets."""
        if a[1] != b[1] or a[1] not in SETS:
            raise Refused("this operation on a set")
        e, k = element(a[1]), a[1]
        if op == "|":
            return self.distinct((self.via("{0} + {1}", "list:" + e, a, b)[0], "list:" + e))
        if op == "^":
            return self.joined(self.joined(a, "-", b), "|", self.joined(b, "-", a))
        return self.help("ap_%s_%s" % ({"&": "both", "-": "less"}[op], e), k, a, b)

    def subset(self, a, o, b):
        if a[1] != b[1]:
            raise Refused("a comparison of these kinds")
        if o in (ast.Gt, ast.GtE):
            a, b, o = b, a, {ast.Gt: ast.Lt, ast.GtE: ast.LtE}[o]
        t = self.help("ap_within_" + element(a[1]), "bool", a, b)[0]
        if o is ast.LtE:
            return t
        na, nb = self.via("len({0})", "int", a)[0], self.via("len({0})", "int", b)[0]
        return "(%s%s and %s %s %s)" % ("not " if o is ast.NotEq else "", *("(" + t if o is ast.NotEq else t, na, "<" if o is ast.Lt else "==", nb + ")" * (o is ast.NotEq)))

    def bool(self, n):
        if isinstance(n, ast.BoolOp):
            return self.chain("and" if isinstance(n.op, ast.And) else "or", [lambda v=v: self.bool(v) for v in n.values])
        t, k = self.go(n)
        return t if k == "bool" else "(%s != 0.0)" % t if k == "float" else "(%s != 0)" % (t if k == "int" else self.via("len({0})", "int", (t, k))[0])

    @staticmethod
    def asint(t, k):
        if k not in ("int", "bool"):
            raise Refused("a %s where a whole number is needed" % k)
        return t if k == "int" else "(1 if %s else 0)" % t

    def int(self, n):
        return self.asint(*self.go(n))

    def via(self, form, ret, *args):
        """One operation on lists or strings, as a function of its own whose arguments and result have declared types; the
        arguments are plain values or variables, and the result goes into a variable.

        Written in place ESBMC 9.0.0 gets some of them wrong: `len(s) > -3` (a length without a sign), `ord(c) - 200 < 0`,
        `len(xs) in xs` (a length is not taken for an int element), `xs.append(sum(xs))` and, in a loop, `s + f(x)` (the
        result of a function handed on directly). `ret` None: an operation that changes its first argument."""
        self.unit.rich = True
        args = [self.flat(*a) for a in args]
        done = form.format(*["a%d" % i for i in range(len(args))])
        head = "(%s) -> %s:\n    %s" % (", ".join("a%d: %s" % (i, SAY[k]) for i, (_, k) in enumerate(args)), SAY.get(ret), done if ret is None else
                                       "r: %s = %s\n    return r" % (SAY[ret], done))
        if head not in self.unit.ops:
            self.unit.ops[head] = "o_%d" % (len(self.unit.ops) + 1)
        call = "%s(%s)" % (self.unit.ops[head], ", ".join(t for t, _ in args))
        return (call if ret is None else self.hold(call, ret)), ret

    def of(self, n, *kinds):
        t, k = self.go(n)
        if k not in kinds:
            raise Refused("a %s in this place" % k)
        return t, k

    def list(self, n, want=None):
        """A list literal; an empty one needs to be told its kind."""
        if not n.elts:
            if want not in LISTS:
                raise Refused("an empty list of unknown kind")
            return "[]", want
        parts = [self.go(x) for x in n.elts]
        if len({k for _, k in parts}) != 1 or parts[0][1] not in SINGLE:
            raise Refused("a list of mixed elements")
        if any("(" in t for t, _ in parts):
            return self.via("[%s]" % ", ".join("{%d}" % i for i in range(len(parts))), "list:" + parts[0][1], *parts)
        return "[%s]" % ", ".join(t for t, _ in parts), "list:" + parts[0][1]

    def comprehension(self, n, use="list"):
        """[elt for x in seq if ...], also from a generator inside all, any and sum: a function of its own with a plain loop.
        ESBMC 9.0.0 has comprehensions, and takes `len(w) > -3` in the condition of one for false."""
        g = n.generators[0]
        if any(x.is_async for x in n.generators):
            raise Refused("this comprehension")
        if len(n.generators) != 1 or not isinstance(g.target, ast.Name) or isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and (
                g.iter.func.id in ("enumerate", "zip", "reversed") or g.iter.func.id == "range" and len(g.iter.args) == 3):
            return self.long(n, use)
        self.unit.rich = True
        self.unit.count += 1
        me = "c_%d" % self.unit.count
        it = g.iter
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" and not {"range"} & (set(self.names) | set(self.unit.defs)) \
                and not it.keywords and 1 <= len(it.args) <= 2:
            low, stop = ("0", self.int(it.args[0])) if len(it.args) == 1 else (self.int(it.args[0]), self.int(it.args[1]))
            given, head, item, k = [("lo", "int", low), ("hi", "int", stop)], "i: int = lo", "i", "int"
            test = "i < hi"
        else:
            seq, k = self.row(it)
            given, head, item, test = [("seq", k, seq)], "i: int = 0", "seq[i]", "i < len(seq)"
            k = "str" if k == "str" else element(k)
        used = {x.id for part in [n.elt] + g.ifs for x in ast.walk(part) if isinstance(x, ast.Name)} - {g.target.id}
        if g.target.id in self.inner:
            raise Refused("a name with two meanings")
        for v in used & {v for v, f in self.inner.items() if f}:        # and what the inner functions read that are called there
            f = self.inner[v]
            free = loads(*f.body) - {a.arg for a in f.args.args} - stores(*f.body)
            if g.target.id in free:
                raise Refused("a name with two meanings")
            used = used | free
        caught = {v: self.go(ast.Name(v, ast.Load())) for v in sorted(used) if v in self.names}
        names = {v: ("w%d" % c, kind) for c, (v, (_, kind)) in enumerate(caught.items())}
        own, lines = [], []         # variables and lines of the new function

        def new(kind):
            own.append("    t%d: %s = %s" % (len(own), SAY[kind], START[kind]))
            return "t%d" % (len(own) - 1)
        inner = Expr(self.unit, dict(names, **{g.target.id: ("e", k)}), None, self.code, new, lines, "        ", self.inner)
        for c in g.ifs:
            lines.append(inner.pad + "if %s:" % inner.bool(c))
            inner.pad += "    "
        elt, ke = (inner.bool(n.elt), "bool") if use in ("any", "all") else (inner.int(n.elt), "int") if use == "sum" else inner.go(n.elt)
        if ke not in SINGLE:
            raise Refused("a list of lists")
        ret = {"list": "list:" + ke, "sum": "int"}.get(use, "bool")
        out = ["def %s(%s) -> %s:" % (me, ", ".join(["%s: %s" % (v, SAY[kind]) for v, kind, _ in given] + ["%s: %s" % (v, SAY[kind]) for v, kind in names.values()]), SAY[ret]),
               "    e: %s = %s" % (SAY[k], START[k])]
        out += {"list": ["    r: %s = []" % SAY["list:" + ke]], "sum": ["    r: int = 0"]}.get(use, []) + ["    " + head, "    while %s:" % test, "        e = " + item, "        i = i + 1"]
        pad = inner.pad
        lines += {"list": [pad + inner.via("{0}.append({1})", None, ("r", "list:" + ke), (elt, ke))[0]] if use == "list" else [], "sum": [pad + "r = r + " + elt],
                  "any": [pad + "if %s:" % elt, pad + "    return True"], "all": [pad + "if not %s:" % elt, pad + "    return False"]}[use]
        out[1:1] = own
        out += lines
        out.append("    return " + {"any": "False", "all": "True"}.get(use, "r"))
        self.unit.made.append("\n".join(out))
        return self.hold("%s(%s)" % (me, ", ".join([self.flat(t, kind)[0] for _, kind, t in given] + [t for t, _ in caught.values()])), ret), ret

    def long(self, n, use):
        """A comprehension with several `for`, or over pairs: as the loops that it stands for."""
        targets = [v for g in n.generators for v in sorted(stores(g.target))]
        if len(set(targets)) != len(targets) or any(loads(g.iter) & set(targets[i:]) for i, g in enumerate(n.generators)) and any(
                loads(g.iter) & {v for h in n.generators[i:] for v in stores(h.target)} for i, g in enumerate(n.generators)) \
                or set(targets) & (targets_inside(n.elt, *[c for g in n.generators for c in g.ifs + [g.iter]]) | set(self.inner)):
            raise Refused("a name with two meanings")
        body = ast.parse({"list": "ap_r.append(ELT)", "sum": "ap_r = ap_r + ELT", "any": "if ELT:\n    return True", "all": "if not ELT:\n    return False"}[use]).body
        body = [Put(n.elt).visit(x) for x in body]
        for g in reversed(n.generators):
            for c in reversed(g.ifs):
                body = [ast.If(c, body, [])]
            body = [ast.For(g.target, g.iter, body, [])]
        body = ast.parse({"list": "ap_r = []", "sum": "ap_r = 0"}.get(use, "")).body + body + ast.parse("return " + {"any": "False", "all": "True"}.get(use, "ap_r")).body
        for x in body:
            for y in ast.walk(x):       # loops are told apart by their lines
                if isinstance(y, ast.For):
                    self.unit.count += 1
                    y.lineno = y.end_lineno = 10 ** 6 + self.unit.count
            ast.fix_missing_locations(x)
        return self.lift([], body, {"list": LISTS, "sum": ["int"]}.get(use, ["bool"]), own=set(targets) | {"ap_r"})

    def number(self, n):
        return self.int(n), "int"

    def method(self, n):
        x = t, k = self.go(n.func.value)
        f, a = n.func.attr, n.args
        if n.keywords or any(isinstance(y, ast.Starred) for y in a):
            raise Refused("the arguments of %s" % f)
        if k == "str" and f == "split" and len(a) <= 1:
            if a and not (isinstance(a[0], ast.Constant) and isinstance(a[0].value, str) and a[0].value):
                raise Refused("split at something unknown")
            return self.via("{0}.split(%s)" % (self.go(a[0])[0] if a else ""), "list:str", x)
        if k == "str" and f in TEXT and len(a) == len(TEXT[f][0]):
            return self.via("{0}.%s(%s)" % (SAME.get(f, f), ", ".join("{%d}" % (i + 1) for i in range(len(a)))), TEXT[f][1], x, *[self.fed(y, w) for y, w in zip(a, TEXT[f][0])])
        if k == "str" and f == "isascii" and not a:
            return "True", "bool"           # every text here is
        if f == "copy" and not a and k in LISTS + SETS:
            return self.via("{0}[:]", k, x)
        if k in SETS and len(a) == 1 and f in ("union", "intersection", "difference", "symmetric_difference"):
            return self.joined(x, {"union": "|", "intersection": "&", "difference": "-", "symmetric_difference": "^"}[f], self.of(a[0], k))
        if k in SETS and len(a) == 1 and f in ("issubset", "issuperset"):
            return self.subset(x, ast.LtE if f == "issubset" else ast.GtE, self.of(a[0], k)), "bool"
        if k in LISTS and f in ("count", "index") and len(a) == 1:
            return self.via("{0}.%s({1})" % f, "int", x, self.of(a[0], element(k)))
        raise Refused("the method %s" % f)

    def part(self, n):
        x = t, k = self.of(n.value, "str", *LISTS + TUPLES)
        if not isinstance(n.slice, ast.Slice):
            return self.via("{0}[{1}]", "str" if k == "str" else element(k), x, self.number(n.slice))
        if k in TUPLES:
            raise Refused("a part of a tuple")
        step = 1
        if n.slice.step is not None:
            try:
                step = ast.literal_eval(n.slice.step)
            except ValueError:
                step = None
            if type(step) is not int or not step or abs(step) > 9:
                raise Refused("a slice with this step")
        ends = [self.number(y) for y in (n.slice.lower, n.slice.upper) if y is not None]
        lo = "" if n.slice.lower is None else "{1}"
        hi = "" if n.slice.upper is None else "{%d}" % len(ends)
        return self.via("{0}[%s:%s%s]" % (lo, hi, "" if step == 1 else ":%d" % step), k, x, *ends)

    def member(self, a, o, b):
        no = "not " if isinstance(o, ast.NotIn) else ""
        if isinstance(b, (ast.List, ast.Tuple, ast.Set)):
            self.plain([a])
            t, k = self.go(a)
            each = [self.go(x) for x in b.elts]
            if not each or k in LISTS or any(kx != k for _, kx in each):
                raise Refused("a membership in this")
            return "(%s(%s))" % (no, " or ".join("(%s == %s)" % (t, x) for x, _ in each))
        if self.ranged(b) and len(b.args) < 3:
            v, ends = self.hold(self.of(a, "int")[0], "int"), [self.int(y) for y in b.args]
            return "(%s(%s <= %s and %s < %s))" % (no, "0" if len(ends) == 1 else ends[0], v, v, ends[-1])
        x = self.of(b, "str", *LISTS + SETS + TUPLES)
        return "(%s%s)" % (no, self.has(self.of(a, "str" if x[1] == "str" else element(x[1])), x))

    def has(self, v, x):
        """v in x, for a text or a list."""
        if x[1] == "str":
            return self.via("{0} in {1}", "bool", v, x)[0]
        if v[1] == "float":         # Python finds the very same NaN, which is not equal to itself
            v = self.hold(*v), "float"
            self.leaves("%s == %s" % (v[0], v[0]))
        return self.help("ap_has_" + v[1], "bool", v, x)[0]

    def pair(self, a, o, b):
        """One comparison."""
        if isinstance(o, (ast.In, ast.NotIn)):
            return self.member(a, o, b)
        if type(o) not in COMPARE:
            raise Refused("this comparison")
        for x, y in ((a, b), (b, a)):
            if isinstance(x, ast.List) and not x.elts and isinstance(o, (ast.Eq, ast.NotEq)):
                return "(%s %s 0)" % (self.via("len({0})", "int", self.of(y, *LISTS))[0], COMPARE[type(o)])
        (ta, ka), (tb, kb) = self.go(a), self.go(b)
        if ka in ("int", "bool") and kb in ("int", "bool"):
            return "(%s %s %s)" % (self.asint(ta, ka), COMPARE[type(o)], self.asint(tb, kb))
        if "float" in (ka, kb) and {ka, kb} <= {"float", "int", "bool"}:
            return "(%s %s %s)" % (self.asfloat(ta, ka), COMPARE[type(o)], self.asfloat(tb, kb))
        if ka in SETS:
            return self.subset((ta, ka), type(o), (tb, kb))
        if ka != kb or ka in LISTS + TUPLES and not isinstance(o, (ast.Eq, ast.NotEq)):
            raise Refused("a comparison of these kinds")
        if element(ka + ":") == "str" and ka != "str":
            return "(%s%s)" % ("not " if isinstance(o, ast.NotEq) else "", self.help("ap_same_str", "bool", (ta, ka), (tb, kb))[0])
        if element(ka + ":") == "float":
            ta = self.ordinary((ta, "list:float"))[0]
        return self.via("{0} %s {1}" % COMPARE[type(o)], "bool", (ta, ka), (tb, kb))[0]

    def go(self, n):
        t, k = self.value(n)
        if k not in ("int", "bool"):
            self.unit.rich = True
        return t, k

    def value(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return repr(n.value), "bool"
            if type(n.value) is int and abs(n.value) < 2 ** 62:
                return str(n.value), "int"
            if type(n.value) is float and abs(n.value) < float("inf"):
                return repr(n.value), "float"
            if type(n.value) is str and len(n.value) <= 40 and set(n.value) <= ALPHABET:
                return repr(n.value), "str"
            raise Refused("a constant that is not a small int, a bool or a plain text")
        if isinstance(n, ast.Name):
            if n.id in self.names:
                if self.defined is not None and n.id not in self.defined:
                    raise Refused("%s may be read before it has a value" % n.id)
                return self.names[n.id]
            if n.id in self.unit.constants and n.id not in self.inner:
                return self.go(ast.Constant(self.unit.constants[n.id]))
            raise Refused("the name %s" % n.id)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(not %s)" % self.bool(n.operand), "bool"
            if isinstance(n.op, ast.USub):
                t, k = self.go(n.operand)
                return ("(-1.0 * %s)" % t, k) if k == "float" else ("(0 - %s)" % self.asint(t, k), "int")
            if isinstance(n.op, ast.UAdd):
                t, k = self.go(n.operand)
                return (t, k) if k == "float" else (self.asint(t, k), "int")
            if isinstance(n.op, ast.Invert):
                return "(0 - %s - 1)" % self.int(n.operand), "int"
        if isinstance(n, ast.List):
            return self.list(n)
        if isinstance(n, ast.Tuple) and 2 <= len(n.elts) <= 4 and not any(isinstance(x, ast.Starred) for x in n.elts):
            t, k = self.list(n)
            return t, "tuple:%s:%d" % (element(k), len(n.elts))
        if isinstance(n, ast.Set) and not any(isinstance(x, ast.Starred) for x in n.elts):
            return self.distinct(self.apt(self.list(n)))
        if isinstance(n, ast.SetComp):
            return self.distinct(self.apt(self.comprehension(n)))
        if isinstance(n, ast.JoinedStr):
            return self.filled(n)
        if isinstance(n, ast.ListComp):
            return self.comprehension(n)
        if isinstance(n, ast.Subscript):
            return self.part(n)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
            return self.method(n)
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and isinstance(n.right, ast.Constant) and type(n.right.value) is int and 1 <= n.right.value <= 4:
            t = self.int(n.left)
            t = self.hold(t, "int") if self.unit.rich and "(" in t else t
            if not self.unit.rich:
                self.plain([n.left])
            return "(%s)" % " * ".join([t] * n.right.value), "int"
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            a, b = self.int(n.left), self.hold(self.int(n.right), "int")
            self.leaves("%s >= 0" % b)          # else the result is a float
            return self.help("ap_power", "int", (a, "int"), (b, "int"))
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.LShift, ast.RShift)):
            by = n.right.value if isinstance(n.right, ast.Constant) else None
            if type(by) is not int or not 0 <= by <= 40:
                raise Refused("a shift by something unknown")
            return "(%s %s %d)" % (self.int(n.left), "*" if isinstance(n.op, ast.LShift) else "//", 2 ** by), "int"
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
            a = self.asfloat(*self.go(n.left))
            b = self.hold(self.asfloat(*self.go(n.right)), "float")
            self.out.append(self.pad + "assert %s != 0.0" % b)
            return "(%s / %s)" % (a, b), "float"
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add):
            (a, ka), (b, kb) = self.go(n.left), self.go(n.right)
            if ka == kb and ka not in ("int", "bool", "float"):
                if ka == "str":         # in place: as a function of its own ESBMC stops at it in a loop
                    return "(%s + %s)" % (self.flat(a, ka)[0], self.flat(b, kb)[0]), ka
                if ka == "list:str":
                    return self.help("ap_plus_str", ka, (a, ka), (b, kb))
                if ka not in LISTS:
                    raise Refused("a sum of these")
                return self.via("{0} + {1}", ka, (a, ka), (b, kb))
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            (a, ka), (b, kb) = self.go(n.left), self.go(n.right)
            if "float" in (ka, kb) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "(%s %s %s)" % (self.asfloat(a, ka), OPS[type(n.op)], self.asfloat(b, kb)), "float"
            if isinstance(n.op, ast.Mult) and {ka, kb} & {"str", *LISTS} and {ka, kb} & {"int", "bool"}:
                return self.times((a, ka), self.asint(b, kb)) if kb in ("int", "bool") else self.times((b, kb), self.asint(a, ka))
            if ka in SETS and OPS[type(n.op)] in "&|^-":
                return self.joined((a, ka), OPS[type(n.op)], (b, kb))
            if ka == kb == "bool" and OPS[type(n.op)] in "&|^":
                raise Refused("a bit operation on truth values")
            return "(%s %s %s)" % (self.asint(a, ka), OPS[type(n.op)], self.asint(b, kb)), "int"
        if isinstance(n, ast.BoolOp):
            def part(v):
                t, k = self.go(v)
                if k != "bool":
                    raise Refused("and/or between numbers")
                return t
            return self.chain("and" if isinstance(n.op, ast.And) else "or", [lambda v=v: part(v) for v in n.values]), "bool"
        if isinstance(n, ast.Compare):
            sides = [n.left] + n.comparators
            self.plain(sides[1:-1])
            return self.chain("and", [lambda a=a, o=o, b=b: self.pair(a, o, b) for a, o, b in zip(sides, n.ops, sides[1:])]), "bool"
        if isinstance(n, ast.IfExp):
            return self.either(n)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in self.inner:
            return self.nested(n)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("sorted", "min", "max") and n.func.id not in self.names and n.func.id not in self.unit.defs \
                and "key" in {k.arg for k in n.keywords}:
            return self.by_key(n.func.id, n)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "sorted" and [k.arg for k in n.keywords] == ["reverse"] and not isinstance(n.keywords[0].value, ast.Constant) \
                and len(n.args) == 1 and isinstance(n.args[0], ast.Name):
            back = ast.Call(n.func, n.args, [ast.keyword("reverse", ast.Constant(True))])
            return self.either(ast.IfExp(n.keywords[0].value, back, ast.Call(n.func, n.args, [])))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "sorted" and n.func.id not in self.names and n.func.id not in self.unit.defs \
                and len(n.args) == 1 and len(n.keywords) == 1 and n.keywords[0].arg == "reverse" and isinstance(n.keywords[0].value, ast.Constant) and n.keywords[0].value.value is True:
            x = self.apt(self.fed(n.args[0], "list:int", "list:str", "set:int", "set:str", "str"))
            return self.via("sorted({0})[::-1]", x[1], x)       # equal ints and equal strings cannot be told apart
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords and not any(isinstance(a, ast.Starred) for a in n.args):
            f, a = n.func.id, n.args
            if f in self.names or f in self.unit.constants:
                raise Refused("a call of a value")
            if f in self.unit.defs:
                if not self.code:
                    raise Refused("a clause that calls a function")
                g = self.unit.defs[f]
                if f not in self.unit.kinds and any(p.annotation is None for p in g.args.args):
                    return self.untyped(g, a)
                params, ret = self.unit.function(f)
                if len(a) != len(params):
                    raise Refused("a call with another number of arguments")
                out = []
                for x, (_, k) in zip(a, params):
                    t, had = self.go(x)
                    if had != k:
                        raise Refused("an argument of another type")
                    out.append(t)
                call = "f_%s(%s)" % (f, ", ".join(self.flat(t, k)[0] if self.unit.rich else t for t, (_, k) in zip(out, params)))
                return (self.hold(call, ret) if self.unit.rich else call), ret
            if f == "abs" and len(a) == 1:
                self.plain(a)
                t, k = self.go(a[0])
                if k == "float":
                    t = self.hold(t, k)
                    return "(%s if %s >= 0.0 else (-1.0 * %s))" % (t, t, t), k
                t = self.asint(t, k)
                return "(%s if %s >= 0 else (0 - %s))" % (t, t, t), "int"
            if f == "len" and len(a) == 1:
                return self.via("len({0})", "int", self.fed(a[0], "str", *LISTS + SETS + TUPLES) if self.ranged(a[0]) else self.of(a[0], "str", *LISTS + SETS + TUPLES))
            if f in ("sum", "any", "all") and len(a) == 1 and isinstance(a[0], (ast.GeneratorExp, ast.ListComp)):
                return self.comprehension(a[0], f)
            if f in ("sum", "min", "max") and len(a) == 1:
                x = self.apt(self.fed(a[0], "list:int", "set:int", "tuple:int:2", "tuple:int:3", "tuple:int:4", *(["list:float"] if f != "sum" else [])))
                return self.via(f + "({0})", element(x[1]), self.ordinary(x))
            if f in ("set", "list") and len(a) == 1:
                x = self.fed(a[0], "str", *LISTS + (SETS if f == "set" else TUPLES))
                if f == "set":
                    x = self.via("list({0})", "list:str", x) if x[1] == "str" else x
                    return self.via("{0}[:]", x[1], x) if x[1] in SETS else self.distinct(self.apt(x))
                x = self.apt(x) if x[1] in TUPLES else x
                return self.via("list({0})", "list:str", x) if x[1] == "str" else self.via("{0}[:]", x[1], x)
            if f == "sorted" and len(a) == 1:
                x = self.apt(self.fed(a[0], "list:int", "list:str", "list:float", "set:int", "set:str", "str"))
                return self.via("sorted({0})", x[1], self.ordinary(x))
            if f == "float" and len(a) == 1:
                if isinstance(a[0], ast.Constant) and a[0].value in ("inf", "-inf"):
                    self.unit.rich = True
                    return self.hold("float('inf')" if a[0].value == "inf" else "(-1.0 * float('inf'))", "float"), "float"
                return self.asfloat(*self.go(a[0])), "float"
            if f == "round" and len(a) == 1:
                x = self.whole(*self.of(a[0], "float"))
                return self.via("round({0})", "int", x)
            if f == "str" and len(a) == 1:
                return self.via("str({0})", "str", self.of(a[0], "int"))
            if f == "ord" and len(a) == 1:
                return self.via("ord({0})", "int", self.of(a[0], "str"))
            if f in ("min", "max") and len(a) >= 2:
                self.plain(a)
                out, k = self.go(a[0])
                for x in a[1:]:
                    t, kx = self.go(x)
                    if k != kx or k not in ("int", "float"):
                        raise Refused("min or max of these")
                    if k == "float":
                        t, out = self.hold(t, k), self.hold(out, k)
                    out = "(%s if %s %s %s else %s)" % (t, t, "<" if f == "min" else ">", out, out)
                return out, k
            if f == "int" and len(a) == 1:
                x = self.go(a[0])
                if x[1] == "float":
                    return self.via("int({0})", "int", self.whole(*x))
                return self.via("int({0})", "int", x) if x[1] == "str" else (self.asint(*x), "int")
            if f == "bool" and len(a) == 1:
                return self.bool(a[0]), "bool"
            if not self.code and f in ("implies",) and len(a) == 2:
                return self.chain("or", [lambda: "(not %s)" % self.bool(a[0]), lambda: self.bool(a[1])]), "bool"
        raise Refused("the form %s" % type(n).__name__)

    def apt(self, x):
        """A set or a tuple as the list that it is kept in."""
        t, k = x
        if k == "str":
            return self.via("list({0})", "list:str", x)
        k = "list:" + element(k)
        if k == "list:bool" or k not in LISTS:
            raise Refused("a set or an order of these")
        return t, k

    def ordinary(self, x):
        """A list of floats without NaN, for what puts them in order."""
        if x[1] == "list:float":
            x = self.flat(*x)
            self.leaves(self.help("ap_ordered", "bool", x)[0])
        return x

    def whole(self, t, k):
        """A float that has an int of 64 bits next to it."""
        t = self.hold(t, k)
        self.leaves("%s > -4e18 and %s < 4e18" % (t, t))
        return t, k

    def filled(self, n):
        """f"...{x}..." without a format."""
        text = None
        for v in n.values:
            if isinstance(v, ast.FormattedValue):
                if v.conversion != -1 or v.format_spec is not None:
                    raise Refused("a format")
                x = self.of(v.value, "int", "str")
                t = x[0] if x[1] == "str" else self.via("str({0})", "str", x)[0]
            else:
                t = self.go(v)[0]
            text = t if text is None else "(%s + %s)" % (self.flat(text, "str")[0], self.flat(t, "str")[0])
        return text or "''", "str"

    def plain(self, nodes):
        """These are printed more than once: a call among them would run more than once."""
        for n in nodes:
            if any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and (x.func.id in self.unit.defs or x.func.id in self.inner) for x in ast.walk(n)):
                raise Refused("a call in a place that is printed twice")


class Lines(list):
    """Lines of a block; `all` gets every one of them, also from inner blocks."""
    def __init__(self, all):
        super().__init__()
        self.all = all

    def append(self, x):
        self.all.append(x)
        super().append(x)


class Fresh:
    """The variables that hold a list which an operation or a comprehension has just made."""
    def __init__(self, body):
        self.body = body

    def __contains__(self, v):
        return any(re.match(r"\s*%s = (?:[oc]_|f_ap_)\w+\(" % re.escape(v), x) for x in self.body.lines)


class Body:
    def __init__(self, unit, f):
        self.unit, self.f, self.fresh = unit, f, 0
        self.guess = {}         # {local that starts as []: the kind tried for it}
        self.counted = {}       # {line of a for loop: its variable}
        params, self.ret = unit.signature(f)
        self.names = {p: ("v_" + p, k) for p, k in params}
        self.params = params
        self.inner = {n.name: None for n in f.body if isinstance(n, ast.FunctionDef)}
        local = stores(f) | {a.arg for a in f.args.args} | targets_inside(f)
        if stores(f) & set(unit.constants):
            raise Refused("a local with the name of a constant")        # before its assignment it has no value, and is not the constant
        if set(self.inner) & local or len(self.inner) != sum(isinstance(n, ast.FunctionDef) for n in f.body):
            raise Refused("a name with two meanings")
        for g in f.body:        # what an inner function reads and does not have itself is a name of this one; every such name has to be plain
            if isinstance(g, ast.FunctionDef):
                own = {a.arg for a in g.args.args} | stores(*g.body)
                free = loads(*g.body) - own
                if free & set(self.inner) or targets_inside(*g.body) & free or targets_inside(*g.body) & own & {a.arg for a in g.args.args}:
                    raise Refused("this inner function")
        for n in ast.walk(f):
            if isinstance(n, ast.FunctionDef) and n in f.body:
                continue
            if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Try, ast.With)) and n is not f:
                raise Refused("the form %s" % type(n).__name__)

    def text(self):
        """Printed, with each local that starts as `[]` tried as a list of every kind."""
        try:
            return self.attempt()
        except Unknown as u:
            why = None
            for k in u.args[1] if len(u.args) > 1 else LISTS:
                self.guess[u.args[0]] = k
                try:
                    return self.text()
                except Refused as e:
                    why = why or e
                finally:
                    self.guess.pop(u.args[0], None)
            raise why

    def attempt(self):
        self.changed, self.shared, self.made = set(), {p for p, _ in self.params}, Fresh(self)
        self.lines = []
        self.inner = dict.fromkeys(self.inner)
        self.names, self.fresh, self.counted = {p: ("v_" + p, k) for p, k in self.params}, 0, {}
        lines, defined = self.block(self.f.body, set(self.names), "    ", None)
        if defined is not None:
            raise Refused("a path without a return")
        head = "def f_%s(%s) -> %s:" % (self.f.name, ", ".join("v_%s: %s" % (p, SAY[k]) for p, k in self.params), SAY[self.ret])
        # every local exists from the start: which path gives it its value is checked here, not by ESBMC
        local = ["    %s: %s = %s" % (t, SAY[k], START[k]) for v, (t, k) in self.names.items() if v not in dict(self.params)]
        return "\n".join([head] + local + lines)

    def expr(self, defined, out, pad):
        return Expr(self.unit, self.names, defined, True, self.new, out, pad, self.inner)

    def changes(self, name):
        """A list is changed in place. In a function that is called from an expression this may only be a list of its own."""
        self.changed.add(name)

    def assign(self, name, text, kind, pad):
        if kind in LISTS + SETS and not (text[0] == "[" or text in self.made):
            self.shared.add(name)       # perhaps another name of a list that existed before
        if name in self.names:
            if self.names[name][1] != kind:
                raise Refused("%s holds values of two kinds" % name)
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
                lines = []
                lines.append(pad + "assert " + Expr(self.unit, self.names, defined, False, self.new, lines, pad).bool(tree))
                out += [x + MARK for x in lines]
            except Refused:
                pass            # it only helps the induction, so one that cannot be printed is left out
        return out

    def value(self, e, n, name=None, want=None):
        """The right-hand side; `[]` gets the kind of what it is given to."""
        if isinstance(n, ast.List) and not n.elts:
            want = want or (self.names[name][1] if name in self.names else self.guess.get(name))
            if want is None and name:
                raise Unknown(name)
            return e.list(n, want)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "set" and not n.args and not n.keywords and "set" not in self.unit.defs and "set" not in self.names:
            want = want or (self.names[name][1] if name in self.names else self.guess.get(name))
            if want is None and name:
                raise Unknown(name, SETS)
            if want not in SETS:
                raise Refused("an empty set of unknown kind")
            return "[]", want
        return e.go(n)

    def new(self, k):
        self.fresh += 1
        tmp = "t%d_%s" % (self.fresh, self.f.name)
        self.names["%" + tmp] = (tmp, k)
        return tmp

    def temporary(self, text, k, out, pad):
        tmp = self.new(k)
        out.append(pad + "%s = %s" % (tmp, text))
        return tmp

    def place(self, e, t):
        """xs[i] as a target: (the list with its kind, the index with its kind)."""
        if not isinstance(t.value, ast.Name) or isinstance(t.slice, ast.Slice):
            raise Refused("an assignment to this place")
        x, k = e.of(t.value, *LISTS)
        self.changes(t.value.id)
        return (x, k), e.number(t.slice)

    def store(self, e, t, v, out, pad):
        x, i = self.place(e, t)
        if v[1] != element(x[1]):
            raise Refused("an element of another kind")
        if x[1] == "list:str":      # ESBMC 9.0.0 keeps the size of the text that was there
            raise Refused("another text in the place of one")
        out.append(pad + e.via("{0}[{1}] = {2}", None, x, i, v)[0])

    def effect(self, e, n, out, pad):
        """xs.append(v) and the like, as a statement."""
        c = n.value
        if not (isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute) and isinstance(c.func.value, ast.Name)) or c.keywords:
            raise Refused("this statement")
        x, k = e.of(c.func.value, *LISTS + SETS)
        self.changes(c.func.value.id)
        f, a = c.func.attr, c.args
        if k in SETS:
            if f not in ("add", "discard", "remove") or len(a) != 1:
                raise Refused("the method %s" % f)
            t = e.flat(*e.of(a[0], element(k)))
            has = e.has(t, (x, k))
            if f != "remove":
                out.append(pad + "if %s%s:" % ("not " if f == "add" else "", has))
                pad += "    "
            out.append(pad + e.via("{0}.%s({1})" % ("append" if f == "add" else "remove"), None, (x, k), t)[0])
            return
        if f == "append" and len(a) == 1:
            t = [e.of(a[0], element(k))]
        elif f == "extend" and len(a) == 1:
            t = [e.of(a[0], k)]
        elif f == "insert" and len(a) == 2 and k != "list:str":     # in a loop ESBMC 9.0.0 misreads it for texts
            t = [e.number(a[0]), e.of(a[1], element(k))]
        elif f == "remove" and len(a) == 1:
            t = [e.of(a[0], element(k))]
        elif f == "pop" and len(a) <= 1:
            t = [e.number(y) for y in a]
        elif f in ("sort", "reverse") and not a and (k != "list:bool" or f == "reverse"):
            t = []
        else:
            raise Refused("the method %s" % f)
        if f in ("sort", "reverse", "pop"):
            out.append(pad + "%s.%s(%s)" % (x, f, ", ".join(y for y, _ in t)))
            return
        out.append(pad + e.via("{0}.%s(%s)" % (f, ", ".join("{%d}" % (i + 1) for i in range(len(t)))), None, (x, k), *t)[0])

    def sequence(self, n, e, defined, pad, out):
        """for x in xs / text / enumerate(xs) / zip(xs, ys) / reversed(xs), by position as Python does it."""
        it, targets = n.iter, [n.target]
        call = it.func.id if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and not it.keywords and it.func.id not in self.unit.defs else None
        first = None
        if call in ("enumerate", "zip"):
            if not (isinstance(n.target, ast.Tuple) and len(n.target.elts) == 2 and len(it.args) == (1 if call == "enumerate" else 2)):
                raise Refused("this form of %s" % call)
            targets, seqs = list(n.target.elts), list(it.args)
            if call == "enumerate":
                first = targets.pop(0)
        else:
            seqs = [it.args[0]] if call == "reversed" and len(it.args) == 1 else [it]
        if not all(isinstance(t, ast.Name) for t in targets + ([first] if first else [])) or len({t.id for t in targets + ([first] if first else [])}) != len(targets) + bool(first):
            raise Refused("this loop target")
        held = []
        for q in seqs:
            t, k = e.row(q)
            held.append((self.temporary(t + ("[::-1]" if call == "reversed" else ""), k, out, pad), k))
        c = self.temporary("0", "int", out, pad)
        self.counted[n.lineno] = None
        out += self.invariant(n.lineno, defined, pad)
        out.append(pad + "while %s:" % " and ".join("(%s < len(%s))" % (c, t) for t, _ in held))
        for v, (t, k) in zip(targets, held):
            out.append(self.assign(v.id, "%s[%s]" % (t, c), "str" if k == "str" else element(k), pad + "    "))
        if first:
            out.append(self.assign(first.id, c, "int", pad + "    "))
        out.append(pad + "    %s = (%s + 1)" % (c, c))
        inner, d = self.block(n.body, defined | {t.id for t in targets} | ({first.id} if first else set()), pad + "    ", n.lineno)
        out += inner
        if d is not None:
            out += self.invariant(n.lineno, defined, pad + "    ")

    def block(self, body, defined, pad, loop):
        """(lines, names that surely have a value afterwards, or None when the end is not reached)."""
        out = Lines(self.lines)
        for n in body:
            if defined is None:
                break           # nothing after a return is ever run
            e = self.expr(defined, out, pad)
            if isinstance(n, ast.FunctionDef):
                self.inner[n.name] = n
                continue
            if isinstance(n, ast.Pass) or isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant):
                continue
            if isinstance(n, ast.Expr):
                self.effect(e, n, out, pad)
                continue
            if isinstance(n, (ast.Assign, ast.AnnAssign)):
                targets = n.targets if isinstance(n, ast.Assign) else [n.target]
                if len(targets) == 1 and isinstance(targets[0], ast.Subscript) and isinstance(n, ast.Assign):
                    v, k = e.go(n.value)
                    v = self.temporary(v, k, out, pad)      # the value first, as Python does
                    self.store(e, targets[0], (v, k), out, pad)
                    continue
                v = n.value
                if len(targets) == 1 and isinstance(targets[0], ast.Name) and isinstance(v, ast.Call) and isinstance(v.func, ast.Attribute) \
                        and v.func.attr == "pop" and isinstance(v.func.value, ast.Name) and not v.keywords and len(v.args) <= 1:
                    x, k = e.of(v.func.value, *LISTS)
                    self.changes(v.func.value.id)
                    out.append(self.assign(targets[0].id, e.via("{0}.pop(%s)" % "".join("{1}" for y in v.args), element(k), (x, k), *[e.number(y) for y in v.args])[0], element(k), pad))
                    defined = defined | {targets[0].id}
                    continue
                if len(targets) == 1 and isinstance(targets[0], ast.Tuple) and v is not None and not isinstance(v, ast.Tuple) and all(isinstance(t, ast.Name) for t in targets[0].elts):
                    x, k = e.of(v, *TUPLES)
                    if int(k.split(":")[2]) != len(targets[0].elts):
                        raise Refused("a tuple of another length")
                    x = self.temporary(x, k, out, pad)
                    for i, t in enumerate(targets[0].elts):
                        out.append(self.assign(t.id, e.via("{0}[%d]" % i, element(k), (x, k))[0], element(k), pad))
                        defined = defined | {t.id}
                    continue
                if n.value is None or not all(isinstance(t, ast.Name) for t in targets):
                    pairs = self.tuple(n, targets)
                    held = []
                    for t, v in pairs:          # all values first, as Python does
                        text, k = self.value(e, v, t.id if isinstance(t, ast.Name) else None)
                        held.append((t, self.temporary(text, k, out, pad), k))
                    for t, tmp, k in held:
                        if isinstance(t, ast.Subscript):
                            self.store(self.expr(defined, out, pad), t, (tmp, k), out, pad)
                            continue
                        out.append(self.assign(t.id, tmp, k, pad))
                        defined = defined | {t.id}
                    continue
                text, k = self.value(e, n.value, targets[0].id, kind_of(n.annotation) if isinstance(n, ast.AnnAssign) else None)
                if isinstance(n, ast.AnnAssign) and kind_of(n.annotation) != k:
                    raise Refused("a local with another type than its note")
                for t in targets:
                    out.append(self.assign(t.id, text if t is targets[0] else self.names[targets[0].id][0], k, pad))
                    defined = defined | {t.id}
            elif isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Subscript):
                e.plain([n.target.slice])
                v = e.go(ast.copy_location(ast.BinOp(n.target, n.op, n.value), n))
                self.store(e, n.target, v, out, pad)
            elif isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name) and e.go(n.target)[1] in LISTS + SETS:
                x, k = e.go(n.target)
                if not isinstance(n.op, ast.Add) or k in SETS:
                    raise Refused("this operation on a list")
                self.changes(n.target.id)
                out.append(pad + e.via("{0}.extend({1})", None, (x, k), e.of(n.value, k))[0])       # it changes the list itself
            elif isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name):
                v = ast.copy_location(ast.BinOp(ast.Name(n.target.id, ast.Load()), n.op, n.value), n)
                text, k = e.go(v)
                out.append(self.assign(n.target.id, text, k, pad))
            elif isinstance(n, ast.Return):
                if n.value is None:
                    raise Refused("a return without a value")
                text, k = self.value(e, n.value, None, self.ret)
                if k != self.ret:
                    raise Refused("a result of another type than declared")
                out.append(pad + "return " + text)
                defined = None
            elif isinstance(n, ast.Raise):
                out += [pad + "__ESBMC_assume(False)", pad + "return " + EMPTY[self.ret]]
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
                test, before = e.apart(e.bool, n.test)
                inner, d = self.block(n.body, defined, pad + "    ", n.lineno)
                if before:
                    out += [pad + "while True:"] + before + [pad + "    if not %s:" % test, pad + "        break"] + inner
                else:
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
            elif isinstance(n, ast.For) and not n.orelse:
                self.sequence(n, e, defined, pad, out)
            else:
                raise Refused("the form %s" % type(n).__name__)
        return out, defined

    @staticmethod
    def tuple(n, targets):
        t = targets[0]
        if isinstance(n, ast.Assign) and len(targets) == 1 and isinstance(t, ast.Tuple) and isinstance(n.value, ast.Tuple) \
                and len(t.elts) == len(n.value.elts) and all(isinstance(x, (ast.Name, ast.Subscript)) for x in t.elts):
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


def unknown(p, k, size):
    """Lines that make ap_<p> any value of its kind inside the limits. Its parts have names of their own, to be read in a trace."""
    def number(v):
        return ["%s: int = nondet_int()" % v, "__ESBMC_assume(%s >= %d and %s <= %d)" % (v, size.low, v, size.high)]

    def text(v, most):
        out = ["%s: str = nondet_str()" % v, "%s_n: int = len(%s)" % (v, v), "__ESBMC_assume(%s_n <= %d)" % (v, most)]
        for i in range(most):
            # a value of its own that is held equal: ESBMC leaves an assignment from ord out of its traces
            out += ["%s_%d: int = nondet_int()" % (v, i), "if %s_n > %d:" % (v, i), "    __ESBMC_assume(%s_%d == ord(%s[%d]))" % (v, i, v, i)]
        return out
    def real(v):
        far = FAR if size.high == HIGH else float(size.high)
        return ["%s: float = nondet_float()" % v, "__ESBMC_assume(%s >= -%r and %s <= %r)" % (v, far, v, far)]
    v = "ap_" + p
    if k in TUPLES:
        each = ["%s_%d" % (v, i) for i in range(int(k.split(":")[2]))]
        one = {"int": number, "float": real, "str": lambda e: text(e, size.word), "bool": lambda e: ["%s: bool = nondet_bool()" % e]}[element(k)]
        return [l for e in each for l in one(e)] + ["%s: %s = []" % (v, SAY[k])] + ["%s.append(%s)" % (v, e) for e in each]
    if k == "int":
        return number(v)
    if k == "float":
        return real(v)
    if k == "bool":
        return ["%s: bool = nondet_bool()" % v]
    if k == "str":
        return text(v, size.length)
    most = size.words if k == "list:str" else size.length
    out = ["%s_n: int = nondet_int()" % v, "__ESBMC_assume(%s_n >= 0 and %s_n <= %d)" % (v, v, most)]
    for i in range(most):
        e = "%s_%d" % (v, i)
        out += number(e) if k == "list:int" else real(e) if k == "list:float" else text(e, size.word) if k == "list:str" else ["%s: bool = nondet_bool()" % e]
    out += ["%s: %s = []" % (v, SAY[k])]
    for i in range(most):
        out += ["if %s_n > %d:" % (v, i), "    %s.append(%s_%d)" % (v, v, i)]
    return out


def read(p, k, said):
    """The value of ap_<p> in a failing trace; a part that is not mentioned plays no role."""
    def number(v, missing=0):
        m = re.findall(r"^\s*%s = (-?\d+)" % re.escape(v), said, re.M)
        return int(m[-1]) if m else missing

    def flag(v):
        m = re.findall(r"^\s*%s = (\w+)" % re.escape(v), said, re.M)
        return bool(m) and m[-1] in ("TRUE", "True", "true", "1")

    def text(v):
        return "".join(chr(number("%s_%d" % (v, i), 97) % 128) for i in range(max(0, min(number(v + "_n"), FULL.length))))

    def real(v):
        m = re.findall(r"^\s*%s = \S+ \(([01 ]{71})\)" % re.escape(v), said, re.M)
        return struct.unpack(">d", int(m[-1].replace(" ", ""), 2).to_bytes(8, "big"))[0] if m else 0.0
    v, one = "ap_" + p, {"int": number, "bool": flag, "str": text, "float": real}
    if k in one:
        return one[k](v)
    if k in TUPLES:
        return tuple(one[element(k)]("%s_%d" % (v, i)) for i in range(int(k.split(":")[2])))
    return [one[element(k)]("%s_%d" % (v, i)) for i in range(max(0, min(number(v + "_n"), FULL.length)))]


def limits(kinds, size):
    out, inside = [], {k.split(":")[1] if ":" in k else k for k in kinds}
    if "int" in inside:
        out.append("integer arguments from %d up to %d" % (size.low, size.high))
    if "float" in inside:
        far = FAR if size.high == HIGH else float(size.high)
        out.append("floating-point arguments from %r up to %r" % (-far, far))
    if set(kinds) & {"list:int", "list:bool", "list:float"}:
        out.append("lists of up to %d elements" % size.length)
    if any(k.startswith("tuple:str") for k in kinds):
        out.append("tuples of texts of up to %d plain ASCII characters each" % size.word)
    if "str" in kinds:
        out.append("texts of up to %d plain ASCII characters" % size.length)
    if "list:str" in kinds:
        out.append("lists of up to %d texts of up to %d plain ASCII characters each" % (size.words, size.word))
    return "; ".join(out)


class Old(ast.NodeTransformer):
    """old(p) is a parameter as it was before the call, kept under a name of its own."""
    def visit_Call(self, n):
        if isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1:
            return self.Before().visit(n.args[0])
        return self.generic_visit(n)

    class Before(ast.NodeTransformer):
        def visit_Name(self, n):
            return ast.Name("old " + n.id, n.ctx)


class Program:
    def __init__(self, text, func, spec, invariants=True):
        from .. import universal
        if "." in func or not spec or any(v for k, v in spec.items() if k not in ("requires", "ensures")):
            raise Refused("a method, or a contract with other clauses")
        if not spec.get("ensures"):
            raise Refused("no ensures clause")
        try:
            self.reduced = universal.gate_python(text, func)
        except (universal.Refused, SyntaxError, ValueError, RecursionError) as e:
            raise Refused(str(e))
        self.func, self.unit = func, Unit(text, self.reduced, invariants)
        self.params, self.ret = self.unit.function(func, called=False)
        if not self.params:
            raise Refused("no parameters")
        self.kinds = [k for _, k in self.params]
        if (set(self.kinds) | {self.ret}) & set(SETS):
            raise Refused("a set as an argument or a result")
        names = {p: ("ap_" + p, k) for p, k in self.params}
        trees = [clause(c) for c in spec.get("requires", [])]
        if "result" in names or any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "old" for t in trees for x in ast.walk(t)):
            raise Refused("a name that has a meaning in clauses")
        self.own = []           # variables for parts of clauses
        self.asked = [self.printed(t, names) for t in trees]
        after = dict(names, result=("ap_result", self.ret), **{"old " + p: ("ap0_" + p, k) for p, k in self.params})
        self.ensured = [Old().visit(clause(c)) for c in spec["ensures"]]
        self.promised = [self.printed(t, after) for t in self.ensured]
        self.whole = not self.unit.rich and confined(trees, [p for p, k in self.params if k == "int"])

    def printed(self, tree, names):
        """(lines that run before, the text) of a clause."""
        def new(k):
            self.own.append("q%d: %s = %s" % (len(self.own), SAY[k], START[k]))
            return "q%d" % (len(self.own) - 1)
        lines = []
        return lines, Expr(self.unit, names, None, False, new, lines).bool(tree)

    def body(self, inputs):
        lines = ["def %s%s" % (name, head) for head, name in self.unit.ops.items()] + self.unit.made + list(self.unit.done.values()) + [""] + self.own + inputs
        for p, k in self.params:        # a list may be changed by the call, so its old elements are copied
            lines.append("ap0_%s: %s = ap_%s%s" % (p, SAY[k], p, "[:]" if k in LISTS + TUPLES else ""))
        return lines

    def call(self):
        return "ap_result: %s = f_%s(%s)" % (SAY[self.ret], self.func, ", ".join("ap_" + p for p, _ in self.params))

    def text(self, size=FULL):
        lines = self.body([l for p, k in self.params for l in unknown(p, k, size)])
        for before, t in self.asked:        # in order: a later one is read only where the earlier hold
            lines += before + ["__ESBMC_assume(%s)" % t]
        lines.append(self.call())
        for before, t in self.promised:
            lines += before + ["assert %s" % t]
        return "\n".join(lines) + "\n"

    def sample(self, values, result, truths):
        """A program whose last line fails exactly when ESBMC computes `result` for these values, and every clause is as true as in Python."""
        def same(v, k, x):
            return "(len(%s) == 0)" % v if x == [] else "(%s == %r)" % (v, x)
        lines = self.body(["ap_%s: %s = %r" % (p, SAY[k], list(v) if k in TUPLES else v) for (p, k), v in zip(self.params, values)]) + [self.call()]
        agree = [([], same("ap_result", self.ret, result))] + [(before, "(%s)" % t if b else "(not %s)" % t) for (before, t), b in zip(self.promised, truths) if b is not None]
        lines += ["ap_same: bool = True"] + [x for before, a in agree for x in before + ["if not %s:" % a, "    ap_same = False"]]
        return "\n".join(lines + ["assert not ap_same"]) + "\n"


RUNNER = '''
import json, signal, sys
job = json.load(sys.stdin)
space = {}
exec(compile(job["code"], "<unit>", "exec"), space)
f = space[job["func"]]
clauses = [compile(c, "<clause>", "eval") for c in job["clauses"]]
def late(*_):
    raise TimeoutError
signal.signal(signal.SIGALRM, late)
out = []
for values in job["samples"]:
    try:
        signal.setitimer(signal.ITIMER_REAL, 0.5)
        values = [tuple(v) if t else v for v, t in zip(values, job["tuples"])]
        args = [v[:] if type(v) is list else v for v in values]
        result = f(*args)
        env = dict(zip(job["params"], args), result=result, implies=lambda a, b: not a or b, **{"old_ap_" + p: v for p, v in zip(job["params"], values)})
        truths = []
        for c in clauses:
            try:
                truths.append(bool(eval(c, dict(env))))
            except Exception:
                truths.append(None)
        out.append([values, result, truths])
    except Exception:
        out.append(None)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
print("@@" + json.dumps(out))
'''


class Spelled(ast.NodeTransformer):
    def visit_Name(self, n):
        return ast.Name(n.id.replace("old ", "old_ap_"), n.ctx)


def really(prog, text):
    """[[inputs, result, truth of each clause]] from the real function, for inputs of all sizes inside the limits."""
    R = random.Random(len(text) * 1000003 + sum(map(ord, text)))
    letters = "aabbcAB01 _-.,(x9\n"
    consts = [n.value for n in ast.walk(ast.parse(prog.reduced)) if isinstance(n, ast.Constant)]
    letters += "".join(c for c in consts if type(c) is str and len(c) <= 40 and set(c) <= ALPHABET) * 2
    near = [-3, -1, 0, 1, 1, 2, 2, 3, 4, 5, 7, 10, 12] + [c + d for c in consts if type(c) is int and abs(c) < 10 ** 6 for d in (-1, 0, 1)]

    def make(k, size):
        if k == "int":
            return R.choice(near)
        if k == "bool":
            return R.random() < 0.5
        if k == "float":
            return R.choice([0.0, 0.5, -0.5, 1.5, 2.5, 0.1, 0.2, 0.3, 1.0, 2.0, -1.0, 3.25, 100.0, 1e-05] + [float(c) for c in consts if type(c) in (int, float) and abs(c) < FAR])
        if k in TUPLES:
            return [make(element(k), R.randint(0, FULL.word)) for _ in range(int(k.split(":")[2]))]
        if k == "str":
            return "".join(R.choice(letters) for _ in range(size))
        if k == "list:str":
            return ["".join(R.choice(letters) for _ in range(R.randint(0, FULL.word))) for _ in range(min(size, FULL.words))]
        return [make(element(k), 0) for _ in range(size)]
    samples = [[make(k, n % (FULL.length + 1) if i < 10 else R.randint(0, FULL.length)) for k in prog.kinds] for i, n in enumerate(list(range(FULL.length, -1, -1)) * 5)]
    job = {"tuples": [k in TUPLES for k in prog.kinds], "code": prog.reduced, "func": prog.func, "params": [p for p, _ in prog.params], "samples": samples,
           "clauses": [ast.unparse(ast.fix_missing_locations(Spelled().visit(t))) for t in prog.ensured]}
    r = procs.call([sys.executable, "-I", "-c", RUNNER], input=json.dumps(job), capture_output=True, text=True, timeout=20)
    got = [l for l in r.stdout.split("\n") if l.startswith("@@")]
    return [g for g in json.loads(got[-1][2:]) if g] if got else []


def fits(v, k):
    if k == "int":
        return type(v) is int and abs(v) < 2 ** 62
    if k == "bool":
        return type(v) is bool
    if k == "str":
        return type(v) is str and set(v) <= ALPHABET
    if k == "float":
        return type(v) is float and v == v and abs(v) < 1e300
    return type(v) is list and all(fits(x, element(k)) for x in v)


def ask(code, flags, seconds):
    """ESBMC's words on a program; None when the time is over."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "ap_unit.py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(code)
        try:
            r = procs.call([backends.find_tool("esbmc"), path, "--overflow-check"] + flags + (
                           ["--memlimit", "4g"] if sys.platform.startswith("linux") else []),      # macOS refuses the limit
                           capture_output=True, text=True, timeout=max(1, seconds), cwd=d, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return None
        return r.returncode, r.stdout + r.stderr


def violated(said, code):
    """The line of the program whose property fails, or None."""
    m = re.search(r"Violated property:\s*\n\s*file \S*ap_unit\.py line (\d+)", said)
    lines = code.split("\n")
    return lines[int(m[1]) - 1] if m and int(m[1]) <= len(lines) else None


def proved(answer, inductive):
    """A run that covered every round of every loop, or (numbers only) an induction."""
    code, said = answer
    return code == 0 and "VERIFICATION SUCCESSFUL" in said and "VERIFICATION FAILED" not in said and (
        not inductive or bool(re.search("Solution found by the (inductive step|forward condition)", said)))


NEEDED = 3


def agrees(prog, text, seconds):
    """None when ESBMC computes what Python computes on the samples, else why its proof is not used."""
    try:
        runs = really(prog, text)
    except (subprocess.TimeoutExpired, OSError, ValueError):
        runs = []
    runs = [x for x in runs if fits(x[1], prog.ret)]
    chosen, seen = [], set()
    for x in sorted(runs, key=lambda x: (repr(x[1]) in seen or seen.add(repr(x[1])) or False)):       # different results first
        if len(chosen) < 6 and x[0] not in [c[0] for c in chosen]:
            chosen.append(x)
    codes = [prog.sample(*x) for x in chosen]
    with ThreadPoolExecutor(3) as pool:
        said = list(pool.map(lambda c: ask(c, ["--unwind", "40"], seconds), codes))
    good = 0
    for x, code, a in zip(chosen, codes, said):
        if a is None:
            continue
        if "VERIFICATION FAILED" in a[1] and (violated(a[1], code) or "").startswith("assert not ap_same"):
            good += 1
        elif "unwinding assertion" not in a[1]:
            return "ESBMC does not compute what Python computes for the arguments %s, so its proof is not used" % ", ".join(map(repr, x[0]))
    return None if good >= NEEDED else "ESBMC could be compared with Python on %d sample inputs only, so its proof is not used" % good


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
            prog = Program(text, func, spec, invariants)
        except Refused:
            return None
        except (SyntaxError, ValueError, KeyError, AttributeError, TypeError, RecursionError):
            return None
        seconds = 5 if os.environ.get("ANYPROOF_QUICK") else min(int((options or {}).get("timeout") or self.SECONDS), self.SECONDS)
        end, rich = time.time() + seconds, prog.unit.rich
        try:
            if rich:
                with ThreadPoolExecutor(2) as pool:
                    res, less = pool.map(lambda size: self.once(prog, size, seconds, complete=True), (FULL, LESS))
                if res is not WRONG_INVARIANT and res["status"] == "inconclusive":
                    res = less
            else:
                res = self.once(prog, FULL, seconds)
            if res is WRONG_INVARIANT:          # which says nothing about the contract
                return self.check(text, lang, func, spec, options, invariants=False)
            # where 64 bits are too few, small numbers would only hide the ones that matter
            if res["status"] == "inconclusive" and "64 bits" not in res["reason"] and set(prog.kinds) & {"int", "list:int", "float", "list:float"} and end - time.time() > 2:
                again = self.once(prog, FEW, end - time.time(), complete=True)
                if again is not WRONG_INVARIANT and again["status"] != "inconclusive":
                    res = again
            if rich and res["status"] in ("tool_proved", "bounded_no_violation"):
                why = agrees(prog, text, 10)
                if why:
                    return {"status": "inconclusive", "reason": why}
            return res
        except OSError as e:
            return {"status": "inconclusive", "reason": "ESBMC could not run: %s" % e}

    def once(self, prog, size, seconds, complete=False):
        code = prog.text(size)
        answer = ask(code, ["--unwind", str(size.rounds)] if complete else ["--k-induction", "--max-k-step", "30"], seconds)
        if answer is None:
            return {"status": "inconclusive", "reason": "ESBMC did not decide it within %d seconds" % seconds}
        said = answer[1]
        if proved(answer, not complete):
            how = "by running every round of every loop" if complete else "by k-induction"
            if prog.whole and size is FULL:
                return {"status": "tool_proved", "reason": "ESBMC proved the contract %s for every input the requires clauses allow; "
                        "no operation leaves 64 bits. Termination is not claimed" % how}
            limit = limits(prog.kinds, size)
            if not limit:
                return {"status": "tool_proved", "reason": "ESBMC proved the contract %s. Termination is not claimed" % how}
            return {"status": "bounded_no_violation", "within": limit, "reason": "ESBMC proved the contract %s for %s; no operation leaves 64 bits. "
                    "Termination is not claimed" % (how, limit)}
        if "VERIFICATION FAILED" in said and "Violated property" in said:
            what = said.split("Violated property:")[-1].strip().split("\n")
            line = violated(said, code)
            if line and MARK in line:
                return WRONG_INVARIANT
            if line and LEAVES in line:
                return {"status": "inconclusive", "reason": "a number could leave what ESBMC holds exactly as Python does"}
            if "overflow on floating-point" in " ".join(what[:4]):
                return {"status": "inconclusive", "reason": "a floating-point operation could leave the range of a double"}
            if "overflow" in " ".join(what[:4]):
                return {"status": "inconclusive", "reason": "an operation could leave the 64 bits of ESBMC's integers, so its answer would not be about Python's"}
            if "unwinding assertion" in " ".join(what[:4]):
                return {"status": "inconclusive", "reason": "a loop has more rounds than ESBMC was given"}
            if prog.unit.rich:          # the trace leaves out what the solver did not need; for the inputs all of it is wanted
                more = ask(code, ["--unwind", str(size.rounds), "--no-slice"], seconds)
                said = more[1] if more and "Violated property" in more[1] else said
            item = {"status": "potential_counterexample", "what": what[1].strip()[:160] if len(what) > 1 else "a failure", "line": None,
                    "reason": "reported by ESBMC; not replayed by AnyProof", "inputs": {p: read(p, k, said) for p, k in prog.params}}
            return {"status": "potential_counterexample", "failures": [item], "reason": "ESBMC reports an input that breaks the contract"}
        return {"status": "inconclusive", "reason": "ESBMC could not decide it (%s)" % next(
            (l.strip()[:120] for l in reversed(said.split("\n")) if "VERIFICATION" in l or "ERROR" in l), "no answer")}


WRONG_INVARIANT = object()
BACKEND = EsbmcPython()
