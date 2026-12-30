"""Testing a Python function against its contract on generated inputs.

This is the weakest kind of evidence AnyProof gives and is reported as such: the real function
is run on inputs made from its parameter types, the ones that satisfy the requires clauses are
kept, and every clause that can be evaluated is evaluated on what the function did. A broken
clause or an undeclared exception on such an input is a real failure. Passing is not a proof.

Usage: py_test.py FILE FUNCTION SPEC_JSON [N] [SECONDS]; prints one JSON object.
"""
import abc
import ast
import collections.abc
import copy
import dataclasses
import datetime
import enum
import inspect
import json
import os
import random
import re
import signal
import sys
import time
import traceback
import types
import typing


# the names that the gate accepts and takes out of the file (universal.INJECTED), except paths
SUPPLIED = dict({n: getattr(typing, n) for n in (
    "Dict", "List", "Optional", "Tuple", "Set", "FrozenSet", "Any", "Union", "Sequence", "Iterable", "Mapping",
    "Callable", "Iterator", "TypeVar", "Literal", "MutableSequence", "MutableMapping", "AbstractSet", "Collection", "Final")}, dataclass=dataclasses.dataclass, field=dataclasses.field, ABC=abc.ABC, abstractmethod=abc.abstractmethod, date=datetime.date,
    datetime=datetime.datetime, timedelta=datetime.timedelta)
# a parameter of one of these types is given the plain built-in one: a list is a Sequence, a dict is a Mapping
LISTS = (collections.abc.Sequence, collections.abc.MutableSequence, collections.abc.Iterable, collections.abc.Collection)
DICTS = (collections.abc.Mapping, collections.abc.MutableMapping)
SETS = (collections.abc.Set, collections.abc.MutableSet)


def plain(t):
    """The built-in type that stands for an abstract one."""
    if isinstance(t, typing.TypeVar):
        return t.__bound__ or (t.__constraints__ or (int,))[0]
    origin, args = typing.get_origin(t), typing.get_args(t)
    base = origin or t
    for kinds, built in ((LISTS, list), (DICTS, dict), (SETS, set)):
        if any(base is k for k in kinds):
            return built[args] if args else built
    return t


def too_large(e):
    """The run asked for more memory than there is, such as "*" * 2**63: that says something about the size of the
    generated number and hardly anything about the function. Counted and named, but not reported as its failure."""
    return isinstance(e, MemoryError) or isinstance(e, OverflowError) and any(
        w in str(e) for w in ("index-sized", "too long", "too many", "Python int too large to convert to C"))


def _tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


NAMES = {"implies": lambda a, b: (not a) or b, "tdiv": _tdiv, "rem": lambda a, b: a - b * _tdiv(a, b),
         "separate": lambda *xs: len({id(x) for x in xs}) == len(xs)}
ALPHABET = "ab0 9A-z.,:x1"
EXTRA = 1200        # inputs of the second round, if its time allows


class NoGenerator(Exception):
    pass


TEXTS = []         # str constants of the code under test: a branch on one is hardly ever met by chance
SETS = []        # sets of characters that a requires clause names: c in "abc"
LENGTHS = []     # numbers that a requires clause compares a length with


def make(t, rng, pool, depth=0):
    """A value of the annotated type. Small values are much more likely than large ones."""
    t = plain(t)
    origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is typing.Literal:
        return rng.choice(args)
    if t is bool:
        return rng.random() < 0.5
    if t is int:
        r = rng.random()
        if r < 0.45:
            return rng.randint(-4, 6)
        if r < 0.75 and pool:
            return rng.choice(pool) + rng.choice((-1, 0, 0, 1))
        if r < 0.93:
            return rng.randint(-100, 100)
        return rng.choice((-1, 1)) * rng.choice((2 ** 31 - 1, 2 ** 31, 2 ** 63, 10 ** 6, 12345))
    if t is float:
        return rng.choice((0.0, 1.0, -1.0, 0.5, 2.5, -3.25, 1e9, 1e-9, float(rng.randint(-50, 50)), rng.uniform(-10, 10)))
    if t is str:
        if SETS and rng.random() < 0.5:         # characters and lengths that the contract itself names
            some = rng.choice(SETS)
            return "".join(rng.choice(some) for _ in range(
                rng.choice(LENGTHS) if LENGTHS and rng.random() < 0.7 else rng.choice((0, 1, 2, 3, 5, 9))))
        if TEXTS and rng.random() < 0.25:
            word = rng.choice(TEXTS)
            r = rng.random()
            if r < 0.6:
                return word
            other = rng.choice(TEXTS) if r < 0.8 else rng.choice(ALPHABET)
            return word + other if rng.random() < 0.5 else other + word
        return "".join(rng.choice(ALPHABET) for _ in range(
            rng.choice((0, 1, 1, 2, 3, 4, 6, 9)) if rng.random() < 0.95 else rng.randint(10, 40)))
    if t is type(None):
        return None
    if t is datetime.date:
        return datetime.date(rng.choice((1999, 2000, 2023, 2024, 2024, 2100)), rng.choice((1, 2, 2, 6, 12)), rng.choice((1, 15, 28, 28)))
    if t is datetime.datetime:
        return datetime.datetime.combine(make(datetime.date, rng, pool), datetime.time(rng.choice((0, 9, 23)), rng.choice((0, 30, 59)), rng.choice((0, 59))))
    if t is datetime.timedelta:
        return datetime.timedelta(days=rng.randint(-40, 400), seconds=rng.choice((0, 0, 1, 3600, 86399)))
    if isinstance(t, type) and issubclass(t, enum.Enum) and len(t):
        return rng.choice(list(t))
    if typing.is_typeddict(t) and depth < 4:
        hints = typing.get_type_hints(t)
        return {k: make(h, rng, pool, depth + 1) for k, h in hints.items() if k in t.__required_keys__ or rng.random() < 0.5}
    if isinstance(t, type) and issubclass(t, tuple) and hasattr(t, "_fields") and t.__module__ == "anyproof_unit" and depth < 4:
        hints = typing.get_type_hints(t)
        return t(*[make(hints[f], rng, pool, depth + 1) for f in t._fields])
    if isinstance(t, type) and t.__module__ == "anyproof_unit" and depth < 4:
        return build(t, rng, pool, depth)
    if origin in (list, set, frozenset) or t in (list, set):
        inner = args[0] if args else int
        n = rng.choice((0, 1, 1, 2, 3, 4, 5, 7)) if depth or rng.random() < 0.93 else rng.randint(8, 40)
        items = [make(inner, rng, pool, depth + 1) for _ in range(n)]
        if origin is list or t is list:
            r = rng.random()
            try:
                if r < 0.3:                # many contracts ask for a sorted list
                    items = sorted(items)
                elif r < 0.4:
                    items = sorted(set(items))
                elif r < 0.45 and items:
                    items = [items[0]] * len(items)
            except TypeError:
                pass
            return items
        try:
            return set(items) if origin is set or t is set else frozenset(items)
        except TypeError:
            raise NoGenerator("a set of values that cannot be in a set")
    if origin is dict or t is dict:
        k, v = args if len(args) == 2 else (str, int)
        return {make(k, rng, pool, depth + 1): make(v, rng, pool, depth + 1) for _ in range(rng.choice((0, 1, 2, 3, 4)))}
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return tuple(make(args[0], rng, pool, depth + 1) for _ in range(rng.choice((0, 1, 2, 3))))
        return tuple(make(a, rng, pool, depth + 1) for a in args)
    if origin is typing.Union or (hasattr(types, "UnionType") and isinstance(t, types.UnionType)):
        return make(rng.choice(args), rng, pool, depth + 1)
    raise NoGenerator("no generator for the type %s" % getattr(t, "__name__", t))


def build(t, rng, pool, depth):
    """An object of a class of the file, made by its own constructor from values of the declared types."""
    init = t.__init__
    if not isinstance(init, types.FunctionType):
        return t()
    code, hints = init.__code__, typing.get_type_hints(t if dataclasses.is_dataclass(t) else init)
    names = code.co_varnames[1:code.co_argcount + code.co_kwonlyargcount]
    # what may be left out, and has no type a value can be made of, is left out
    free = {n for n, p in inspect.signature(t).parameters.items() if p.default is not p.empty and p.kind is not p.POSITIONAL_ONLY}
    if any(n not in hints and n not in free for n in names):
        raise NoGenerator("no generator for the class %s: its constructor does not declare all types" % t.__name__)
    for _ in range(20):
        given = {}
        for n in names:
            try:
                if n in hints:
                    given[n] = make(hints[n], rng, pool, depth + 1)
            except NoGenerator:
                if n not in free:
                    raise
        try:
            return t(**given)
        except (ValueError, TypeError, AssertionError, ArithmeticError, LookupError):
            continue            # the constructor does not accept these values: there is no such object
    raise NoGenerator("the constructor of %s accepted none of the generated values" % t.__name__)


def nudge(v, t, rng, pool):
    """A value of the same type that differs a little from `v`."""
    t = plain(t)
    args = typing.get_args(t)
    if rng.random() < 0.08:
        return make(t, rng, pool)
    if type(v) is int:
        return v + rng.choice((-10, -1, 1, 10)) if rng.random() < 0.7 else make(int, rng, pool)
    if type(v) is str:
        i = rng.randint(0, len(v))
        piece = (rng.choice(TEXTS) if TEXTS and rng.random() < 0.4 else
                 rng.choice(rng.choice(SETS)) if SETS and rng.random() < 0.7 else rng.choice(ALPHABET))
        return rng.choice((v[:i] + piece + v[i:], v[:i] + piece + v[i + 1:], v[:i] + v[i + 1:]))
    if type(v) is list:
        inner, i, out = args[0] if args else int, rng.randint(0, len(v)), list(v)
        r = rng.random()
        if r < 0.5 and v:
            i = min(i, len(v) - 1)
            out[i] = nudge(v[i], inner, rng, pool)
        elif r < 0.75:
            out.insert(i, make(inner, rng, pool, 1))
        else:
            del out[i:i + 1]
        return out
    if type(v) is dict and v and len(args) == 2:
        out, k = dict(v), rng.choice(list(v))
        r = rng.random()
        if r < 0.5:
            out[k] = nudge(v[k], args[1], rng, pool)
        elif r < 0.75:
            out[nudge(k, args[0], rng, pool) if rng.random() < 0.5 else make(args[0], rng, pool, 1)] = make(args[1], rng, pool, 1) if rng.random() < 0.5 else v[k]
        else:
            del out[k]
        return out
    if type(v) is tuple and len(v) == len(args) and Ellipsis not in args:
        i = rng.randrange(len(v)) if v else 0
        return tuple(nudge(x, a, rng, pool) if k == i else x for k, (x, a) in enumerate(zip(v, args)))
    return make(t, rng, pool)


class Search:
    """Inputs for requires clauses that chance hardly ever meets: the input that meets the most of them is changed a
    little, again and again. Whether an input meets the contract is still decided by all clauses, in the main loop."""

    def __init__(self, types_, params, requires, rng, pool):
        self.types, self.params, self.requires, self.rng, self.pool = types_, params, requires, rng, pool
        self.best, self.score, self.since = None, -1, 0

    def rate(self, args):
        scope, n = dict(zip(self.params, args)), 0
        for c in self.requires:
            try:
                n += bool(c(scope))
            except Exception:
                pass
        return n

    def next(self):
        if self.best is None or self.since > 1500:
            new, self.score, self.since = [make(t, self.rng, self.pool) for t in self.types], -1, 0
        else:
            i = self.rng.randrange(len(self.types))
            new = [nudge(v, t, self.rng, self.pool) if k == i else copy.deepcopy(v)
                   for k, (v, t) in enumerate(zip(self.best, self.types))]
        got = self.rate(copy.deepcopy(new))
        self.since = 0 if got > self.score else self.since + 1
        if got >= self.score:
            self.best, self.score = copy.deepcopy(new), got
        return new


class Kept:
    """The second round. Random texts and lists are mostly refused, or end in the same few lines. Here an input that the function
    accepted, or that reached a line for the first time, is changed a little, again and again; the examples of the docstring are
    tried first. How an input is judged does not change."""

    def __init__(self, types_, rng, pool, path, examples):
        self.types, self.rng, self.pool, self.path, self.waiting = types_, rng, pool, path, list(examples)
        self.kept, self.new, self.tool = [], False, None

    def watch(self):
        """Notes lines that run for the first time, where Python can tell (3.12 and later)."""
        m = getattr(sys, "monitoring", None)
        if m is None or m.get_tool(4):
            return

        def line(code, number):
            if code.co_filename == self.path:
                self.new = True
            return m.DISABLE
        m.use_tool_id(4, "anyproof")
        m.register_callback(4, m.events.LINE, line)
        m.set_events(4, m.events.LINE)
        self.tool = m

    def judge(self, args, returned):
        if args is not None and (self.new or returned and (len(self.kept) < 40 or self.rng.random() < 0.05)):
            self.kept.append(args)
            if len(self.kept) > 120:
                del self.kept[self.rng.randrange(80)]
        self.new = False

    def next(self):
        if self.waiting:
            return self.waiting.pop(0)
        if not self.kept or self.rng.random() < 0.05:
            return [make(t, self.rng, self.pool) for t in self.types]
        args = copy.deepcopy(self.rng.choice(self.kept[-30:] if self.rng.random() < 0.4 else self.kept))
        words = [x for x in parts(args) if type(x) in (int, str)]
        for _ in range(self.rng.choice((1, 1, 2, 3))):
            i = self.rng.randrange(len(args))
            t = plain(self.types[i])
            same = [w for w in words if type(w) is t]
            args[i] = self.rng.choice(same) if same and self.rng.random() < 0.1 else nudge(args[i], t, self.rng, self.pool)
        return args


def parts(v):
    if isinstance(v, (list, tuple, set, frozenset)):
        for x in v:
            yield from parts(x)
    elif isinstance(v, dict):
        for k, x in v.items():
            yield from parts(k)
            yield from parts(x)
    else:
        yield v


def told_in(doc, name, hints, params):
    """(inputs of the `>>> name(...)` lines of a docstring, texts it quotes)"""
    out = []
    for line in re.findall(r"^\s*>>> (.*)$", doc, re.M):
        try:
            calls = [n for n in ast.walk(ast.parse(line)) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == name]
            for c in calls:
                given = dict(zip(params, c.args), **{k.arg: k.value for k in c.keywords})
                if set(given) == set(params):
                    out.append([exact(hints[p], json.loads(json.dumps(ast.literal_eval(given[p])))) for p in params])
        except (SyntaxError, ValueError, TypeError, NoGenerator):
            pass
    return out, [a or b for a, b in re.findall(r"\"([^\"\n]{1,60})\"|'([^'\n]{1,60})'", doc)]


class Unknown:
    """The type of a parameter that no value can be made of."""


TOUCHED, LAST = [], [None]


class Outside(Exception):
    """A part of a class that the gate does not accept was touched."""


class Wire:
    """The same as in py_runtime.py: what the function did after touching it is not judged."""

    def __init__(self, why):
        self.why = why

    def _no(self, *_, **__):
        TOUCHED.append(self.why)
        LAST[0] = self.why
        raise Outside(self.why)

    __get__ = __set__ = __delete__ = __call__ = _no


class Slow(BaseException):
    """One input took too long. Not an Exception, so that code under test with `except Exception` does not take it."""


class Limit:
    """At most `seconds` for one input. `late` stays set when the code under test swallowed the interruption: what it did
    then is not what it does by itself, and is not judged."""

    def __init__(self, seconds):
        self.seconds, self.late = seconds, False
        signal.signal(signal.SIGALRM, self.stop)

    def stop(self, *_):
        self.late = True
        raise Slow()

    def __enter__(self):
        self.late = False
        signal.setitimer(signal.ITIMER_REAL, self.seconds, 0.2)

    def __exit__(self, kind, *_):
        while True:
            try:
                signal.setitimer(signal.ITIMER_REAL, 0)
                return False
            except Slow:
                pass


ASKS = {}        # the function that testing.allowed made of requires clauses that call functions of the file


class Clause:
    """One clause as Python code. Inside old(...), a parameter name means its value on entry."""

    def __init__(self, text, params):
        self.text = text
        t = text.strip()
        if "==>" in t:
            a, b = t.split("==>", 1)
            t = "implies((%s), (%s))" % (a, b)
        tree = ast.parse(t, mode="eval")

        class Old(ast.NodeTransformer):
            def visit_Call(self, n):
                if isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1:
                    inner = n.args[0]
                    for x in ast.walk(inner):
                        if isinstance(x, ast.Name) and x.id in params:
                            x.id = "__entry_" + x.id
                    return inner
                return self.generic_visit(n)

        tree = ast.fix_missing_locations(Old().visit(tree))
        for n in ast.walk(tree):
            if isinstance(n, ast.Name) and n.id not in params and not n.id.startswith("__entry_") and n.id not in (
                    "result", "len", "abs", "min", "max", "all", "any", "range", "sum", "ord", "sorted", "set",
                    "list", "tuple", "str", "int", "bool", "float", "True", "False", "None", "enumerate", "zip",
                    "reversed", "isinstance", "dict") and n.id not in NAMES and n.id not in ASKS and n.id not in self.bound(tree):
                raise SyntaxError("uses the name %s" % n.id)
            if isinstance(n, ast.Attribute) and n.attr.startswith("_"):
                raise SyntaxError("uses a private attribute")
        self.code = compile(tree, "<clause>", "eval")

    @staticmethod
    def bound(tree):
        return {x.id for n in ast.walk(tree) if isinstance(n, ast.comprehension)
                for x in ast.walk(n.target) if isinstance(x, ast.Name)}

    def __call__(self, scope):
        # one namespace: a name inside all(... for ...) is looked up in the globals of the eval
        return bool(eval(self.code, dict(NAMES, **ASKS, **copy.deepcopy(scope)) if ASKS and ASKS.keys() & set(self.code.co_names) else dict(NAMES, **scope)))


def show(v):
    if hasattr(type(v), "_fields"):        # a named tuple would be written as a list
        return state(v)
    try:
        json.dumps(v)
        return v
    except (TypeError, ValueError):
        return state(v)


def state(v, depth=0):
    """An object of a class without a written __repr__ as its class and attributes; its address tells nobody anything."""
    if type(v).__repr__ is object.__repr__ and depth < 3 and hasattr(v, "__dict__"):
        return "<%s: %s>" % (type(v).__name__, ", ".join("%s=%s" % (k, state(x, depth + 1)) for k, x in vars(v).items())) if vars(v) else "<%s>" % type(v).__name__
    if type(v) in (list, tuple) and depth < 3:
        inner = ", ".join(state(x, depth + 1) for x in v)
        return "[%s]" % inner if type(v) is list else "(%s%s)" % (inner, "," if len(v) == 1 else "")
    return repr(v)


def exact(hint, value):
    """A value read from JSON as the declared type, or NoGenerator when JSON cannot carry it exactly."""
    origin, inner = typing.get_origin(hint), typing.get_args(hint)
    if hint is bool and type(value) is bool or hint is int and type(value) is int or hint is str and type(value) is str:
        return value
    if hint is float and (type(value) in (int, float) or value in ("nan", "inf", "-inf")):
        return float(value)
    if hint is type(None) and value is None:
        return None
    if origin is list and len(inner) == 1 and type(value) is list:
        return [exact(inner[0], v) for v in value]
    if origin is dict and len(inner) == 2 and inner[0] is str and type(value) is dict:
        return {k: exact(inner[1], v) for k, v in value.items()}
    if origin is tuple and type(value) is list and inner:       # JSON has no tuples: an array where one is declared can only be one
        if len(inner) == 2 and inner[1] is Ellipsis:
            return tuple(exact(inner[0], v) for v in value)
        if len(inner) == len(value):
            return tuple(exact(h, v) for h, v in zip(inner, value))
    if origin is typing.Union or origin is getattr(types, "UnionType", None):
        for h in inner:
            try:
                return exact(h, value)
            except NoGenerator:
                pass
    raise NoGenerator("this input cannot be passed exactly as %s" % (hint,))


def main():
    path, name, spec = sys.argv[1], sys.argv[2], json.loads(sys.argv[3])
    wanted = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    seconds = float(sys.argv[5]) if len(sys.argv) > 5 else 6.0
    given = json.loads(sys.argv[6]) if len(sys.argv) > 6 else None     # these inputs, in place of generated ones
    source = open(path, encoding="utf-8").read()
    module = types.ModuleType("anyproof_unit")
    module.__file__ = path
    sys.modules["anyproof_unit"] = module
    module.__dict__.update(SUPPLIED, _ap_outside=Wire, _ap_unknown=Unknown)
    exec(compile(source, path, "exec"), module.__dict__)
    owner, _, last = name.rpartition(".")
    fn = module.__dict__.get(owner).__dict__.get(last) if owner else module.__dict__.get(name)
    out = {"ran": 0, "tried": 0, "slow": 0, "big": 0, "odd": 0, "unread": [], "failure": None}
    if not isinstance(fn, types.FunctionType) or fn.__code__.co_flags & 0x2A0:
        print(json.dumps(dict(out, skipped="only plain functions and methods are tested")))
        return
    try:
        hints = typing.get_type_hints(fn)
    except Exception as e:
        print(json.dumps(dict(out, skipped="the parameter types cannot be read: %s" % str(e)[:80])))
        return
    code = fn.__code__
    params = list(code.co_varnames[:code.co_argcount + code.co_kwonlyargcount])
    if owner and params:
        hints[params[0]] = module.__dict__[owner]
    # what may be left out, and has no type a value can be made of, is left out; *args and **kwargs stay empty
    free, left = {n for n, p in inspect.signature(fn).parameters.items() if p.default is not p.empty and p.kind is not p.POSITIONAL_ONLY}, []
    for p in [p for p in params if p in free and p in hints] if given is None else []:
        try:
            make(hints[p], random.Random(1), [])
        except NoGenerator:
            left.append(p)
        except Exception:
            pass
    left += [p for p in params if p in free and p not in hints and p in fn.__annotations__]
    if left or code.co_flags & 0x0C:
        out["left"] = left + (["the variable arguments"] if code.co_flags & 0x0C else [])
    whole, params = params, [p for p in params if p not in left]
    count_ = next((k for k, p in enumerate(whole) if p in left), code.co_argcount)      # given by place, the rest by name
    count_ = min(count_, code.co_argcount)
    if any(p not in hints for p in params):
        print(json.dumps(dict(out, skipped="a parameter without a declared type, or *args")))
        return
    tree = ast.parse(source)
    node = next((n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == last), None)
    pool = sorted({n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) is int
                   and abs(n.value) < 10 ** 6})
    prose = {id(n.value) for n in ast.walk(tree) if isinstance(n, ast.Expr)}       # docstrings
    TEXTS.extend(sorted({n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) is str
                         and 0 < len(n.value) <= 60 and id(n) not in prose}))
    ASKS.update({n: module.__dict__[n] for n in spec.get("asks", [])})
    raise_lines = {n.lineno for n in ast.walk(node) if isinstance(n, ast.Raise)} if node else set()

    def read(kind, text):
        try:
            return Clause(text, params)
        except SyntaxError:
            out["unread"].append("%s: %s" % (kind, text))
            return None

    requires = [c for c in (read("requires", t) for t in spec.get("requires", [])) if c]
    for c in requires:          # what the contract asks for is worth trying too
        for n in ast.walk(ast.parse(c.text.replace("==>", "or"), mode="eval")):
            if isinstance(n, ast.Constant) and type(n.value) is str and 0 < len(n.value) <= 60 and n.value not in TEXTS:
                TEXTS.append(n.value)
            if isinstance(n, ast.Compare) and len(n.ops) == 1:
                a, b = n.left, n.comparators[0]
                if isinstance(n.ops[0], ast.In) and isinstance(a, ast.Name) and isinstance(b, ast.Constant) \
                        and type(b.value) is str and b.value and b.value not in SETS:
                    SETS.append(b.value)
                for x, y in ((a, b), (b, a)):
                    if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "len" \
                            and isinstance(y, ast.Constant) and type(y.value) is int and 0 <= y.value <= 200:
                        LENGTHS.append(y.value)
    ensures = [c for c in (read("ensures", t) for t in spec.get("ensures", [])) if c]
    raises = {}
    for key, text in (spec.get("raises") or {}).items():
        c = read("raises " + key.split(":", 1)[-1], text)
        raises[key.split(":", 1)[-1]] = c
    declared = bool(spec.get("raises"))
    guessed = bool(os.environ.get("ANYPROOF_GUESSED"))
    evaluated = set()
    rng = random.Random(20261228)
    end = time.time() + seconds
    each = Limit(seconds if given is not None else min(2.0, seconds / 3))        # for one input
    told = time.time()

    def summary():
        if out["failure"] or not out["ran"]:
            return dict(out)
        # a clause that never once could be evaluated was not tested, and is named as such
        return dict(out, unread=out["unread"] + ["ensures: %s" % c.text for c in ensures if c.text not in evaluated])

    search = Search([hints[p] for p in params], params, requires, rng, pool)
    kept, second, entry, returned = Kept([hints[p] for p in params], random.Random(20261230), pool, path, []), None, None, False
    if given is None and params and (ensures or raises):
        kept.watch()

    def more():
        """Whether another input is run: the first round, then the second."""
        nonlocal second
        if given is not None:
            return out["tried"] < len(given)
        if second is None:
            kept.judge(entry, returned)
            if out["ran"] < wanted and (out["ran"] or out.get("outside", 0) < 2000) and time.time() < end and out["tried"] < wanted * 200:
                return True
            if not out["ran"] or not params or not (ensures or raises) or wanted < 100:
                return False
            told_, texts = told_in(ast.get_docstring(node) or "" if node else "", name, hints, params)
            kept.waiting = told_
            TEXTS.extend(t for t in texts if t not in TEXTS)
            second = (out["ran"] + EXTRA, out["tried"] + EXTRA * 20, time.time() + (1.0 if os.environ.get("ANYPROOF_QUICK") else 2.5))
        else:
            kept.judge(entry, returned)
        return out["ran"] < second[0] and out["tried"] < second[1] and time.time() < second[2]

    while more():
        out["tried"] += 1
        entry, returned = None, False
        try:
            args = ([exact(hints[p], v) for p, v in zip(params, given[out["tried"] - 1])] if given is not None
                    else kept.next() if second
                    # after 1000 tries of which hardly any was accepted, every other input comes from the search
                    else search.next() if requires and params and out["tried"] > 1000 and out["tried"] % 2
                    and (out["ran"] < 20 or search.best) else [make(hints[p], rng, pool) for p in params])
        except NoGenerator as e:
            print(json.dumps(dict(out, skipped=str(e))))
            return
        except Outside:
            print(json.dumps(dict(out, skipped="making the arguments touches %s" % TOUCHED[0])))
            return
        entry = copy.deepcopy(args)
        scope = dict(zip(params, entry))
        try:
            if not all(c(scope) for c in requires):
                continue
        except Exception:
            continue                # a requires clause that cannot be evaluated on this input: not a test
        shown = {p: show(v) for p, v in zip(params, entry)}
        if out["ran"] and time.time() - told > 0.5:
            # what is finished so far, for the case that this input can only be ended by ending the process
            told = time.time()
            print(json.dumps(summary()), flush=True)
        TOUCHED.clear()
        try:
            with each:
                try:
                    result = fn(*args[:count_], **dict(zip(params[count_:], args[count_:])))
                finally:
                    if each.late:
                        raise Slow()
        except Slow:
            out["slow"] += 1
            continue
        except RecursionError:
            out["ran"] += 1
            continue
        except Exception as e:
            if TOUCHED:
                out["outside"] = out.get("outside", 0) + 1
                continue
            kind = type(e).__name__
            # `raises ValueError` also speaks of the classes of the file that extend it
            kind = next((c.__name__ for c in type(e).__mro__ if c.__name__ in raises), kind) if type(e).__module__ == "anyproof_unit" else kind
            if kind not in raises and too_large(e):        # also on an input that a tool proposed
                out["big"] += 1
                continue
            if guessed and kind in ("TypeError", "AttributeError", "KeyError") and kind not in raises:
                out["odd"] += 1     # the types are a guess: this may only mean that the guess is wrong
                continue
            out["ran"] += 1
            line = traceback.extract_tb(e.__traceback__)[-1].lineno
            cond = raises.get(kind)
            if kind in raises:
                try:
                    if cond is None or cond(scope):
                        continue    # raised under its stated condition (or one that could not be read)
                except Exception:
                    continue
                out["failure"] = {"inputs": shown, "outcome": kind, "line": line,
                                  "clause": "raises %s: %s" % (kind, cond.text)}
            elif not declared and line in raise_lines and traceback.extract_tb(e.__traceback__)[-1].name == last:
                continue            # raised on purpose by the function, no raises clause to check it against
            else:
                out["failure"] = {"inputs": shown, "outcome": "%s: %s" % (kind, str(e)[:80]), "line": line}
            break
        if TOUCHED:                 # the function caught it and went on: what it did then is not what it does
            out["outside"] = out.get("outside", 0) + 1
            continue
        returned = True
        scope = dict(zip(params, args))
        scope.update({"__entry_" + p: v for p, v in zip(params, entry)})
        scope["result"] = result
        out["ran"] += 1
        for c in ensures:
            try:
                with each:
                    held = c(scope)
            except Slow:
                continue        # this clause was not evaluated on this input
            except Exception:
                # a clause that cannot be evaluated on this result is not a failure of the function
                continue
            evaluated.add(c.text)
            if not held:
                out["failure"] = {"inputs": shown, "outcome": "returns %s" % json.dumps(show(result))[:200],
                                  "clause": c.text}
                break
        if out["failure"]:
            break
    if out.get("outside") and not out["ran"]:
        print(json.dumps(dict(out, skipped="every generated input reaches %s" % LAST[0])))
        return
    print(json.dumps(summary()))


if __name__ == "__main__":
    main()
