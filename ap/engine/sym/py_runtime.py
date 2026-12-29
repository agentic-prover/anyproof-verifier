"""Operation tracer for Python: run the real function on proxy values.

Usage: python -I py_runtime.py SOURCE FUNCTION KINDS_JSON INPUTS_JSON [--plain]

A proxy carries a concrete value and a reference into the trace. Every
operation on a proxy is recorded as a language-neutral primitive; every
truth test is recorded as a branch with the line it happened on. The meaning
of Python's operators on int and bool is stated here and nowhere else.
"""
import abc
import builtins
import ast
import dataclasses
import importlib.util
import datetime
import json
import math
import os
import pathlib
import re
import sys
import types
import typing

EVENTS, COUNT, WRITTEN = [], [0], [False]


REFUSED = []            # every refusal of this run: the function may catch the exception, but not the fact


class Unsupported(Exception):
    def __init__(self, why=""):
        super().__init__(why)
        REFUSED.append(str(why))


class CallOutside(Exception):
    """A function of the file was called with arguments its requires clause excludes."""


class Wire:
    """Stands in a class for a method or attribute that the gate does not accept. Whatever touches it ends the run as not
    analysed; the function may catch the exception, but REFUSED keeps the fact."""

    def __init__(self, why):
        self.why = why

    def _no(self, *_, **__):
        raise Unsupported(self.why)

    __get__ = __set__ = __delete__ = __call__ = _no


def line():
    f = sys._getframe(1)
    while f and f.f_code.co_filename == __file__:
        f = f.f_back
    return f.f_lineno if f else 0


def ref(v):
    if isinstance(v, (SymInt, SymBool, SymStr, SymFloat)):
        return v.r
    if isinstance(v, dict):
        return v
    if isinstance(v, (bool, int, str, float)):
        return {"c": v}
    raise Unsupported("a value of type %s" % type(v).__name__)


def op(name, *args):
    COUNT[0] += 1
    EVENTS.append(["op", COUNT[0], name, [ref(a) for a in args]])
    return {"t": COUNT[0]}


def conc(v):
    return v.c if isinstance(v, (SymInt, SymBool, SymStr, SymFloat)) else v


def guard(b):
    """A branch the tracer itself takes: recorded like any branch of the function."""
    if isinstance(b, SymBool):
        EVENTS.append(["br", b.r, b.c, line()])
        return b.c
    return b


def both(a, b):
    if isinstance(a, bool) and isinstance(b, bool):
        return a and b
    return SymBool(conc(a) and conc(b), op("and", a, b))


def check(cond, kind):
    """A hidden branch of an operation: the operation fails unless cond holds."""
    if isinstance(cond, SymBool):
        EVENTS.append(["chk", cond.r, cond.c, kind, line()])
    if not conc(cond):
        raise getattr(builtins, kind)()


def wrapv(kind, c, r):
    return {"int": SymInt, "bool": SymBool, "str": SymStr, "float": SymFloat}[kind](c, r)


def of_kind(kind, v):
    want = {"int": int, "bool": bool, "str": str, "float": float}[kind]
    if type(conc(v)) is not want:
        raise Unsupported("a %s stored where the declared type is %s" % (type(conc(v)).__name__, kind))
    return v


def index(i, n):
    """Python's rule for a single index into a sequence of length n."""
    if isinstance(i, slice):
        raise Unsupported("a slice")
    i = as_int(i)
    if i < 0:
        i = i + n
    check(both(i >= 0, i < n), "IndexError")
    return i


def as_int(v):
    if isinstance(v, SymBool):
        return SymInt(int(v.c), op("b2i", v))
    if isinstance(v, SymInt) or (isinstance(v, int)):
        return v
    raise Unsupported("an operand of type %s" % type(v).__name__)


class SymBool:
    __slots__ = ("c", "r")

    def __init__(self, c, r):
        self.c, self.r = bool(c), r

    def __bool__(self):
        EVENTS.append(["br", self.r, self.c, line()])
        return self.c

    def _pin(self):
        EVENTS.append(["pin", self.r, self.c, line()])
        return self.c

    def __index__(self): return int(self._pin())
    def __int__(self): return int(self._pin())
    def __hash__(self): return hash(self._pin())
    def __repr__(self): return repr(self._pin())

    def _logic(self, other, name, f):
        if isinstance(other, (SymBool, bool)):
            return SymBool(f(self.c, conc(other)), op(name, self, other))
        return getattr(as_int(self), "__%s__" % name)(other)

    def __and__(self, o): return self._logic(o, "and", lambda a, b: a and b)
    def __or__(self, o): return self._logic(o, "or", lambda a, b: a or b)
    __rand__, __ror__ = __and__, __or__

    def __eq__(self, o):
        if isinstance(o, (SymBool, bool)):
            return SymBool(self.c == conc(o), op("eq", self, o))
        return as_int(self) == o

    def __ne__(self, o):
        if isinstance(o, (SymBool, bool)):
            return SymBool(self.c != conc(o), op("ne", self, o))
        return as_int(self) != o


def is_float(v):
    return isinstance(v, (SymFloat, float))


def arith(name, f):
    def method(self, other):
        if is_float(other):
            return f(to_float(self), other)
        other = as_int(other)
        return SymInt(f(self.c, conc(other)), op(name, self, other))

    def reflected(self, other):
        if is_float(other):
            return f(other, to_float(self))
        other = as_int(other)
        return SymInt(f(conc(other), self.c), op(name, other, self))
    return method, reflected


def division(name, f):
    def run(a, b):
        ok = SymBool(conc(b) != 0, op("ne", b, 0))
        EVENTS.append(["chk", ok.r, ok.c, "ZeroDivisionError", line()])
        if not ok.c:
            raise ZeroDivisionError()
        return SymInt(f(conc(a), conc(b)), op(name, a, b))

    def method(self, other):
        return f(to_float(self), other) if is_float(other) else run(self, as_int(other))

    def reflected(self, other):
        return f(other, to_float(self)) if is_float(other) else run(as_int(other), self)
    return method, reflected


def concretely(f):
    """An operation with no stated meaning: done on the concrete values, which the path then
    records, so whatever is concluded holds for exactly those values."""
    return lambda *a: f(*[pinned(x) for x in a])


def compare(name, f):
    def method(self, other):
        if is_float(other):
            return fcmp("f_" + name, self, other)
        if not isinstance(other, (SymInt, SymBool, int)):
            if name in ("eq", "ne"):
                return name == "ne"
            raise Unsupported("comparison with %s" % type(other).__name__)
        other = as_int(other)
        return SymBool(f(self.c, conc(other)), op(name, self, other))
    return method


class SymInt:
    __slots__ = ("c", "r")

    def __init__(self, c, r):
        self.c, self.r = c, r

    __add__, __radd__ = arith("add", lambda a, b: a + b)
    __sub__, __rsub__ = arith("sub", lambda a, b: a - b)
    __mul__, __rmul__ = arith("mul", lambda a, b: a * b)
    __floordiv__, __rfloordiv__ = division("fdiv", lambda a, b: a // b)
    __mod__, __rmod__ = division("fmod", lambda a, b: a % b)
    __eq__, __ne__ = compare("eq", lambda a, b: a == b), compare("ne", lambda a, b: a != b)
    __lt__, __le__ = compare("lt", lambda a, b: a < b), compare("le", lambda a, b: a <= b)
    __gt__, __ge__ = compare("gt", lambda a, b: a > b), compare("ge", lambda a, b: a >= b)

    def __neg__(self): return SymInt(-self.c, op("neg", self))
    def __pos__(self): return self
    def __abs__(self): return -self if self < 0 else self

    def __bool__(self):
        b = SymBool(self.c != 0, op("ne", self, 0))
        EVENTS.append(["br", b.r, b.c, line()])
        return b.c

    def __pow__(self, e, mod=None):
        if mod is not None or isinstance(e, (SymInt, SymBool)) or not isinstance(e, int) or not 0 <= e <= 8:
            return pow(self._pin(), pinned(e)) if mod is None else pow(self._pin(), pinned(e), pinned(mod))
        out = 1
        for _ in range(e):
            out = self * out
        return out

    def _pin(self):
        EVENTS.append(["pin", self.r, self.c, line()])
        return self.c

    def __index__(self): return self._pin()
    def __int__(self): return self._pin()
    def __hash__(self): return hash(self._pin())
    def __repr__(self): return repr(self._pin())
    def __str__(self): return str(self._pin())

    def __format__(self, spec): return format(self._pin(), spec)
    def __float__(self): return float(self._pin())
    def __round__(self, n=None): return self if n is None else round(self._pin(), pinned(n))
    def __trunc__(self): return self
    def __floor__(self): return self
    def __ceil__(self): return self
    def __divmod__(self, o): return (self // o, self % o)
    def __rdivmod__(self, o): return (o // self, o % self)
    def __truediv__(self, o): return true_division(self, o)
    def __rtruediv__(self, o): return true_division(o, self)

    __and__ = __rand__ = concretely(lambda a, b: a & b)
    __or__ = __ror__ = concretely(lambda a, b: a | b)
    __xor__ = __rxor__ = concretely(lambda a, b: a ^ b)
    __lshift__, __rlshift__ = concretely(lambda a, b: a << b), concretely(lambda a, b: b << a)
    __rshift__, __rrshift__ = concretely(lambda a, b: a >> b), concretely(lambda a, b: b >> a)
    __invert__ = concretely(lambda a: ~a)
    __rpow__ = concretely(lambda a, b: b ** a)


for _n in ("add", "radd", "sub", "rsub", "mul", "rmul", "floordiv", "rfloordiv", "mod", "rmod", "truediv", "rtruediv",
           "lt", "le", "gt", "ge", "pow", "divmod"):
    setattr(SymBool, "__%s__" % _n, (lambda n: lambda self, o: getattr(as_int(self), n)(o))("__%s__" % _n))
SymBool.__neg__ = lambda self: -as_int(self)
SymBool.__format__ = lambda self, spec: format(self._pin(), spec)
SymBool.__float__ = lambda self: float(self._pin())

BIG = 2 ** 53


def in_range(v):
    return both(v >= -BIG, v <= BIG) if isinstance(v, SymInt) else -BIG <= v <= BIG


def to_float(v):
    """int to float as Python does it. Exact within 2**53, where it is stated symbolically;
    outside, it is done on the concrete value."""
    if is_float(v):
        return v
    if isinstance(v, SymBool):
        v = as_int(v)
    if isinstance(v, SymInt):
        if guard(in_range(v)):
            return SymFloat(float(v.c), op("i2f", v))
        return float(v._pin())
    if isinstance(v, int):
        return float(v)
    raise TypeError()


def true_division(a, b):
    if is_float(a) or is_float(b):
        return float_division(a, b)
    a, b = as_int(a), as_int(b)
    if not isinstance(a, SymInt) and not isinstance(b, SymInt):
        return a / b
    check(b != 0 if isinstance(b, SymInt) else b != 0, "ZeroDivisionError")
    if guard(both(in_range(a), in_range(b))):       # both exact as floats: IEEE division is Python's
        fa = op("i2f", a) if isinstance(a, SymInt) else float(a)
        fb = op("i2f", b) if isinstance(b, SymInt) else float(b)
        return SymFloat(conc(a) / conc(b), op("f_div", fa, fb))
    return pinned(a) / pinned(b)


FCMP = {"f_eq": lambda a, b: a == b, "f_ne": lambda a, b: a != b, "f_lt": lambda a, b: a < b,
        "f_le": lambda a, b: a <= b, "f_gt": lambda a, b: a > b, "f_ge": lambda a, b: a >= b}


def fside(v):
    """An operand of a comparison with a float. Python compares an int and a float exactly,
    so an int beyond 2**53 stays an int and the comparison is then done concretely."""
    if isinstance(v, SymBool):
        v = as_int(v)
    if isinstance(v, SymInt):
        return SymFloat(float(v.c), op("i2f", v)) if guard(in_range(v)) else v._pin()
    if isinstance(v, int) and not isinstance(v, bool) and not -BIG <= v <= BIG:
        return v
    return float(v) if isinstance(v, int) else v


def fcmp(name, a, b):
    a, b = fside(a), fside(b)
    if isinstance(a, int) or isinstance(b, int):
        return FCMP[name](pinned(a), pinned(b))
    if not isinstance(a, SymFloat) and not isinstance(b, SymFloat):
        return FCMP[name](a, b)
    return SymBool(FCMP[name](conc(a), conc(b)), op(name, a, b))


def float_division(a, b):
    a, b = to_float(a), to_float(b)
    check(fcmp("f_ne", b, 0.0), "ZeroDivisionError")
    if not isinstance(a, SymFloat) and not isinstance(b, SymFloat):
        return a / b
    return SymFloat(conc(a) / conc(b), op("f_div", a, b))


def number(v):
    return isinstance(v, (SymFloat, SymInt, SymBool, float, int))


def farith(name, f):
    def run(a, b):
        a, b = to_float(a), to_float(b)
        if not isinstance(a, SymFloat) and not isinstance(b, SymFloat):
            return f(a, b)
        return SymFloat(f(conc(a), conc(b)), op(name, a, b))
    return (lambda self, o: run(self, o) if number(o) else NotImplemented,
            lambda self, o: run(o, self) if number(o) else NotImplemented)


def fcompare(name):
    def method(self, o):
        if not number(o):
            if name in ("f_eq", "f_ne"):
                return name == "f_ne"
            return NotImplemented
        return fcmp(name, self, o)
    return method


def f2i(v, mode):
    """int(x) (towards zero) or round(x) (to nearest, ties to even) of a float."""
    f = {"rtz": int, "rne": round}[mode]
    if not isinstance(v, SymFloat):
        return f(v)
    check(SymBool(v.c == v.c, op("not", op("f_nan", v))), "ValueError")
    check(SymBool(not math.isinf(v.c), op("not", op("f_inf", v))), "OverflowError")
    lim = float(2 ** 62)
    if guard(both(fcmp("f_gt", v, -lim), fcmp("f_lt", v, lim))):
        return SymInt(f(v.c), op("f2i_" + mode, v))
    return f(v._pin())


class SymFloat:
    """A float (IEEE double, round to nearest even). What is not stated here is done on the
    concrete value after pinning it."""
    __slots__ = ("c", "r")

    def __init__(self, c, r):
        self.c, self.r = c, r

    __add__, __radd__ = farith("f_add", lambda a, b: a + b)
    __sub__, __rsub__ = farith("f_sub", lambda a, b: a - b)
    __mul__, __rmul__ = farith("f_mul", lambda a, b: a * b)
    __eq__, __ne__ = fcompare("f_eq"), fcompare("f_ne")
    __lt__, __le__, __gt__, __ge__ = fcompare("f_lt"), fcompare("f_le"), fcompare("f_gt"), fcompare("f_ge")

    def __truediv__(self, o): return float_division(self, o) if number(o) else NotImplemented
    def __rtruediv__(self, o): return float_division(o, self) if number(o) else NotImplemented
    def __neg__(self): return SymFloat(-self.c, op("f_neg", self))
    def __pos__(self): return self
    def __abs__(self): return SymFloat(abs(self.c), op("f_abs", self))
    def __bool__(self): return guard(fcmp("f_ne", self, 0.0))

    def _pin(self):
        EVENTS.append(["pin", self.r, self.c, line()])
        return self.c

    def __float__(self): return self._pin()
    def __int__(self): return int(self._pin())
    def __trunc__(self): return f2i(self, "rtz")
    def __round__(self, n=None): return f2i(self, "rne") if n is None else round(self._pin(), pinned(n))
    def __hash__(self): return hash(self._pin())
    def __repr__(self): return repr(self._pin())
    def __str__(self): return str(self._pin())
    def __format__(self, spec): return format(self._pin(), spec)

    __floordiv__, __rfloordiv__ = concretely(lambda a, b: a // b), concretely(lambda a, b: b // a)
    __mod__, __rmod__ = concretely(lambda a, b: a % b), concretely(lambda a, b: b % a)
    __pow__, __rpow__ = concretely(lambda a, b: a ** b), concretely(lambda a, b: b ** a)
    __divmod__ = concretely(divmod)
    __floor__, __ceil__ = concretely(math.floor), concretely(math.ceil)


def slice_bound(v, n, default):
    """One bound of a slice of a sequence of length n, as an index in 0..n."""
    if v is None:
        return default
    if v < 0:
        v = v + n
        if v < 0:
            return 0
    if v > n:
        return n
    return v


class SymStr:
    """A str. What is not stated here is done on the concrete value after pinning it."""
    __slots__ = ("c", "r")

    def __init__(self, c, r):
        self.c, self.r = c, r

    def _pin(self):
        EVENTS.append(["pin", self.r, self.c, line()])
        return self.c

    def size(self): return SymInt(len(self.c), op("slen", self))

    def __eq__(self, o):
        return SymBool(self.c == conc(o), op("eq", self, o)) if isinstance(o, (SymStr, str)) else False

    def __ne__(self, o):
        return SymBool(self.c != conc(o), op("ne", self, o)) if isinstance(o, (SymStr, str)) else True

    def _order(self, o, name, f, swap=False):
        if not isinstance(o, (SymStr, str)):
            raise TypeError()
        return SymBool(f(self.c, conc(o)), op(name, o, self) if swap else op(name, self, o))

    def __lt__(self, o): return self._order(o, "slt", lambda a, b: a < b)
    def __le__(self, o): return self._order(o, "sle", lambda a, b: a <= b)
    def __gt__(self, o): return self._order(o, "slt", lambda a, b: a > b, True)
    def __ge__(self, o): return self._order(o, "sle", lambda a, b: a >= b, True)

    def __add__(self, o):
        if not isinstance(o, (SymStr, str)):
            raise TypeError()
        return SymStr(self.c + conc(o), op("scat", self, o))

    def __radd__(self, o):
        if not isinstance(o, str):
            raise TypeError()
        return SymStr(o + self.c, op("scat", o, self))

    def __getitem__(self, i):
        if isinstance(i, slice):
            plain = lambda v: v is None or type(v) is int or isinstance(v, SymInt)
            if i.step is not None or not (plain(i.start) and plain(i.stop)):
                return self._pin()[i]
            # s[a:b] as Python defines it: a negative bound counts from the end, and both are
            # clamped into 0..len(s). Each comparison is a recorded branch of this run.
            n = self.size()
            lo, hi = slice_bound(i.start, n, 0), slice_bound(i.stop, n, n)
            count = hi - lo
            if count < 0:
                count = 0
            return SymStr(self.c[conc(lo):conc(hi)], op("ssub", self, lo, count))
        i = index(i, self.size())
        return SymStr(self.c[conc(i)], op("sat", self, i))

    def __contains__(self, sub):
        if not isinstance(sub, (SymStr, str)):
            raise TypeError()
        return SymBool(conc(sub) in self.c, op("sin", sub, self))

    def startswith(self, x, *more):
        if more or not isinstance(x, (SymStr, str)):
            return self._pin().startswith(conc(x), *more)
        return SymBool(self.c.startswith(conc(x)), op("spre", x, self))

    def endswith(self, x, *more):
        if more or not isinstance(x, (SymStr, str)):
            return self._pin().endswith(conc(x), *more)
        return SymBool(self.c.endswith(conc(x)), op("ssuf", x, self))

    def __iter__(self):
        i = 0
        while i < self.size():
            yield self[i]
            i += 1

    def __bool__(self): return bool(self.size() != 0)
    def __len__(self): return self.size()._pin()
    def __hash__(self): return hash(self._pin())
    def __str__(self): return self._pin()
    def __repr__(self): return repr(self._pin())
    def __format__(self, spec): return format(self._pin(), spec)
    def __mul__(self, n): return self._pin() * pinned(n)
    def __mod__(self, a): return self._pin() % pinned(a)

    def __getattr__(self, name):
        # A method with no stated meaning: done on the concrete string, with every traced
        # argument pinned too, so the path records exactly which values it holds for.
        found = getattr(self._pin(), name)
        if not callable(found):
            return found
        return lambda *a, **k: found(*[pinned(x) for x in a], **{n: pinned(x) for n, x in k.items()})


PLAIN = (type(None), bool, int, float, complex, str, bytes, list, tuple, dict, set, frozenset, range)


# ---- sets
#
# The order in which Python yields the elements of a set follows from their hashes and from the set's
# history. The hash of a str or bytes changes with every start of Python, and that of a function or of an
# object with its address, so a trace shows only one of the possible orders. Traced code therefore gets
# the two classes below in place of set and frozenset (also for {...} and for what an operator makes):
# reading an order that is not the same in every run is refused. What does not depend on the order
# (len, in, comparisons, operators, sorted/min/max of plain numbers or texts) works as usual.

WATCH = [False]         # True while code of the user runs; the tracer's own look at a set is not a reading


def fixed(x):
    """Does this element have the same hash in every run?"""
    x = conc(x)
    if isinstance(x, float):
        return x == x
    if type(x) is tuple:
        return all(fixed(y) for y in x)
    return isinstance(x, int) and type(x).__module__ == "builtins"


def raw(s):
    """The elements of any set, in this run's order. For the tracer itself."""
    return list((set if isinstance(s, set) else frozenset).__iter__(s))


def loose(*sets):
    """Can the order of what is made from these have been influenced by an element whose hash varies?"""
    return any(getattr(s, "_loose", False) or not all(fixed(x) for x in raw(s))
               for s in sets if isinstance(s, (set, frozenset)))


class Kin(type):
    def __instancecheck__(cls, x):
        return type.__instancecheck__(cls.mro()[2], x)      # a real set is one, too


def ordered(self):
    if WATCH[0] and len(self) > 1 and loose(self):
        raise Unsupported("the result can depend on the order of a set of texts or objects, which is another one "
                          "in every run of Python")


class SetParts:
    """What both classes share. `_loose`: an element whose hash varies was in it once."""

    def __iter__(self):
        ordered(self)
        return iter(raw(self))

    def __repr__(self):
        ordered(self)
        inside = "{%s}" % ", ".join(repr(x) for x in raw(self))
        if isinstance(self, set):
            return inside if len(self) else "set()"
        return "frozenset(%s)" % (inside if len(self) else "")

    __str__ = __repr__

    def __format__(self, spec):
        return format(repr(self), spec) if spec else repr(self)

    def __reduce_ex__(self, version):
        ordered(self)
        return type(self), (raw(self),)

    __reduce__ = lambda self: self.__reduce_ex__(2)


def as_set(v, was=None):
    """`v` as one of the two classes when it is a plain set; anything else as it is."""
    if type(v) not in (set, frozenset):
        return v
    out = (OrderedSet if type(v) is set else OrderedFrozen)(v)
    if was is not None:
        out._loose = was
    return out


def _made(name, base):
    real = getattr(base, name)

    def method(self, *others):
        found = loose(self, *others)
        out = real(self, *others)
        return as_set(out, found) if type(out) in (set, frozenset) else out
    return method


def _changing(name):
    real = getattr(set, name)

    def method(self, *others):
        self._loose = loose(self, *others)
        return real(self, *others)
    return method


class OrderedSet(SetParts, set, metaclass=Kin):
    def __init__(self, items=()):
        found = loose(items)
        set.__init__(self, raw(items) if isinstance(items, (set, frozenset)) else items)
        self._loose = found

    __hash__ = None

    def pop(self):
        ordered(self)
        return set.pop(self)


class OrderedFrozen(SetParts, frozenset, metaclass=Kin):
    def __new__(cls, items=()):
        found = loose(items)
        out = frozenset.__new__(cls, raw(items) if isinstance(items, (set, frozenset)) else items)
        out._loose = found
        return out

    def __init__(self, items=()):
        pass


for _c, _b in ((OrderedSet, set), (OrderedFrozen, frozenset)):
    for _n in ("__and__ __or__ __sub__ __xor__ __rand__ __ror__ __rsub__ __rxor__ union intersection difference "
               "symmetric_difference copy").split():
        setattr(_c, _n, _made(_n, _b))
for _n in ("__iand__ __ior__ __isub__ __ixor__ add discard remove update intersection_update difference_update "
           "symmetric_difference_update").split():
    setattr(OrderedSet, _n, _changing(_n))
for _c, _n in ((OrderedSet, "set"), (OrderedFrozen, "frozenset")):
    _c.__name__ = _c.__qualname__ = _n


def ap_set(v):
    """What an operator or {...} gave. A plain set made by an operator comes from a view of a dict
    (d.keys() - x): what was in it on the way is not known, so its order is not either."""
    return as_set(v, True) if type(v) in (set, frozenset) else v


def ap_new_set(v):
    return as_set(v)


def ap_held(box, at):
    """The target of box[at] op= x afterwards."""
    if type(box) in (list, dict) and type(box[conc(at)]) in (set, frozenset):
        box[conc(at)] = as_set(box[conc(at)], True)


def ap_operand(x):
    """The right side of an op= whose target is not simple enough to be looked at again."""
    if isinstance(x, (set, frozenset, type({}.keys()), type({}.items()))):
        raise Unsupported("a set changed in place through a target of this form")
    return x


ADDRESS = re.compile(r" at 0x[0-9A-Fa-f]")


def ap_text(t):
    """A text that was just made from values. Python writes a function, a lambda, a method, an iterator or an object without
    a __repr__ of its own with its address in memory, which is another one in every run."""
    if WATCH[0]:
        s = conc(t)
        if isinstance(s, (bytes, bytearray)):
            s = s.decode("latin-1")
        if isinstance(s, str) and ADDRESS.search(s):
            raise Unsupported("a text that shows where an object is in memory, which is another place in every run")
    return t


def ap_str(*a, **k):
    return ap_text(str(*a, **k))


def ap_repr(x):
    return ap_text(repr(x))


def ap_mod_operand(x):
    if not isinstance(conc(x), (bool, int, float, str)):
        raise Unsupported("%= with a target of this form")
    return x


def _least(real):
    """sorted, min and max of a set of plain numbers or texts do not depend on its order."""
    def call(*args, **kw):
        if len(args) == 1 and isinstance(args[0], (set, frozenset)) and not kw.get("key") and set(kw) <= {"key", "reverse"}:
            items = raw(args[0])
            if all(type(x) is str for x in items) or all(type(x) in (int, bool) for x in items):
                return real(items, **kw)
        return real(*args, **kw)
    return call


def lib(v):
    """What a library call gave back: plain values as they are, anything else behind a wrapper so
    that whatever is later passed into it is made concrete and recorded first."""
    if type(v) in (set, frozenset):
        return as_set(v, True)
    if type(v) in (list, tuple, dict) and holds_set(v):
        raise Unsupported("a library result with a set inside it")
    if isinstance(v, type) and issubclass(v, BaseException):
        return v            # an except clause needs the class itself
    return v if isinstance(v, PLAIN) else Lib(v)


def holds_set(v, depth=0):
    """Is there a plain set somewhere inside this list, tuple or dict?"""
    if type(v) in (set, frozenset):
        return True
    if type(v) not in (list, tuple, dict) or depth > 20:
        return depth > 20
    return any(holds_set(x, depth + 1) for x in (v if type(v) is not dict else [*v.keys(), *v.values()]))


def lib_deep(v):
    """A module-level value of the file: library objects inside lists, tuples and dicts are
    wrapped too, so that a traced value never reaches library code unrecorded."""
    if type(v) in (list, tuple):
        return type(v)(lib_deep(x) for x in v)
    if type(v) in (set, frozenset, OrderedSet, OrderedFrozen):
        return as_set((set if isinstance(v, set) else frozenset)(lib_deep(x) for x in raw(v)), loose(v))
    if type(v) is dict:
        return {k: lib_deep(x) for k, x in v.items()}
    return lib(v)


class Lib:
    """A module, function or object of a pure standard module. Every call into it runs the real
    code on concrete values; each traced argument is pinned, so the path says which values."""

    def __init__(self, real):
        object.__setattr__(self, "_real", real)

    def __getattr__(self, name):
        return lib(getattr(object.__getattribute__(self, "_real"), name))

    def __setattr__(self, name, value):
        setattr(object.__getattribute__(self, "_real"), name, pinned(value))

    def __call__(self, *args, **kw):
        return lib(object.__getattribute__(self, "_real")(*[pinned(a) for a in args],
                                                         **{k: pinned(v) for k, v in kw.items()}))

    def __iter__(self):
        return (lib(x) for x in object.__getattribute__(self, "_real"))

    def __bool__(self): return bool(object.__getattribute__(self, "_real"))
    def __len__(self): return len(object.__getattribute__(self, "_real"))
    def __hash__(self): return hash(object.__getattribute__(self, "_real"))
    def __repr__(self): return repr(object.__getattribute__(self, "_real"))
    def __str__(self): return str(object.__getattribute__(self, "_real"))
    def __format__(self, spec): return format(object.__getattribute__(self, "_real"), spec)
    def __int__(self): return int(object.__getattribute__(self, "_real"))
    def __float__(self): return float(object.__getattribute__(self, "_real"))
    def __index__(self): return object.__getattribute__(self, "_real").__index__()
    def __contains__(self, x): return pinned(x) in object.__getattribute__(self, "_real")


def _forward(name):
    def method(self, *args):
        return lib(getattr(object.__getattribute__(self, "_real"), name)(*[pinned(a) for a in args]))
    return method


for _n in ("add sub mul truediv floordiv mod pow radd rsub rmul rtruediv rfloordiv rmod rpow neg pos abs "
           "eq ne lt le gt ge getitem setitem delitem and or xor rand ror rxor round").split():
    setattr(Lib, "__%s__" % _n, _forward("__%s__" % _n))


def pinned(v):
    if isinstance(v, (SymInt, SymBool, SymStr, SymFloat)):
        return v._pin()
    if isinstance(v, Lib):
        return object.__getattribute__(v, "_real")
    if isinstance(v, tuple):
        return tuple(pinned(x) for x in v)
    if type(v) is list:
        return [pinned(x) for x in v]
    if type(v) is dict:
        return {pinned(k): pinned(x) for k, x in v.items()}
    if type(v) in (set, frozenset, OrderedSet, OrderedFrozen):
        return as_set((set if isinstance(v, set) else frozenset)(pinned(x) for x in raw(v)), loose(v))
    if isinstance(v, (SymList, SymDict)):
        raise Unsupported("a list or dict passed to a string method")
    return v


class SymList:
    """A list of plain values. `own` marks one the function made itself: writing to it changes
    no argument."""

    def __init__(self, c, arr, n, kind, own=False):
        self.c, self.arr, self.n, self.kind, self.own = c, arr, n, kind, own

    def __getitem__(self, i):
        i = index(i, self.n)
        return wrapv(self.kind, self.c[conc(i)], op("sel", self.arr, i))

    def __setitem__(self, i, v):
        i = index(i, self.n)
        self.arr = op("sto", self.arr, i, of_kind(self.kind, v))
        self.c[conc(i)] = conc(v)
        WRITTEN[0] = WRITTEN[0] or not self.own

    def append(self, v):
        self.arr = op("sto", self.arr, self.n, of_kind(self.kind, v))
        self.n = self.n + 1
        self.c.append(conc(v))
        WRITTEN[0] = WRITTEN[0] or not self.own

    def __iter__(self):
        i = 0
        while i < self.n:
            yield self[i]
            i += 1

    def __contains__(self, v):
        for x in self:
            if x == v:
                return True
        return False

    def __bool__(self): return bool(self.n != 0)
    def __len__(self): return conc(self.n) if not isinstance(self.n, SymInt) else self.n._pin()

    def __eq__(self, o): raise Unsupported("comparison of whole lists")
    __hash__ = None

    def __getattr__(self, name): raise Unsupported("list.%s" % name)


class SymDict:
    def __init__(self, c, has, val, kk, vk):
        self.c, self.has, self.val, self.kk, self.vk = c, has, val, kk, vk

    def __contains__(self, k):
        of_kind(self.kk, k)
        return SymBool(conc(k) in self.c, op("sel", self.has, k))

    def __getitem__(self, k):
        check(self.__contains__(k), "KeyError")
        return wrapv(self.vk, self.c[conc(k)], op("sel", self.val, k))

    def get(self, k, default=None):
        return self[k] if k in self else default

    def __setitem__(self, k, v):
        of_kind(self.kk, k)
        self.has = op("sto", self.has, k, True)
        self.val = op("sto", self.val, k, of_kind(self.vk, v))
        self.c[conc(k)] = conc(v)
        WRITTEN[0] = True

    def __len__(self): raise Unsupported("the size of a dict")
    def __iter__(self): raise Unsupported("iteration over a dict")
    def __bool__(self): raise Unsupported("the truth value of a dict")
    def __getattr__(self, name): raise Unsupported("dict.%s" % name)


def sym_len(x):
    if isinstance(x, SymStr):
        return x.size()
    if isinstance(x, SymList):
        return x.n
    return builtins.len(x)


class Stand:
    """Stands in for a built-in type the function may call and may pass to isinstance."""

    def __init__(self, real, convert):
        self.real, self.convert = real, convert

    def __call__(self, *a, **k):
        return self.convert(*a, **k)


def convert_int(x=0, *base):
    if base:
        return int(pinned(x), pinned(base[0]))
    if isinstance(x, SymInt):
        return x
    if isinstance(x, SymBool):
        return as_int(x)
    if isinstance(x, SymFloat):
        return f2i(x, "rtz")
    return int(pinned(x))


def convert_float(x=0.0):
    if isinstance(x, (SymFloat, SymInt, SymBool)):
        return to_float(x)
    return float(pinned(x))


SYM_INT, SYM_FLOAT = Stand(int, convert_int), Stand(float, convert_float)


def real_type(t):
    if isinstance(t, tuple):
        return tuple(real_type(x) for x in t)
    return t.real if isinstance(t, Stand) else t


def sym_isinstance(x, t):
    t = real_type(t)
    if isinstance(x, (SymInt, SymBool, SymStr, SymFloat)):
        return builtins.isinstance(x.c, t)
    if isinstance(x, (SymList, SymDict)):
        return builtins.isinstance(x.c, t)
    return builtins.isinstance(x, t)


CAST = {"bool": bool, "int": int, "str": str, "float": float}


def argument(k, kind, v, plain):
    parts = kind.split(":")
    if parts[0] == "opt":
        if not plain:       # which of the two it is fixes the path, like any concretized value
            EVENTS.append(["pin", {"in": k, "f": "none"}, v is None, 0])
        return None if v is None else argument(k, kind[4:], v, plain)
    if parts[0] == "list":
        v = [CAST[parts[1]](x) for x in v]
        return v if plain else SymList(v, {"in": k, "f": "arr"}, SymInt(len(v), {"in": k, "f": "len"}), parts[1])
    if parts[0] == "dict":
        v = {a: b for a, b in v}
        return v if plain else SymDict(v, {"in": k, "f": "has"}, {"in": k, "f": "val"}, parts[1], parts[2])
    v = CAST[kind](v)
    return v if plain else wrapv(kind, v, {"in": k})


def deep(v):
    """A result as plain data, for comparing a traced run with an untraced one."""
    v = conc(v)
    if isinstance(v, (SymList, SymDict)):
        v = v.c
    if v is None or isinstance(v, (bool, int, float, str)):
        return v
    if isinstance(v, (list, tuple)):
        return [deep(x) for x in v]
    if isinstance(v, dict):
        return {"pairs": sorted(([deep(a), deep(b)] for a, b in v.items()), key=repr)}
    if isinstance(v, (set, frozenset)):
        return {"set": sorted((deep(x) for x in raw(v)), key=repr)}
    if isinstance(v, Lib):
        v = object.__getattribute__(v, "_real")
        return deep(v) if isinstance(v, PLAIN) else {"value": repr(v)}
    if isinstance(v, (bytes, datetime.date, datetime.timedelta, pathlib.PurePath, complex)):
        return {"value": repr(v)}
    if getattr(type(v), "__module__", "") in OWN and hasattr(v, "__dict__"):
        return {"object": type(v).__name__, "fields": deep(vars(v))}
    raise Unsupported("a result of type %s" % type(v).__name__)


def resolve(space, name):
    """The function to call: a plain function, or a method taken from its class."""
    if "." not in name:
        return space[name]
    owner, method = name.split(".", 1)
    f = space[owner].__dict__[method]
    return f.fget if isinstance(f, property) else f.__func__ if isinstance(f, staticmethod) else f


class TracedPath(pathlib.PurePosixPath):
    """A path as text. Anything that would touch the file system is refused, never run."""

    def __getattr__(self, name):
        if name.startswith("_"):        # the class's own lazily filled caches
            raise AttributeError(name)
        raise Unsupported("file-system access through a path (.%s)" % name)


BUILT, HELD = [], []
LEFT = object()         # an argument that the call leaves out
MAKE = {"date": datetime.date, "datetime": datetime.datetime, "timedelta": datetime.timedelta}


def assemble(space, shape, flat):
    """An argument from the flat inputs: the value itself, or a value made by its real constructor."""
    if isinstance(shape, int):
        return flat[shape]
    if shape[0] == "default":
        return LEFT
    if shape[0] == "tuple":
        return tuple(assemble(space, sub, flat) for sub in shape[1])
    if shape[0] == "any":
        # A value whose type is not declared: one of a few kinds, chosen by a recorded input.
        at = shape[1]
        b, i, s_, f = flat[at + 1:at + 5]
        return [None, b, i, s_, f, [i], {s_: i}][pinned(flat[at])]
    if shape[0] == "seq":
        n = pinned(flat[shape[2]])      # the length is fixed for this path, like any concretized value
        items = [assemble(space, sub, flat) for sub in shape[3][:n]]
        if shape[1] == "bytes":
            return bytes(pinned(x) for x in items)
        made = {"list": list, "set": set, "frozenset": frozenset, "tuple": tuple, "dict": dict}[shape[1]](items)
        if not PLAINLY[0]:
            made = as_set(made)
        if shape[1] in ("list", "set", "dict"):
            HELD.append((made, deep(made)))
        return made
    parts = [assemble(space, sub, flat) for _, sub in shape[2]]
    by_name = shape[3] if len(shape) > 3 and shape[0] == "obj" else []
    named = {f: v for (f, _), v in zip(shape[2], parts) if f in by_name}
    parts = [v for (f, _), v in zip(shape[2], parts) if f not in by_name]
    if shape[0] == "make":
        return TracedPath(pinned(parts[0])) if shape[1] == "path" else MAKE[shape[1]](*parts)
    obj = space[shape[1]](*parts, **named)
    BUILT.append((obj, dict(vars(obj)), deep(vars(obj))))
    return obj


def objects_changed():
    for obj, before, plainly in BUILT:
        now = vars(obj)
        if set(now) != set(before) or any(now[k] is not before[k] for k in now) or deep(now) != plainly:
            return True
    return any(deep(made) != plainly for made, plainly in HELD)


PLAINLY = [False]       # the untraced run
CUT_FAULT = []
LOCAL_LISTS = {}        # local name -> element kind, from `name: list[kind] = ...` in the file


def note_local_lists(tree):
    """What the file declares about its local lists, so that an empty one has an element type."""
    for n in ast.walk(tree):
        if isinstance(n, ast.AnnAssign) and isinstance(n.target, ast.Name) and isinstance(n.annotation, ast.Subscript):
            a = n.annotation
            if isinstance(a.value, ast.Name) and a.value.id in ("list", "List") and isinstance(a.slice, ast.Name) \
                    and a.slice.id in ("int", "str", "bool"):
                was = LOCAL_LISTS.get(n.target.id, a.slice.id)
                LOCAL_LISTS[n.target.id] = a.slice.id if was == a.slice.id else None


def built_kind(var, v):
    """The element kind of a list the function made, or None when it is not such a list."""
    if isinstance(v, SymList):
        return v.kind if v.own else None
    if type(v) is not list:
        return None
    kinds = {type(conc(x)) for x in v}
    if not kinds:
        return LOCAL_LISTS.get(var) or "int"
    if len(kinds) == 1 and kinds <= {int, str, bool}:
        return kinds.pop().__name__
    return None


HIDDEN = {}             # line of a loop -> what stands around it and holds a value no local shows


def note_hidden(tree):
    """After the rewriting: a `for` that is still there keeps its position to itself, `with` its exit, and a handler
    or `finally` the exception or the result that is on its way out."""
    def visit(n, around):
        if isinstance(n, (ast.While, ast.For)) and around:
            HIDDEN[n.lineno] = around
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            around = None
        for name, part in ast.iter_fields(n):
            inside = around
            if isinstance(n, (ast.For, ast.AsyncFor)) and name == "body":
                inside = "another kind of for loop"
            elif isinstance(n, (ast.With, ast.AsyncWith)) and name == "body":
                inside = "a with block"
            elif isinstance(n, ast.Try) and name == "finalbody" or isinstance(n, ast.ExceptHandler):
                inside = "an except or finally block"
            for sub in part if isinstance(part, list) else [part]:
                if isinstance(sub, ast.AST):
                    visit(sub, inside)
    visit(tree, None)


FOR_ONLY = {}           # function name and line -> {variable: [(first line, last line) of the loops that give it its value]}


def note_for_only(tree):
    """The variables that are read only inside the body of a for loop that has just given them a value. At a loop head
    outside such a body nothing can tell what they hold, or whether they are bound at all."""
    for f in [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]:
        spots, uses, keep = {}, {}, set()

        def visit(n, inside):
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)) and n is not f:
                keep.update(x.id for x in ast.walk(n) if isinstance(x, ast.Name))
                return
            if isinstance(n, (ast.Global, ast.Nonlocal)):
                keep.update(n.names)
            if isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name):
                uses.setdefault(n.target.id, []).append(inside)
            if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Store):
                uses.setdefault(n.id, []).append(inside)
            if isinstance(n, ast.For) and walkable(n):
                names = {x.id for x in ast.walk(n.target) if isinstance(x, ast.Name)}
                for v in names if isinstance(n.target, (ast.Name, ast.Tuple)) else ():
                    spots.setdefault(v, []).append((n.body[0].lineno, max(x.end_lineno for x in n.body)))
                for part in (n.target, n.iter):
                    visit(part, inside)
                for part in n.body:
                    visit(part, inside | (names if part.lineno > n.lineno else set()))
                for part in n.orelse:
                    visit(part, inside)
                return
            for part in ast.iter_child_nodes(n):
                visit(part, inside)
        visit(f, frozenset())
        params = {a.arg for a in ast.walk(f.args) if isinstance(a, ast.arg)}
        FOR_ONLY[(f.name, f.lineno)] = {v: at for v, at in spots.items()
                                        if v not in keep and v not in params and all(v in i for i in uses.get(v, []))}


def cut(frame, originals):
    """At the head of a loop that has an invariant: report every local, then replace every
    local that is not an untouched argument by a fresh unknown with the same concrete value.
    What follows is then stated about any state the invariant allows, not only this one."""
    if WRITTEN[0]:
        raise Unsupported("a list or dict argument changed before a loop with an invariant")
    if frame.f_lineno in HIDDEN:
        raise Unsupported("a loop with an invariant inside %s, which holds a value of its own" % HIDDEN[frame.f_lineno])
    outer = frame.f_back
    while outer is not None:
        if outer.f_code is frame.f_code:        # its locals and half-evaluated expressions cannot be reported
            raise Unsupported("a loop with an invariant in a function that calls itself")
        outer = outer.f_back
    if frame.f_code.co_cellvars or frame.f_code.co_freevars:
        raise Unsupported("a loop with an invariant in a function that shares variables with an inner one")
    seen, fresh = {}, []
    scope = frame.f_locals      # read once: each read re-copies the frame and would drop earlier writes
    for var, v in list(scope.items()):
        if isinstance(v, (SymList, SymDict)) and (originals.get(var) is v or (
                var.startswith("_ap_s") and any(v is o for o in originals.values()))):
            continue
        if isinstance(v, bool) or isinstance(v, SymBool):
            kind = "bool"
        elif isinstance(v, int) or isinstance(v, SymInt):
            kind = "int"
        elif isinstance(v, float) or isinstance(v, SymFloat):
            kind = "float"
        elif isinstance(v, str) or isinstance(v, SymStr):
            kind = "str"
        elif built_kind(var, v) is not None:
            # A list of plain values that the function is building. From here on it is any list
            # the invariant allows: an unknown array and an unknown length, with this run's contents.
            elem = built_kind(var, v)
            if any(o is v for name_, o in scope.items() if name_ != var) or any(o is v for o in originals.values()):
                raise Unsupported("the list %s under a second name at a loop with an invariant" % var)
            if type(v) is list:
                arr = op("karr_" + elem)
                for k, x in enumerate(v):
                    arr = op("sto", arr, k, x)
                size, items = {"c": len(v)}, [conc(x) for x in v]
            else:
                arr, size, items = v.arr, ref(v.n), list(v.c)
            seen[var] = ["list:" + elem, arr, size]
            COUNT[0] += 2
            fresh.append([COUNT[0] - 1, "arr:" + elem, var, arr])
            fresh.append([COUNT[0], "len", var, size])
            scope[var] = SymList(items, {"h": COUNT[0] - 1}, SymInt(len(items), {"h": COUNT[0]}), elem, own=True)
            continue
        else:
            raise Unsupported("local %s of type %s at a loop with an invariant" % (var, type(v).__name__))
        seen[var] = [kind, ref(v)]
        if originals.get(var) is not v:
            COUNT[0] += 1
            fresh.append([COUNT[0], kind, var, ref(v)])
            scope[var] = wrapv(kind, conc(v), {"h": COUNT[0]})
    idle = FOR_ONLY.get((frame.f_code.co_name, frame.f_code.co_firstlineno), {})
    EVENTS.append(["cut", frame.f_lineno, seen, sorted(
        v for v, at in idle.items() if not any(a <= frame.f_lineno <= b for a, b in at))])
    EVENTS.append(["havoc", frame.f_lineno, fresh])


QUIET = [0]
SIMPLE = {"int": int, "bool": bool, "str": str, "float": float}
def _tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


CLAUSE_NAMES = {"len": len, "abs": abs, "min": min, "max": max, "implies": lambda a, b: (not a) or b,
                "separate": lambda *xs: len({id(x) for x in xs}) == len(xs),
                "tdiv": _tdiv, "rem": lambda a, b: a - b * _tdiv(a, b),
                "all": all, "any": any, "range": range, "ord": ord, "sum": sum}


def list_argument(a, elem="int"):
    """A list of plain values passed to a function that is taken by its contract: (a plain copy,
    how the solver names it), or None when it is not such a list."""
    want = {"int": int, "str": str, "bool": bool}[elem]
    if isinstance(a, SymList) and a.kind == elem:
        return list(a.c), {"list": [a.arr, ref(a.n)]}
    if type(a) is list and all(type(conc(x)) is want for x in a):
        arr = op("karr_" + elem)
        for k, x in enumerate(a):
            arr = op("sto", arr, k, x)
        return [conc(x) for x in a], {"list": [arr, {"c": len(a)}]}
    return None


def modular(name, real, spec):
    """A call to a function of the file that has a contract is not explored again inside every
    caller. Its requires clauses are evaluated on the actual arguments; the function is then run
    for real, untraced, and its result enters the caller's path as a new unknown about which only
    the ensures clauses are known. The function itself is proved against that contract separately."""
    params, kinds = spec["params"], spec["kinds"]

    def call(*args, **kw):
        if QUIET[0] or kw or len(args) != len(params):
            return real(*args, **kw)
        plain, refs = [], []
        for a, k in zip(args, kinds):
            if k.startswith("list:"):
                got = list_argument(a, k[5:])
                if got is None:
                    return real(*args, **kw)    # not the declared types: followed like any other call
                plain.append(got[0])
                refs.append(got[1])
                continue
            v = conc(a) if isinstance(a, (SymInt, SymBool, SymStr, SymFloat)) else a
            if type(v) is not SIMPLE[k]:
                return real(*args, **kw)
            plain.append(v)
            refs.append(ref(a))
        scope = dict(zip(params, plain))
        for text in spec["requires"]:
            try:
                # one namespace: a name inside all(... for ...) is looked up among the globals
                held = eval(text, dict(CLAUSE_NAMES, **scope))
            except Exception:       # the clause itself fails on these arguments: nothing is known
                raise Unsupported("the requires clause '%s' of %s could not be evaluated at a call" % (text, name))
            if not held:
                raise CallOutside("call to %s outside its requires clause '%s'" % (name, text))
        if spec.get("raises"):
            # The contract says when the function may raise. Where no such condition holds it
            # returns, and its ensures clauses describe the result; where one holds, the call
            # is followed like any other. Which of the two is a recorded decision of this run.
            try:
                may_raise = any(eval(text, dict(CLAUSE_NAMES, **scope)) for text in spec["raises"])
            except Exception:
                raise Unsupported("a raises clause of %s could not be evaluated at a call" % name)
            EVENTS.append(["callbr", line(), name, refs, not may_raise])
            if may_raise:
                return real(*args, **kw)
        QUIET[0] += 1
        try:
            out = real(*plain)
        finally:
            QUIET[0] -= 1
        if spec["ret"].startswith("list:"):
            # A list the callee made (its contract is taken only when every return is a new
            # list): an unknown array and an unknown length, with this run's contents.
            elem = spec["ret"][5:]
            if type(out) is not list or any(type(x) is not SIMPLE[elem] for x in out) or any(out is x for x in plain):
                raise Unsupported("%s did not return a new list of %s" % (name, elem))
            COUNT[0] += 2
            EVENTS.append(["call", line(), name, refs, COUNT[0], spec["ret"]])
            return SymList(list(out), {"h": COUNT[0] - 1}, SymInt(len(out), {"h": COUNT[0]}), elem, own=True)
        if type(out) is not SIMPLE[spec["ret"]]:
            raise Unsupported("%s returned a %s where its declared result type is %s"
                              % (name, type(out).__name__, spec["ret"]))
        COUNT[0] += 1
        EVENTS.append(["call", line(), name, refs, COUNT[0], spec["ret"]])
        return wrapv(spec["ret"], out, {"h": COUNT[0]})
    return call


FAR = 1000000       # statements added before a loop get a line number no source line has


def ap_index(v):
    """What range() accepts as a bound: an integer. Anything else fails as range() does."""
    if isinstance(v, (SymInt, SymBool)) or type(v) in (int, bool):
        return v
    raise TypeError("'%s' object cannot be interpreted as an integer" % real_type(v).__name__)


def ap_seq(v):
    """The thing a for loop walks. A list, tuple or string is walked by position, as its own
    iterator does; anything else is walked through a copy of what its iterator yields."""
    if isinstance(v, (SymList, SymStr, list, tuple, str)):
        return v
    if isinstance(v, (SymInt, SymBool, SymFloat)) or type(v) in (int, bool, float) or v is None:
        raise TypeError("'%s' object is not iterable" % real_type(v).__name__)
    return list(v)


def ap_in(x, box):
    """`x in box`, for a traced str asked of a plain one."""
    if isinstance(x, SymStr) and type(box) is str:
        return SymBool(x.c in box, op("sin", x, box))
    return x in box


def ap_join(sep, parts):
    """`sep.join(parts)` when a traced str is involved; otherwise the call as written."""
    if not isinstance(sep, (str, SymStr)):
        return sep.join(parts)
    parts = list(parts)
    if not isinstance(sep, SymStr) and not any(isinstance(x, SymStr) for x in parts):
        return sep.join(parts)
    out = ""
    for k, x in enumerate(parts):
        if not isinstance(x, (str, SymStr)):
            raise TypeError("sequence item %d: expected str instance, %s found" % (k, real_type(x).__name__))
        if k:
            out = out + sep
        out = out + x
    return out


def sym_ord(x):
    """ord() of a traced character: its code, as the solver knows it."""
    if isinstance(x, SymStr):
        if not bool(x.size() == 1):
            raise TypeError("ord() expected a character, but string of length %d found" % len(x.c))
        return SymInt(ord(x.c), op("scode", x))
    return ord(x)


def walkable(node):
    """The for loops that are rewritten: over range(stop), range(start, stop), or a named value."""
    it = node.iter
    if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range":
        return len(it.args) in (1, 2) and not it.keywords and not any(isinstance(a, ast.Starred) for a in it.args)
    return isinstance(it, (ast.Name, ast.Attribute, ast.Subscript))


def call_of(name, node, *args):
    out = ast.Call(ast.Name(name, ast.Load()), list(args), [])
    ast.copy_location(out, node)
    ast.copy_location(out.func, node)
    return out


SET_OPS = (ast.Sub, ast.BitAnd, ast.BitOr, ast.BitXor)


class Loops(ast.NodeTransformer):
    """`for x in s: body` becomes a while loop over a position, so that it has a head at which
    the state can be cut like any other loop. The untraced run keeps the original loop, and the
    two are compared on every explored input."""

    def visit_Set(self, node):
        self.generic_visit(node)
        return call_of("_ap_new_set", node, node)

    visit_SetComp = visit_Set

    def visit_JoinedStr(self, node):
        self.generic_visit(node)
        return call_of("_ap_text", node, node) if any(isinstance(v, ast.FormattedValue) for v in node.values) else node

    def visit_FormattedValue(self, node):
        node.value = self.visit(node.value)
        for v in node.format_spec.values if node.format_spec is not None else ():
            if isinstance(v, ast.FormattedValue):       # the format itself has to stay a JoinedStr
                self.visit_FormattedValue(v)
        return node

    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Mod):
            return call_of("_ap_text", node, node)
        return call_of("_ap_set", node, node) if isinstance(node.op, SET_OPS) else node

    def visit_AugAssign(self, node):
        self.generic_visit(node)
        mod = isinstance(node.op, ast.Mod)
        if not isinstance(node.op, SET_OPS) and not mod:
            return node
        t = node.target
        simple = lambda x: isinstance(x, (ast.Name, ast.Constant))
        if isinstance(t, ast.Name) or isinstance(t, ast.Attribute) and simple(t.value):
            again = (ast.Name(t.id, ast.Load()) if isinstance(t, ast.Name) else
                     ast.Attribute(ast.Name(t.value.id, ast.Load()), t.attr, ast.Load()))
            for sub in ast.walk(again):
                ast.copy_location(sub, node)
            return [node, ast.copy_location(ast.Assign([t], call_of("_ap_text" if mod else "_ap_set", node, again)), node)]
        if mod:
            node.value = call_of("_ap_mod_operand", node, node.value)
            return node
        if isinstance(t, ast.Subscript) and simple(t.value) and simple(t.slice):
            look = call_of("_ap_held", node, t.value, t.slice)
            return [node, ast.copy_location(ast.Expr(look), node)]
        node.value = call_of("_ap_operand", node, node.value)
        return node

    def visit_Compare(self, node):
        # `x in "abc"` asks the plain str on the right, which knows nothing of a traced x: the
        # question is put to the tracer instead. Everything else is left as written.
        self.generic_visit(node)
        if len(node.ops) != 1 or not isinstance(node.ops[0], (ast.In, ast.NotIn)):
            return node
        call = ast.Call(ast.Name("_ap_in", ast.Load()), [node.left, node.comparators[0]], [])
        out = call if isinstance(node.ops[0], ast.In) else ast.UnaryOp(ast.Not(), call)
        for sub in (call, call.func, out):
            ast.copy_location(sub, node)
        return out

    def visit_Call(self, node):
        # `sep.join(parts)` is a method of the plain str `sep`, which rejects traced parts: the
        # tracer joins them, recording each concatenation.
        self.generic_visit(node)
        if (isinstance(node.func, ast.Attribute) and node.func.attr == "join" and len(node.args) == 1
                and not node.keywords and not isinstance(node.args[0], ast.Starred)):
            call = ast.Call(ast.Name("_ap_join", ast.Load()), [node.func.value, node.args[0]], [])
            ast.copy_location(call, node)
            ast.copy_location(call.func, node)
            return call
        by_name = node.func.id if isinstance(node.func, ast.Name) else None
        if by_name != "isinstance":
            for box, at in [(node.args, i) for i in range(len(node.args))]:
                if isinstance(box[at], ast.Name) and box[at].id == "str":
                    box[at] = ast.copy_location(ast.Name("_ap_str", ast.Load()), box[at])
            for k in node.keywords:
                if isinstance(k.value, ast.Name) and k.value.id == "str":
                    k.value = ast.copy_location(ast.Name("_ap_str", ast.Load()), k.value)
        if by_name == "str" or isinstance(node.func, ast.Attribute) and node.func.attr in ("format", "format_map"):
            return call_of("_ap_text", node, node)
        return node

    def visit_For(self, node):
        self.generic_visit(node)
        if not walkable(node):
            return node
        n = node.lineno
        i, stop, seq = "_ap_i%d" % n, "_ap_n%d" % n, "_ap_s%d" % n

        def name(v, ctx=ast.Load):
            return ast.Name(v, ctx())

        def call(f, *args):
            return ast.Call(name(f), list(args), [])

        if isinstance(node.iter, ast.Call):
            args = node.iter.args
            first = call("_ap_index", args[0])
            before = [ast.Assign([name(i, ast.Store)], first if len(args) == 2 else ast.Constant(0)),
                      ast.Assign([name(stop, ast.Store)], call("_ap_index", args[1]) if len(args) == 2 else first)]
            if len(args) == 1:
                before.reverse()        # range(stop): the bound is evaluated, then the position starts at 0
            test = ast.Compare(name(i), [ast.Lt()], [name(stop)])
            item = name(i)
        else:
            before = [ast.Assign([name(seq, ast.Store)], call("_ap_seq", node.iter)),
                      ast.Assign([name(i, ast.Store)], ast.Constant(0))]
            test = ast.Compare(name(i), [ast.Lt()], [call("len", name(seq))])
            item = ast.Subscript(name(seq), name(i), ast.Load())
        step = [ast.Assign([node.target], item),
                ast.Assign([name(i, ast.Store)], ast.BinOp(name(i), ast.Add(), ast.Constant(1)))]
        loop = ast.While(test, step + node.body, node.orelse)
        for part in before:
            for sub in ast.walk(part):
                sub.lineno = sub.end_lineno = FAR + n
                sub.col_offset = sub.end_col_offset = 0
        for part in [loop.test] + step:
            for sub in ast.walk(part):
                if not hasattr(sub, "lineno") or sub is part or True:
                    if not (isinstance(sub, ast.AST) and sub in ast.walk(node.target)) and not hasattr(sub, "_kept"):
                        sub.lineno = sub.end_lineno = n
                        sub.col_offset = sub.end_col_offset = 0
        loop.lineno = loop.end_lineno = n
        loop.col_offset = loop.end_col_offset = 0
        return before + [loop]


OWN = {"anyproof_traced"}      # the file under check and the project files loaded for it
GIVEN = set()                   # names the tracer puts into every such file


def no_address(self):
    """The text of an object without a __repr__ of its own shows its address, another one in every run."""
    if WATCH[0]:
        raise Unsupported("the text of an object without a __repr__ of its own shows its address")
    return object.__repr__(self)


def load(text, source, space, plain):
    """Run one gated file: the checked one, or another file of the project that it reaches."""
    space.update(dataclass=dataclasses.dataclass, field=dataclasses.field, date=datetime.date,
                 datetime=datetime.datetime, timedelta=datetime.timedelta, Path=TracedPath, PurePath=TracedPath,
                 PurePosixPath=TracedPath, _ap_outside=Wire, _ap_unknown=Wire, ABC=abc.ABC, abstractmethod=abc.abstractmethod)
    for n in ("Final", "Dict", "List", "Optional", "Tuple", "Set", "FrozenSet", "Any", "Union", "Sequence", "Iterable",
              "Mapping", "Callable", "Iterator"):
        space[n] = getattr(typing, n)
    if plain:
        GIVEN.update(space)
        exec(compile(text, source, "exec"), space)
        return
    space.update(len=sym_len, isinstance=sym_isinstance, int=SYM_INT, float=SYM_FLOAT,
                 set=OrderedSet, frozenset=OrderedFrozen, sorted=_least(sorted), min=_least(min), max=_least(max),
                 _ap_set=ap_set, _ap_new_set=ap_new_set, _ap_held=ap_held, _ap_operand=ap_operand,
                 _ap_text=ap_text, _ap_str=ap_str, _ap_mod_operand=ap_mod_operand, repr=ap_repr,
                 _ap_index=ap_index, _ap_seq=ap_seq, _ap_in=ap_in, _ap_join=ap_join, ord=sym_ord)
    mine = set(space)
    GIVEN.update(mine)
    tree = ast.parse(text)
    note_local_lists(tree)
    note_for_only(tree)
    tree = Loops().visit(tree)
    note_hidden(tree)
    exec(compile(ast.fix_missing_locations(tree), source, "exec"), space)
    # Whatever the file imported from outside the project (the gate lets through pure standard
    # modules only) is reached through a wrapper from here on.
    for key, v in list(space.items()):
        if key in mine or key.startswith("__"):
            continue
        if isinstance(v, type) and v.__module__ in OWN and next(
                c.__dict__["__repr__"] for c in v.__mro__ if "__repr__" in c.__dict__) is object.__repr__:
            v.__repr__ = no_address
        if isinstance(v, type(main)) or getattr(v, "__module__", None) in OWN or (
                isinstance(v, types.ModuleType) and v.__name__ in OWN):
            continue        # the project's own functions, classes and files
        if isinstance(v, Absent):
            continue
        space[key] = lib_deep(v)


class Absent:
    """A name of another project file that the checked function does not reach, so that file's
    gated copy does not define it. An import line may still mention it; using it is refused."""

    def __init__(self, name):
        object.__setattr__(self, "_name", name)

    def _no(self, *a, **k):
        raise Unsupported("%s, which was not prepared for tracing" % object.__getattribute__(self, "_name"))

    __call__ = __getattr__ = __getitem__ = __iter__ = __bool__ = __len__ = __eq__ = __hash__ = _no

    def __repr__(self):
        return "<absent>"


class Project:
    """Finds the project's other files in their gated form. The real files are never imported."""

    def __init__(self, table, plain):
        self.plain, self.files, self.packages = plain, {}, set()
        for m in table["modules"]:
            self.files[m["name"]] = m["file"]
            if m["package"]:
                self.packages.add(m["name"])
        for name in list(self.files) + ([table["package"]] if table["package"] else []):
            parts = name.split(".")
            for k in range(1, len(parts) + (name == table["package"])):
                parent = ".".join(parts[:k])
                self.packages.add(parent)
                self.files.setdefault(parent, None)
        OWN.update(self.files)

    def find_spec(self, fullname, path=None, target=None):
        if fullname not in self.files:
            return None
        return importlib.util.spec_from_loader(fullname, self, is_package=fullname in self.packages)

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        file = self.files[module.__name__]
        owner = module.__name__
        files = self.files

        def missing(name):
            if name.startswith("__"):
                raise AttributeError(name)
            if owner + "." + name in files:
                return importlib.import_module(owner + "." + name)
            return Absent("%s.%s" % (owner, name))

        module.__dict__["__getattr__"] = missing
        if file:
            with open(file, encoding="utf-8") as fh:
                load(fh.read(), file, module.__dict__, self.plain)


def picture(v, depth=0):
    """What a value holds, all the way down, so that a change of it is seen. For the tracer itself."""
    if depth > 12:
        raise Unsupported("a value kept by the file is nested too deeply to be compared")
    if isinstance(v, Lib):
        v = object.__getattribute__(v, "_real")
    if isinstance(v, Wire):
        return ["wire", v.why]
    if v is None or isinstance(v, (bool, int, float, complex, str, bytes, range, types.ModuleType, types.BuiltinFunctionType)):
        return repr(v)
    if isinstance(v, (SymInt, SymBool, SymStr, SymFloat)):
        return repr(conc(v))
    go = lambda x: picture(x, depth + 1)
    if isinstance(v, (staticmethod, classmethod)):
        v = v.__func__
    if isinstance(v, property):
        return [go(f) for f in (v.fget, v.fset, v.fdel) if f is not None]
    if isinstance(v, types.FunctionType):
        return ["function", id(v), [go(x) for x in v.__defaults__ or ()], go(v.__kwdefaults__ or {}), go(dict(v.__dict__))]
    if isinstance(v, type):
        return ["class", id(v)]
    if type(v) in (list, tuple):
        return [type(v).__name__] + [go(x) for x in v]
    if type(v) in (set, frozenset, OrderedSet, OrderedFrozen):
        return ["set"] + sorted(repr(go(x)) for x in raw(v))
    if type(v) is dict:
        return ["dict"] + [[go(k), go(x)] for k, x in v.items()]
    out = ["object", id(v), type(v).__name__]
    if hasattr(v, "__dict__"):
        out.append(go(dict(vars(v))))
    for c in type(v).__mro__:
        for s in [c.__dict__.get("__slots__", ())] if isinstance(c.__dict__.get("__slots__", ()), str) else c.__dict__.get("__slots__", ()):
            out.append(go(getattr(v, s, None)))
    if type(v).__module__ not in OWN:
        import warnings
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                made = v.__reduce_ex__(4)
            out.append([go(list(x) if hasattr(x, "__next__") else x) for x in made[1:]] if isinstance(made, tuple) else made)
        except Unsupported:
            raise
        except Exception:
            if hasattr(v, "__next__"):
                raise Unsupported("an iterator kept by the file, whose position cannot be compared")
            out.append(repr(v))
    return out


def kept_by_the_file(scopes):
    """{name: picture} of what functions and classes of the file hold from one call to the next: the values of default
    arguments, attributes set on a function, and the attributes of a class. And of its library objects."""
    out = {}
    for owner, scope in scopes:
        for key, v in list(scope.items()):
            if key.startswith("__"):
                continue
            if isinstance(v, types.FunctionType) and v.__globals__ is scope:
                out[owner + key] = (v, None)
            elif isinstance(v, type) and v.__module__ in OWN:
                for k, x in vars(v).items():
                    if not k.startswith("__") or isinstance(x, types.FunctionType):
                        out["%s%s.%s" % (owner, key, k)] = (v, k)
                out["%s%s" % (owner, key)] = (v, "")
            elif isinstance(v, Lib):
                out[owner + key] = (v, None)
    return out


def look_at(kept):
    out = {}
    for name, (v, k) in kept.items():
        if k is None:
            out[name] = picture(v)
        elif k == "":
            out[name] = sorted(x for x in vars(v) if not x.startswith("__"))
        else:
            out[name] = picture(vars(v).get(k))
    return out


def main():
    source, name, kinds, inputs = sys.argv[1], sys.argv[2], json.loads(sys.argv[3]), json.loads(sys.argv[4])
    plain = PLAINLY[0] = "--plain" in sys.argv
    cuts = set(json.loads(sys.argv[sys.argv.index("--cuts") + 1])) if "--cuts" in sys.argv else set()
    space = {"__name__": "anyproof_traced"}
    report, sys.stdout = sys.stdout, open(os.devnull, "w")     # what the function prints is not ours
    if "--modules" in sys.argv:
        table = json.loads(sys.argv[sys.argv.index("--modules") + 1])
        if table["package"]:
            space["__package__"] = table["package"]
        sys.meta_path.insert(0, Project(table, plain))
    with open(source, encoding="utf-8") as fh:
        text = fh.read()
    WATCH[0] = not plain
    load(text, source, space, plain)
    WATCH[0] = False
    # Module-level values as they are before the call: a function that changes one has a result
    # that depends on earlier calls, which a run from a fresh start cannot show.
    module_values = {}
    for owner, scope in [("", space)] + [(m + ".", vars(sys.modules[m])) for m in sorted(OWN) if m in sys.modules]:
        for key, v in scope.items():
            if not key.startswith("__") and not isinstance(v, (types.ModuleType, Lib, Absent)) and not callable(v) \
                    and key not in GIVEN:
                module_values[owner + key] = (scope, key, v)
    before_call = {key: repr(v[2]) for key, v in module_values.items()}
    kept = kept_by_the_file([("", space)] + [(m + ".", vars(sys.modules[m])) for m in sorted(OWN) if m in sys.modules])
    try:
        kept_before = look_at(kept)
    except Unsupported as e:
        json.dump({"events": EVENTS, "outcome": {"unsupported": str(e)}}, report)
        return
    flat = [argument(k, kind, v, plain) for k, (kind, v) in enumerate(zip(kinds, inputs))]
    shape = json.loads(sys.argv[sys.argv.index("--shape") + 1]) if "--shape" in sys.argv else list(range(len(flat)))
    if "--calls" in sys.argv and not plain:
        for callee, spec in json.loads(sys.argv[sys.argv.index("--calls") + 1]).items():
            if callable(space.get(callee)):
                space[callee] = modular(callee, space[callee], spec)
    target = resolve(space, name)
    try:
        WATCH[0] = not plain
        args = [assemble(space, sh, flat) for sh in shape]
    except Unsupported as e:
        json.dump({"events": EVENTS, "outcome": {"unsupported": str(e)}}, report)
        return
    except RecursionError:
        json.dump({"events": EVENTS, "outcome": {"unsupported": "recursion too deep to trace"}}, report)
        return
    except BaseException:
        # The constructor rejects these values: no such object exists, so nothing is claimed
        # or reported about this run.
        json.dump({"events": EVENTS, "outcome": {"skip": "the constructor rejected the values"}}, report)
        return
    if cuts and not plain:
        code = target.__code__
        originals = dict(zip(code.co_varnames, args))

        def local(frame, event, arg):
            if event == "line" and frame.f_lineno in cuts and not CUT_FAULT:
                try:
                    cut(frame, originals)
                except Unsupported as e:
                    CUT_FAULT.append(str(e))
            return local

        sys.settrace(lambda frame, event, arg: local if frame.f_code is code else None)
    try:
        # a parameter behind * can only be given by its name
        code = getattr(target, "__code__", None)
        known = code.co_varnames[:code.co_argcount + code.co_kwonlyargcount] if code else ()
        first, by_name = [], {}
        for k, v in enumerate(args):
            if v is LEFT:
                continue
            if code and (k >= code.co_argcount or any(x is LEFT for x in args[:k])):
                by_name[known[k]] = v
            else:
                first.append(v)
        out = target(*first, **by_name)
        sys.settrace(None)
        WATCH[0] = False
        if CUT_FAULT:
            raise Unsupported(CUT_FAULT[0])
        if out is None or plain:
            outcome = {"ret": deep(out)}
        elif isinstance(out, (bool, int, str, float)):
            outcome = {"ret": {"c": out}, "value": out}
        elif isinstance(out, (SymInt, SymBool, SymStr, SymFloat)):
            outcome = {"ret": out.r, "value": out.c}
        elif type(out) in (tuple, list) and all(
                type(x) in (bool, int, str, float, SymInt, SymBool, SymStr, SymFloat) for x in out):
            # A tuple or list of plain values: each element is recorded, the length is this run's.
            outcome = {"ret": {"items": [x.r if isinstance(x, (SymInt, SymBool, SymStr, SymFloat)) else {"c": x}
                                         for x in out]}, "value": deep(out)}
        elif isinstance(out, SymList) and out.own:
            # A list the function built past a loop head: an array and a length, of any size.
            outcome = {"ret": {"list": [out.arr, ref(out.n)]}, "value": list(out.c)}
        else:
            outcome = {"ret": {"opaque": 1}, "value": deep(out)}
    except Unsupported as e:
        outcome = {"unsupported": str(e)}
    except RecursionError:
        outcome = {"unsupported": "recursion too deep to trace"}
    except BaseException as e:
        sys.settrace(None)
        tb = e.__traceback__
        while tb.tb_next and tb.tb_next.tb_frame.f_code.co_filename != __file__:
            tb = tb.tb_next
        outcome = {"fail": str(e) if isinstance(e, CallOutside) else type(e).__name__, "line": tb.tb_lineno % FAR}
        above = [c.__name__ for c in type(e).__mro__[1:] if c not in (BaseException, object)]
        if type(e).__module__ in OWN and above:
            outcome["extends"] = above
    WATCH[0] = False
    if REFUSED and "unsupported" not in outcome:
        outcome = {"unsupported": REFUSED[0]}          # the function caught the refusal and went on
    try:
        moved = sorted(k for k, (scope, key, v) in module_values.items()
                       if scope.get(key) is not v or repr(v) != before_call[k])
        if moved and "unsupported" not in outcome:
            outcome = {"unsupported": "the function changes the module-level value %s, so its result depends "
                                      "on earlier calls" % moved[0]}
        kept_after = look_at(kept)
        moved = sorted(k for k in kept if kept_before[k] != kept_after[k])
        if moved and "unsupported" not in outcome:
            outcome = {"unsupported": "something that %s keeps between calls (a default argument, an attribute or a shared "
                                      "object) and that a call changes, so the next call can give another result" % moved[0]}
    except Exception:
        outcome = {"unsupported": "a module-level value could not be compared after the call"}
    try:
        if WRITTEN[0] or (not plain and objects_changed()):
            outcome["written"] = True
    except Unsupported as e:
        outcome = {"unsupported": str(e)}
    json.dump({"events": EVENTS, "outcome": outcome}, report)


if __name__ == "__main__":
    main()
