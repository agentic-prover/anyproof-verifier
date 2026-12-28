"""AIR: the AnyProof intermediate representation and its reference semantics.

A function is a control-flow graph of basic blocks over typed variables and
an explicit heap of integer-indexed objects. Every source-level partial
operation (overflow, division by zero, out-of-range index, raised exception,
undefined behaviour, panic) is lowered to an explicit branch into a block
ending in a ``trap`` terminator, so IR expressions are total and pure.

Values are mathematical integers, booleans and object references. A variable
of a fixed-width type holds a mathematical integer inside that type's range;
wrap-around is an explicit ``wrap`` operation chosen by the language lowering.

Expressions are tuples:
    ('const', v) ('var', name)
    ('add', a, b) ('sub', a, b) ('mul', a, b) ('neg', a)
    ('fdiv', a, b) ('fmod', a, b)      floor division / modulus, b != 0
    ('tdiv', a, b) ('trem', a, b)      truncating division / remainder, b != 0
    ('wrap', width, signed, a)         reduce into the fixed-width range
    ('pow2', a)                        2**a for a >= 0
    ('bit', op, width, signed, a, b)   op in and|or|xor on in-range operands
    ('eq'|'ne'|'lt'|'le'|'gt'|'ge', a, b)
    ('and', a, b) ('or', a, b) ('not', a) ('implies', a, b) ('ite', c, a, b)
    ('load', key, ref, index) ('len', ref)          current heap
    ('oldload', key, ref, index) ('oldlen', ref)    heap at function entry
    ('forall'|'exists', name, lo, hi, body)         lo <= name < hi (specs)
Strings are immutable values of type str (sequences of code points):
    ('slen', s) ('sat', s, i)          length; the one-character string at 0 <= i < len
    ('scat', a, b) ('ssub', s, lo, n)  concatenation; n characters from lo, in range
    ('sin', a, b) ('spre', a, b) ('ssuf', a, b)   a occurs in / starts / ends b
    ('sidx', s, t)                     first index of t in s, or -1
    ('slt', a, b) ('sle', a, b)        order by code point
A dictionary is an object of type ref<map<K,V>>. Its presence bits live under
heap key 'mh:K:V' and its values under 'mv:K:V', both indexed by the key value.
Statements:
    ('assign', var, expr) ('store', key, ref, index, value)
    ('alloc', var, key, length)         fresh zero-filled object (an empty dictionary for 'mv:' keys)
    ('setlen', ref, expr)               the number of entries of a dictionary after an insertion
    ('call', var_or_None, callee, [args], line)
Terminators:
    ('goto', b) ('br', cond, b_true, b_false) ('ret', expr_or_None)
    ('trap', kind, line)
"""
from dataclasses import dataclass, field
import hashlib
import json

SEMANTICS_VERSION = "air-0.1"


@dataclass(frozen=True)
class Ty:
    kind: str  # int | bv | bool | ref | void | lit
    width: int = 0
    signed: bool = True
    elem: "Ty" = None
    parts: tuple = ()   # key and value types of a map

    @property
    def lo(self):
        return -(1 << (self.width - 1)) if self.signed else 0

    @property
    def hi(self):
        return (1 << (self.width - 1)) - 1 if self.signed else (1 << self.width) - 1

    @property
    def key(self):
        if self.kind == "bv":
            return ("i" if self.signed else "u") + str(self.width)
        if self.kind == "ref":
            return "ref<" + self.elem.key + ">"
        if self.kind == "map":
            return "map<%s>" % ",".join(p.key for p in self.parts)
        return self.kind

    def __str__(self):
        return self.key


INT = Ty("int")
BOOL = Ty("bool")
VOID = Ty("void")
LIT = Ty("lit")
OBJ = Ty("obj")     # a value the engine does not model: only its identity is known
STR = Ty("str")


def mapping(k, v, private=None):
    return Ty("ref", elem=Ty("map", parts=(k, v), elem=Ty(private) if private else None))


def map_keys(m):
    """Heap keys (presence, values) of a map type."""
    tail = "%s:%s" % (m.parts[0].key, m.parts[1].key)
    if m.elem is not None:
        tail += "@" + m.elem.kind       # a dictionary only this function can reach has a heap of its own
    return "mh:" + tail, "mv:" + tail


def is_map(ty):
    return ty is not None and ty.kind == "ref" and ty.elem.kind == "map"


def default(ty):
    return False if ty.kind == "bool" else "" if ty.kind == "str" else 0


def bv(width, signed=True):
    return Ty("bv", width, signed)


def ref(elem):
    return Ty("ref", elem=elem)


TRUE = ("const", True)
FALSE = ("const", False)


def C(v):
    return ("const", v)


def in_range(e, ty):
    return ("and", ("le", C(ty.lo), e), ("le", e, C(ty.hi)))


@dataclass
class Function:
    name: str
    lang: str
    params: list            # [(name, Ty)]
    ret: Ty
    vars: dict              # name -> Ty (params and locals)
    blocks: dict            # label -> [stmts, terminator]
    entry: str
    line: int = 0
    loop_lines: dict = field(default_factory=dict)   # head label -> source line
    assumptions: list = field(default_factory=list)
    elems: dict = field(default_factory=dict)        # heap key -> element Ty
    source: str = ""
    exclusive: list = field(default_factory=list)    # parameters that alias nothing
    opaque: list = field(default_factory=list)       # [(line, assumption)] for unmodelled operations
    explicit: list = field(default_factory=list)     # [(kind, line)] of raise/throw statements in the source

    def digest(self):
        body = json.dumps([self.name, self.lang, [(n, t.key) for n, t in self.params],
                           self.ret.key, sorted((k, v.key) for k, v in self.vars.items()),
                           sorted(self.blocks.items()), self.entry], default=str, sort_keys=True)
        return hashlib.sha256(body.encode()).hexdigest()


class Trap(Exception):
    def __init__(self, kind, line):
        self.kind, self.line = kind, line


class Undecided(Exception):
    pass


def tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def wrap(width, signed, a):
    a %= 1 << width
    return a - (1 << width) if signed and a >= 1 << (width - 1) else a


def new_heap():
    return {"len": {}, "el": {}, "next": 1}


def copy_heap(h):
    return {"len": dict(h["len"]), "el": {k: (dict(v) if isinstance(v, dict) else list(v)) for k, v in h["el"].items()},
            "next": h["next"]}


def ev(e, env, heap, old):
    k = e[0]
    if k == "const":
        return e[1]
    if k == "var":
        return env[e[1]]
    if k == "oldvar":
        return env["$old:" + e[1]]
    if k in ("and", "or", "implies", "ite"):
        a = ev(e[1], env, heap, old)
        if k == "and":
            return a and ev(e[2], env, heap, old)
        if k == "or":
            return a or ev(e[2], env, heap, old)
        if k == "implies":
            return (not a) or ev(e[2], env, heap, old)
        return ev(e[2], env, heap, old) if a else ev(e[3], env, heap, old)
    if k in ("forall", "exists"):
        lo, hi = ev(e[2], env, heap, old), ev(e[3], env, heap, old)
        if hi - lo > 50000:
            raise Undecided("quantifier range too large to enumerate")
        inner = dict(env)
        for i in range(lo, hi):
            inner[e[1]] = i
            v = ev(e[4], inner, heap, old)
            if k == "forall" and not v:
                return False
            if k == "exists" and v:
                return True
        return k == "forall"
    if k in ("load", "oldload"):
        h = heap if k == "load" else old
        r, i = ev(e[2], env, heap, old), ev(e[3], env, heap, old)
        cells = h["el"].get(r)
        if isinstance(cells, dict):
            if e[1].startswith("mh:"):
                return i in cells
            if i not in cells:
                raise Undecided("read of a missing dictionary key in a total context")
            return cells[i]
        if cells is None or not 0 <= i < len(cells):
            raise Undecided("read outside an object in a specification")
        return cells[i]
    if k in ("len", "oldlen"):
        h = heap if k == "len" else old
        r = ev(e[1], env, heap, old)
        cells = h["el"].get(r)
        return len(cells) if isinstance(cells, dict) else h["len"].get(r, 0)
    if k == "wrap":
        return wrap(e[1], e[2], ev(e[3], env, heap, old))
    if k == "bit":
        _, op, w, signed, a, b = e
        a, b = ev(a, env, heap, old) % (1 << w), ev(b, env, heap, old) % (1 << w)
        return wrap(w, signed, a & b if op == "and" else a | b if op == "or" else a ^ b)
    a = ev(e[1], env, heap, old)
    if k == "slen":
        return len(a)
    if k == "ssub":
        lo, n = ev(e[2], env, heap, old), ev(e[3], env, heap, old)
        if not (0 <= lo and 0 <= n and lo + n <= len(a)):
            raise Undecided("substring outside the string")
        return a[lo:lo + n]
    if k == "neg":
        return -a
    if k == "not":
        return not a
    if k == "pow2":
        if a < 0 or a > 4096:
            raise Undecided("pow2 exponent")
        return 1 << a
    b = ev(e[2], env, heap, old)
    if k == "sat":
        if not 0 <= b < len(a):
            raise Undecided("character index outside the string")
        return a[b]
    if k == "scat":
        return a + b
    if k == "sin":
        return a in b
    if k == "spre":
        return b.startswith(a)
    if k == "ssuf":
        return b.endswith(a)
    if k == "sidx":
        return a.find(b)
    if k == "slt":
        return a < b
    if k == "sle":
        return a <= b
    if k == "add":
        return a + b
    if k == "sub":
        return a - b
    if k == "mul":
        return a * b
    if k in ("fdiv", "fmod", "tdiv", "trem"):
        if b == 0:
            raise Undecided("division by zero in a total context")
        if k == "fdiv":
            return a // b
        if k == "fmod":
            return a % b
        return tdiv(a, b) if k == "tdiv" else a - b * tdiv(a, b)
    if k == "eq":
        return a == b
    if k == "ne":
        return a != b
    if k == "lt":
        return a < b
    if k == "le":
        return a <= b
    if k == "gt":
        return a > b
    if k == "ge":
        return a >= b
    raise ValueError("unknown expression " + str(k))


class OutOfFuel(Exception):
    pass


def run(module, name, args, heap, fuel=None, on_call=None):
    """Execute ``name`` on concrete arguments. Returns the result value.

    Raises Trap for abnormal termination and OutOfFuel when the step budget
    is exhausted. The heap is updated in place. ``on_call(callee, args, heap,
    line)`` is invoked before every call, so a contract checker can observe
    call sites.
    """
    fuel = fuel if fuel is not None else [400000]
    fn = module[name]
    env = {p: a for (p, _), a in zip(fn.params, args)}
    for v, t in fn.vars.items():
        if v not in env:
            env[v] = default(t)
    old = copy_heap(heap)
    label = fn.entry
    while True:
        stmts, term = fn.blocks[label]
        for st in stmts:
            fuel[0] -= 1
            if fuel[0] < 0:
                raise OutOfFuel()
            k = st[0]
            if k == "assign":
                env[st[1]] = ev(st[2], env, heap, old)
            elif k == "store":
                r, i, v = (ev(x, env, heap, old) for x in st[2:5])
                cells = heap["el"][r]
                if isinstance(cells, dict):
                    if st[1].startswith("mv:"):
                        cells[i] = v
                        heap["len"][r] = len(cells)
                    elif i not in cells:
                        raise Undecided("presence set for a key without a value")
                else:
                    cells[i] = v
            elif k == "setlen":
                r, n = ev(st[1], env, heap, old), ev(st[2], env, heap, old)
                if n != len(heap["el"][r]):
                    raise Undecided("the modelled dictionary size differs from the executed one")
            elif k == "alloc":
                n = ev(st[3], env, heap, old)
                if n > 1000000:
                    raise OutOfFuel()
                r = heap["next"]
                heap["next"] += 1
                heap["len"][r] = n
                heap["el"][r] = {} if st[2].startswith("mv:") else [False if st[2] == "bool" else 0] * n
                env[st[1]] = r
            elif k == "havoc":
                raise Undecided("an unmodelled operation cannot be executed")
            elif k == "assume":
                if not ev(st[1], env, heap, old):
                    raise Undecided("an assumption about an unmodelled value fails")
            elif k == "call":
                if st[2] not in module:
                    raise Undecided("call to a function that is not modelled")
                cargs = [ev(a, env, heap, old) for a in st[3]]
                if on_call:
                    on_call(st[2], cargs, heap, st[4])
                v = run(module, st[2], cargs, heap, fuel, on_call)
                if st[1]:
                    env[st[1]] = v
            else:
                raise ValueError("unknown statement " + str(k))
        fuel[0] -= 1
        if fuel[0] < 0:
            raise OutOfFuel()
        k = term[0]
        if k == "goto":
            label = term[1]
        elif k == "br":
            label = term[2] if ev(term[1], env, heap, old) else term[3]
        elif k == "ret":
            return None if term[1] is None else ev(term[1], env, heap, old)
        elif k == "trap":
            raise Trap(term[1], term[2])
        else:
            raise ValueError("unknown terminator " + str(k))
