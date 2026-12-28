"""Lowering from the structured source tree shared by all frontends to AIR.

The frontends only parse. All language semantics live here, selected by
``lang``: integer model, overflow behaviour, division, shifts, conversions,
indexing, evaluation order and the abnormal outcomes each operation can have.
Anything this module does not model raises ``Unsupported`` with a reason; it
never guesses.

Structured tree (tuples):
  expressions  ('num', v, Ty|None) ('bool', b) ('name', id) ('bin', op, l, r)
               ('un', op, e) ('cmp', op, l, r) ('and', l, r) ('or', l, r)
               ('cond', c, a, b) ('index', base, i) ('len', base)
               ('call', name, args) ('cast', Ty, e) ('method', name, recv, args)
               ('alloc', Ty elem, length)
  statements   ('decl', name, Ty|None, e|None, line)
               ('assign', target, e, line, compound)
               ('if', c, then, else, line)
               ('loop', cond|None, body, step, line, post_test)
               ('pyrange', var, lo, hi, step, body, line)
               ('each', var, seq, body, line)
               ('rsrange', var, lo, hi, inclusive, body, line)
               ('return', e|None, line) ('break', line) ('continue', line)
               ('expr', e, line) ('assert', e, line) ('raise', kind, line)
               ('block', stmts) ('unsupported', why, line)
"""
import builtins

from .ir import Ty, INT, BOOL, VOID, LIT, OBJ, STR, bv, ref, C, TRUE, FALSE, in_range, Function, is_map, map_keys

# Built-ins that do not modify their arguments. Each use is still recorded as an assumption.
PURE = {"print", "isinstance", "issubclass", "hasattr", "getattr", "callable", "str", "int", "float", "bool",
        "repr", "len", "range", "min", "max", "abs", "sorted", "sum", "any", "all", "enumerate", "zip", "type",
        "id", "hash", "round", "ord", "chr", "format", "tuple", "frozenset", "list", "dict", "set", "bytes",
        "divmod", "pow", "reversed", "iter", "map", "filter", "bin", "hex", "oct", "ascii", "isinstance"}
BOOLEAN = {"isinstance", "issubclass", "hasattr", "callable", "any", "all", "bool"}
BUILTINS = set(dir(builtins))
# str methods without arguments that cannot raise: a new str, or a bool.
STR_SAME = {"upper", "lower", "strip", "lstrip", "rstrip", "title", "capitalize", "casefold", "swapcase"}
STR_TEST = {"isdigit", "isalpha", "isspace", "isupper", "islower", "isalnum", "isdecimal", "isnumeric",
            "isidentifier", "istitle", "isascii", "isprintable"}
SCALARS = (INT, BOOL, STR)
READ_ONLY = {"len", "print", "sorted", "sum", "min", "max", "tuple", "set", "frozenset", "list", "any", "all",
             "enumerate", "zip", "str", "repr", "bool", "reversed"}


def tup(types):
    """A tuple display known at lowering time: it never reaches the IR as one value."""
    return Ty("tup", parts=tuple(types))


def effectful(tree):
    """Might evaluating this source expression run code that changes objects?"""
    if isinstance(tree, (tuple, list)):
        if tree and tree[0] in ("call", "opq", "mcall", "method", "alloc", "dict", "newmap"):
            return True
        return any(effectful(x) for x in tree)
    return False


def reads_heap(e):
    return isinstance(e, tuple) and (e[0] in ("load", "len") or any(reads_heap(x) for x in e[1:]))


def catches(types, name):
    """Does ``except types`` catch an exception of class ``name``? True, False,
    or None when the class relation cannot be read from the source."""
    if types is None:
        return True
    unknown = False
    raised = getattr(builtins, name, None)
    for t in types:
        if t == name or t == "BaseException":
            return True
        handler = getattr(builtins, t, None) if not t.startswith("?") else None
        if isinstance(raised, type) and isinstance(handler, type) and issubclass(handler, BaseException):
            if issubclass(raised, handler):
                return True
        else:
            unknown = True
    return None if unknown else False


# Stable facts about a value the engine does not model live in a map of their
# own, keyed by the value's identity and one of these slots. Any operation
# that may change objects forgets the whole map.
SLOT_TRUTH, SLOT_INT, SLOT_NONE, SLOT_NAMED = 0, 1, 2, 10
ATTR = "$attr"
FIX = "$fix"        # the same facts for parameters the function only tests: no call can reach them from here


class Retype(Exception):
    """A local holds values of more than one type: lower again with it untyped."""
    def __init__(self, name):
        self.name = name

I32, I64, U64 = bv(32), bv(64), bv(64, False)


class Unsupported(Exception):
    def __init__(self, why, line=0):
        super().__init__(why)
        self.why, self.line = why, line


LANG_ASSUMPTIONS = {
    "python": ["CPython semantics for built-in int, bool, str, tuple, dict and list values of exactly those types",
               "a parameter annotated int, bool, str, list[...] or dict[...] holds a value of exactly that type",
               "str values contain only code points up to U+2FFFF, the solver's alphabet",
               "an unchanged object gives the same truth value, attribute and None test each time it is asked, "
               "until a call or an assignment through an object intervenes",
               "names len, range, abs, min and max refer to the built-ins",
               "sufficient memory and recursion depth"],
    "c": ["LP64 data model: int is 32 bits, long and long long are 64 bits, two's complement",
          "conversion of an out-of-range value to a signed type wraps (implementation-defined)",
          "right shift of a negative value is arithmetic (implementation-defined)",
          "len(p) is the number of initialised elements validly accessible from pointer p; negative offsets are not modelled",
          "objects of different element types do not overlap"],
    "cpp": ["LP64 data model: int is 32 bits, long and long long are 64 bits, two's complement",
            "signed left-shift overflow is treated as undefined (pre-C++20 rule)",
            "right shift of a negative value is arithmetic",
            "len(p) is the number of initialised elements validly accessible from p; std::vector follows the standard contract",
            "objects of different element types do not overlap"],
    "java": ["Java Language Specification semantics for int, long, short, byte, char, boolean and primitive arrays",
             "the program compiles (definite assignment and typing are enforced by javac)",
             "no concurrent modification of the arrays"],
    "rust": ["the program compiles (types and borrows are checked by rustc; &mut parameters do not alias other parameters)",
             "arithmetic overflow is reported as a panic obligation, so a proof holds with and without overflow checks",
             "usize is 64 bits"],
}


def fold(e):
    k = e[0]
    if k in ("le", "lt", "ge", "gt", "eq", "ne") and e[1][0] == "const" and e[2][0] == "const":
        a, b = e[1][1], e[2][1]
        return C({"le": a <= b, "lt": a < b, "ge": a >= b, "gt": a > b, "eq": a == b, "ne": a != b}[k])
    if k == "and":
        if e[1] == TRUE:
            return e[2]
        if e[2] == TRUE:
            return e[1]
        if FALSE in (e[1], e[2]):
            return FALSE
    if k == "not" and e[1][0] == "const":
        return C(not e[1][1])
    if k in ("add", "sub", "mul") and e[1][0] == "const" and e[2][0] == "const":
        a, b = e[1][1], e[2][1]
        return C(a + b if k == "add" else a - b if k == "sub" else a * b)
    if k == "neg" and e[1][0] == "const":
        return C(-e[1][1])
    return e


def AND(a, b):
    return fold(("and", a, b))


def rng(e, ty):
    return AND(fold(("le", C(ty.lo), e)), fold(("le", e, C(ty.hi))))


class Lowerer:
    def __init__(self, fs, sigs, lang, forced=()):
        self.fs, self.sigs, self.lang = fs, sigs, lang
        self.forced, self.opq, self.nonbool = set(forced), [], False
        self.explicit = set()
        self.tries, self.finals, self.caught = [], [], []
        self.constants, self.slots = {}, {}
        self.f, self.fixed = fs, set(fs.get("fixed", ())) if lang == "python" else set()
        self.floats = set(fs.get("floats", ()))
        self.tuples = dict(fs.get("tuples", {})) if lang == "python" else {}
        self.private, self.making = set(fs.get("private", ())) if lang == "python" else set(), None
        self.lists = set(fs.get("lists", ())) if lang == "python" else set()
        if READ_ONLY & (set(sigs) | set(fs.get("locals", ())) | {p for p, _ in fs["params"]}):
            self.private, self.lists = set(), set()     # a read-only built-in is redefined: assume nothing
        self.blocks, self.n, self.vars = {}, 0, {}
        self.scopes, self.loops, self.loop_lines = [{}], [], {}
        self.flagged, self.flag_reads, self.elems = set(), set(), {}
        self.tmpn = 0
        self.line = fs["line"]
        self.cur = self.entry = self.new()

    # ---- blocks ----
    def new(self):
        lab = "b%d" % self.n
        self.n += 1
        self.blocks[lab] = [[], None]
        return lab

    def emit(self, st):
        self.blocks[self.cur][0].append(st)

    def term(self, t):
        if self.blocks[self.cur][1] is None:
            self.blocks[self.cur][1] = t

    def jump(self, lab):
        self.term(("goto", lab))
        self.cur = lab

    def dead(self):
        self.cur = self.new()

    def guard(self, ok, kind):
        ok = fold(ok)
        if ok == TRUE:
            return
        t, c = self.new(), self.new()
        here, self.cur = self.cur, t
        self.fail(kind)
        self.cur = here
        self.term(("br", ok, c, t))
        self.cur = c

    def fail(self, kind):
        """End the current block with failure ``kind``. Inside a try body an
        exception goes to the first handler that catches it; when the source
        does not settle whether a handler applies, both outcomes are kept."""
        name = kind[6:] if kind.startswith("raise:") else None
        if name is not None:
            for frame in reversed(self.tries):
                for types, label, info in frame:
                    m = catches(types, name)
                    if m is False:
                        continue
                    # Remember which exception arrives, for a bare ``raise`` in the handler.
                    if kind not in info["kinds"]:
                        info["kinds"].append(kind)
                    self.emit(("assign", info["var"], C(info["kinds"].index(kind) + 1)))
                    if m is True:
                        self.term(("goto", label))
                        return
                    c = self.tmp(BOOL)
                    self.emit(("havoc", c, False))
                    nxt = self.new()
                    self.term(("br", ("var", c), label, nxt))
                    self.cur = nxt
        self.term(("trap", kind, self.line))

    def run_finals(self, loop_depth=None):
        """Lower the enclosing finally blocks before leaving them by return,
        break or continue. Each runs outside its own try."""
        finals, tries = self.finals, self.tries
        for i in range(len(finals) - 1, -1, -1):
            body, loops, depth = finals[i]
            if loop_depth is not None and loops < loop_depth:
                break
            self.finals, self.tries = finals[:i], tries[:depth]
            self.stmts(body)
        self.finals, self.tries = finals, tries

    def tmp(self, ty, prefix="$t"):
        self.tmpn += 1
        name = "%s%d" % (prefix, self.tmpn)
        self.vars[name] = ty
        return name

    def bad(self, why):
        raise Unsupported(why, self.line)

    def opaque(self, assumption, heap=False, ty=OBJ):
        """An arbitrary value of type ty from an operation that is not modelled.
        The assumption under which this is faithful is recorded, never dropped."""
        handled = bool(assumption) and bool(self.tries)
        if handled:
            assumption += ", or raises only what the enclosing try handles"
        if assumption and (self.line, assumption) not in self.opq:
            self.opq.append((self.line, assumption))
        t = self.tmp(ty)
        self.emit(("havoc", t, bool(heap)))
        if handled:
            # The operation may raise instead: control may reach any enclosing handler.
            for frame in reversed(self.tries):
                for _, label, info in frame:
                    c = self.tmp(BOOL)
                    self.emit(("assign", info["var"], C(0)))
                    self.emit(("havoc", c, False))
                    nxt = self.new()
                    self.term(("br", ("var", c), label, nxt))
                    self.cur = nxt
        return ("var", t), ty

    def floaty(self, e):
        """The source expression may be a float: it is never assumed to be an int."""
        k = e[0]
        if k == "name":
            return e[1] in self.floats
        if k == "constobj":
            return e[1].startswith("float:")
        if k == "bin":
            return e[1] == "/" or self.floaty(e[2]) or self.floaty(e[3])
        if k == "un":
            return self.floaty(e[2])
        return k == "call" and e[1] == "float"

    def view(self, e, slot, ty, assumption):
        """A fact about an unmodelled value that stays the same until something
        may change objects: its truth value, its integer value, an attribute."""
        key = ATTR
        if slot < SLOT_NAMED and e[0] == "var" and e[1] in self.fixed:
            key = FIX
            note = (self.f.get("line", 0), "parameter %s keeps its truth value, None test and int value during the call; "
                                    "this function only tests it and never passes it on" % e[1])
            if note not in self.opq:
                self.opq.append(note)
        self.elems[key] = INT
        t, _ = self.opaque(assumption, ty=ty)
        cell = ("load", key, e, C(slot))
        self.emit(("assume", ("eq", t, ("ne", cell, C(0))) if ty == BOOL else ("eq", t, cell)))
        return t

    def box(self, e):
        """An int stored in an untyped variable keeps its value and truth."""
        self.elems[ATTR] = INT
        o, _ = self.opaque(None)
        self.emit(("store", ATTR, o, C(SLOT_INT), e))
        self.emit(("store", ATTR, o, C(SLOT_TRUTH), ("ite", ("ne", e, C(0)), C(1), C(0))))
        self.emit(("store", ATTR, o, C(SLOT_NONE), C(0)))
        return o

    def retype(self, name):
        if name in self.forced:
            self.bad("variable %s cannot be given a single type" % name)
        raise Retype(name)

    # ---- names ----
    def declare(self, name, ty):
        ir = name
        k = 0
        while ir in self.vars:
            k += 1
            ir = "%s$%d" % (name, k)
        self.vars[ir] = ty
        self.scopes[-1][name] = ir
        return ir

    def lookup(self, name):
        for sc in reversed(self.scopes):
            if name in sc:
                return sc[name]
        return None

    def heap_key(self, elem):
        if elem.kind not in ("int", "bv", "bool"):
            self.bad("arrays of %s elements" % elem)
        self.elems[elem.key] = elem
        return elem.key

    # ---- conversions ----
    def resolve(self, e, ty, to):
        """Fix the type of an integer literal or a not-yet-typed Rust variable."""
        if ty != LIT:
            return e, ty
        if to.kind != "bv":
            self.bad("integer literal used where %s is expected" % to)
        if e[0] == "const":
            if not to.lo <= e[1] <= to.hi:
                self.bad("literal %d does not fit %s" % (e[1], to))
            return e, to
        if e[0] == "var" and self.vars.get(e[1]) == LIT:
            self.vars[e[1]] = to
            return e, to
        self.bad("cannot determine the integer type here; add a type annotation")

    def convert(self, e, ty, to, explicit=False):
        if ty == LIT:
            e, ty = self.resolve(e, ty, to)
        if ty == to:
            return e
        L = self.lang
        if ty.kind == "tup" and to != OBJ:
            self.bad("a tuple used where %s is expected" % to)
        if L == "python" and ty == OBJ and to == STR:
            return self.opaque("the value used here is a str", ty=STR)[0]
        if L == "python" and is_map(to) and (ty == OBJ or is_map(ty)):
            self.reg(to)
            return self.opaque("the value used here is a dict of the annotated type, with entries of its own", ty=to)[0]
        if L == "python" and to == OBJ:
            # A list keeps its identity. Other values become unknown; nothing is assumed.
            return e if ty.kind == "ref" else self.box(e) if ty == INT else self.opaque(None)[0]
        if L == "python" and ty == OBJ:
            if to == INT:
                return self.view(e, SLOT_INT, INT, "the value used here is an int")
            if to.kind == "bool":
                return self.opaque("the value used here is a bool", ty=to)[0]
            self.bad("an untyped value used where a typed list is expected")
        if to == LIT:
            self.bad("cannot determine the integer type here; add a type annotation")
        if ty.kind == "bool" and to.kind == "bv" and (L in ("c", "cpp") or (L == "rust" and explicit)):
            return ("ite", e, C(1), C(0))
        if ty.kind == "bv" and to.kind == "bool" and L in ("c", "cpp"):
            return ("ne", e, C(0))
        if ty.kind == "bv" and to.kind == "bv":
            if to.lo <= ty.lo and ty.hi <= to.hi:
                if L == "rust" and not explicit:
                    self.bad("mismatched integer types %s and %s" % (ty, to))
                return e
            if L in ("c", "cpp") or explicit:
                return fold(("wrap", to.width, to.signed, e)) if e[0] != "const" else C(_wrap(to, e[1]))
            self.bad("implicit narrowing from %s to %s" % (ty, to))
        if ty.kind == "ref" and to.kind == "ref" and ty.elem == to.elem:
            return e
        self.bad("conversion from %s to %s" % (ty, to))

    def promote(self, e, ty):
        L = self.lang
        if L in ("c", "cpp"):
            if ty.kind == "bool":
                return ("ite", e, C(1), C(0)), I32
            if ty.kind == "bv" and ty.width < 32:
                return e, I32
        if L == "java" and ty.kind == "bv" and ty.width < 32:
            return e, I32
        return e, ty

    def unify(self, a, ta, b, tb):
        L = self.lang
        if L == "python":
            if ta != INT or tb != INT:
                self.bad("arithmetic on %s and %s" % (ta, tb))
            return a, b, INT
        if ta == LIT and tb == LIT:
            if a[0] == "const" and b[0] == "const":
                return a, b, LIT
            self.bad("cannot determine the integer type here; add a type annotation")
        if ta == LIT:
            a, ta = self.resolve(a, ta, tb)
        if tb == LIT:
            b, tb = self.resolve(b, tb, ta)
        a, ta = self.promote(a, ta)
        b, tb = self.promote(b, tb)
        if ta.kind != "bv" or tb.kind != "bv":
            self.bad("arithmetic on %s and %s" % (ta, tb))
        if ta == tb:
            return a, b, ta
        if L == "rust":
            self.bad("mismatched integer types %s and %s" % (ta, tb))
        if L == "java":
            return a, b, I64
        if ta.signed == tb.signed:
            t = ta if ta.width >= tb.width else tb
        else:
            u, s = (ta, tb) if not ta.signed else (tb, ta)
            t = bv(u.width, False) if u.width >= s.width else s
        return self.convert(a, ta, t), self.convert(b, tb, t), t

    # ---- arithmetic ----
    def overflow(self, m, t):
        """Result of an arithmetic operation with mathematical value m in type t."""
        L = self.lang
        if L == "python":
            return m
        if m[0] == "const" and t == LIT:
            return m
        if L == "java" or (L in ("c", "cpp") and not t.signed):
            return ("wrap", t.width, t.signed, m)
        self.guard(rng(m, t), "ub:signed-overflow" if L in ("c", "cpp") else "panic:overflow")
        return m

    def arith(self, op, a, ta, b, tb):
        L = self.lang
        if op in ("<<", ">>", ">>>"):
            return self.shift(op, a, ta, b, tb)
        a, b, t = self.unify(a, ta, b, tb)
        if op in ("+", "-", "*"):
            m = fold(({"+": "add", "-": "sub", "*": "mul"}[op], a, b))
            return self.overflow(m, t), t
        if op in ("/", "//", "%"):
            if L == "python":
                self.guard(("ne", b, C(0)), "raise:ZeroDivisionError")
                if op == "/":
                    # int / int is a float: its value is not modelled, and a huge quotient overflows.
                    return self.opaque("the quotient at this line fits a float")
                return (("fdiv" if op == "//" else "fmod"), a, b), t
            if op == "//":
                self.bad("operator //")
            if t == LIT:
                self.bad("cannot determine the integer type here; add a type annotation")
            self.guard(("ne", b, C(0)), {"c": "ub:division-by-zero", "cpp": "ub:division-by-zero",
                                         "java": "throw:ArithmeticException", "rust": "panic:division-by-zero"}[L])
            if t.signed and L != "java":
                self.guard(("not", ("and", ("eq", a, C(t.lo)), ("eq", b, C(-1)))),
                           "ub:signed-overflow" if L in ("c", "cpp") else "panic:overflow")
            if op == "/":
                q = ("tdiv", a, b)
                return (("wrap", t.width, t.signed, q) if L == "java" else q), t
            return ("trem", a, b), t
        if op in ("&", "|", "^"):
            if L == "python" or t == LIT:
                self.bad("bitwise operator %s on unbounded integers" % op)
            return ("bit", {"&": "and", "|": "or", "^": "xor"}[op], t.width, t.signed, a, b), t
        self.bad("operator " + op)

    def shift(self, op, a, ta, b, tb):
        L = self.lang
        if L == "python":
            if ta != INT or tb != INT or b[0] != "const" or not 0 <= b[1] <= 256:
                self.bad("shift by a non-constant amount on unbounded integers")
            return ((("mul" if op == "<<" else "fdiv"), a, C(1 << b[1]))), INT
        if ta == LIT:
            a, ta = self.resolve(a, ta, I32) if L != "rust" else self.bad("shift of an untyped literal")
        if tb == LIT:
            if b[0] != "const":
                self.bad("cannot determine the integer type here; add a type annotation")
            tb = I32
        a, t = self.promote(a, ta)
        b, tb = self.promote(b, tb)
        if t.kind != "bv" or tb.kind != "bv":
            self.bad("shift on %s and %s" % (t, tb))
        w = t.width
        if L == "java":
            b = ("fmod", b, C(w))
        else:
            self.guard(AND(fold(("le", C(0), b)), fold(("lt", b, C(w)))),
                       "ub:shift-out-of-range" if L in ("c", "cpp") else "panic:shift-overflow")
        p = C(1 << b[1]) if b[0] == "const" and 0 <= b[1] < w else ("pow2", b)
        if op == "<<":
            m = ("mul", a, p)
            if L in ("c", "cpp") and t.signed:
                self.guard(AND(("ge", a, C(0)), rng(m, t)), "ub:signed-shift-overflow")
                return m, t
            return ("wrap", w, t.signed, m), t
        if op == ">>>":
            if L != "java":
                self.bad("operator >>>")
            return ("wrap", w, True, ("fdiv", ("wrap", w, False, a), p)), t
        return ("fdiv", a, p), t

    # ---- expressions ----
    def boolean(self, e, ty):
        if ty.kind == "bool":
            return e
        L = self.lang
        if L in ("c", "cpp") and ty.kind == "bv":
            return ("ne", e, C(0))
        if L == "python" and ty == INT:
            return ("ne", e, C(0))
        if L == "python" and ty.kind == "ref":
            return ("ne", ("len", e), C(0))
        if L == "python" and ty == STR:
            return ("ne", ("slen", e), C(0))
        if ty.kind == "tup":
            return C(len(ty.parts) > 0)
        if L == "python" and ty == OBJ:
            return self.view(e, SLOT_TRUTH, BOOL, "the truth test raises nothing and modifies no list")
        self.bad("%s used as a condition" % ty)

    def count(self, e, kinds, skip_calls=False):
        if isinstance(e, list):
            return sum(self.count(x, kinds, skip_calls) for x in e)
        if not isinstance(e, tuple) or not e or not isinstance(e[0], str):
            return 0
        if skip_calls and e[0] == "call":
            return 0
        return (e[0] in kinds) + sum(self.count(x, kinds, skip_calls) for x in e[1:] if isinstance(x, (tuple, list)))

    def has_call(self, e):
        return self.count(e, ("call", "alloc")) > 0

    def order(self, *es):
        """C and C++ leave operand evaluation order unspecified: allow at most
        one call per full expression, with no heap read outside its arguments."""
        if self.lang not in ("c", "cpp"):
            return
        es = [e for e in es if e is not None]
        calls = self.count(es, ("call",))
        if calls > 1 or (calls == 1 and self.count(es, ("index", "method", "len"), skip_calls=True)):
            self.bad("call combined with other calls or memory reads: evaluation order is unspecified")

    def read(self, name):
        if name in self.tuples:
            parts = []
            for i in range(self.tuples[name]):
                if self.lookup("%s#%d" % (name, i)) is None:
                    self.bad("local %s is read before the engine has seen an assignment to it" % name)
                parts.append(self.read("%s#%d" % (name, i)))
            return ("$tuple", tuple(parts)), tup(t for _, t in parts)
        ir = self.lookup(name)
        if ir is None and self.lang == "python":
            if name in self.fs.get("locals", ()):
                self.bad("local %s is read before the engine has seen an assignment to it" % name)
            known = name in self.sigs or name in BUILTINS
            return self.opaque(None if known else "the global name %s is defined" % name)
        if ir is None:
            self.bad("name %s is not a parameter or local variable" % name)
        if ir in self.flagged:
            self.flag_reads.add(ir)
            self.guard(("var", "$def_" + ir), "raise:UnboundLocalError" if self.lang == "python" else "ub:uninitialized-read")
        return ("var", ir), self.vars[ir]

    def hold(self, e, ty):
        """Fix the value of an expression that reads the heap before later code runs."""
        if ty.kind == "tup" or not reads_heap(e):
            return e
        t = self.tmp(ty)
        self.emit(("assign", t, e))
        return ("var", t)

    def seq(self, trees):
        """Evaluate operands in order. A value that reads the heap is fixed before
        a later operand that may change objects is evaluated."""
        out = []
        for i, tree in enumerate(trees):
            v, ty = self.expr(tree)
            if any(effectful(x) for x in trees[i + 1:]):
                v = self.hold(v, ty)
            out.append((v, ty))
        return out

    def reg(self, ty):
        """Register the heap keys of a sequence or dictionary type."""
        if is_map(ty):
            has, val = map_keys(ty.elem)
            self.elems[has], self.elems[val] = BOOL, ty.elem.parts[1]
            return has, val
        return self.heap_key(ty.elem)

    def int_index(self, i, ti):
        if ti == OBJ:
            i, ti = self.convert(i, ti, INT), INT
        if ti != INT:
            self.bad("index of type %s" % ti)
        return i

    def equal(self, a, ta, b, tb):
        """a == b as an exact condition, or None when a value is not modelled."""
        if ta.kind == "tup" or tb.kind == "tup":
            if ta.kind != tb.kind:
                return FALSE if {ta, tb} & set(SCALARS) else None
            if len(ta.parts) != len(tb.parts):
                return FALSE
            out = TRUE
            for (x, tx), (y, ty) in zip(a[1], b[1]):
                part = self.equal(x, tx, y, ty)
                if part is None:
                    return None
                out = AND(out, part)
            return out
        if ta not in SCALARS or tb not in SCALARS:
            return None
        if ta == tb:
            return fold(("eq", a, b))
        if STR in (ta, tb):
            return FALSE
        num = lambda x, t: ("ite", x, C(1), C(0)) if t == BOOL else x
        return ("eq", num(a, ta), num(b, tb))

    def pick(self, parts, i):
        """Element i of a tuple display, after the range check."""
        n = len(parts)
        self.guard(AND(fold(("le", C(-n), i)), fold(("lt", i, C(n)))), "raise:IndexError")
        if n == 0:
            return self.opaque(None)
        if i[0] == "const":
            return parts[i[1] % n] if -n <= i[1] < n else parts[0]
        types = {t for _, t in parts}
        if len(types) > 1 or next(iter(types)).kind == "tup":
            parts = [(self.convert(v, t, OBJ), OBJ) for v, t in parts]
        j = ("ite", ("lt", i, C(0)), ("add", i, C(n)), i)
        out = parts[-1][0]
        for k in range(n - 2, -1, -1):
            out = ("ite", ("eq", j, C(k)), parts[k][0], out)
        return out, parts[0][1]

    def new_map(self, ty):
        has, val = self.reg(ty)
        t = self.tmp(ty)
        self.emit(("alloc", t, val, C(0)))
        return ("var", t)

    def map_put(self, r, ty, k, v):
        has, val = self.reg(ty)
        n = self.tmp(INT)
        self.emit(("assign", n, ("ite", ("load", has, r, k), ("len", r), ("add", ("len", r), C(1)))))
        self.emit(("store", val, r, k, v))
        self.emit(("store", has, r, k, TRUE))
        self.emit(("setlen", r, ("var", n)))

    def subscript(self, r, tr, idx):
        """Reads of str, tuple and dict values. Returns None for anything else."""
        if tr.kind == "tup":
            i, ti = self.expr(idx)
            return self.pick(r[1], self.int_index(i, ti))
        if tr == STR:
            i, ti = self.expr(idx)
            i, n = self.int_index(i, ti), ("slen", r)
            self.guard(AND(("le", ("neg", n), i), ("lt", i, n)), "raise:IndexError")
            return ("sat", r, i if i[0] == "const" and i[1] >= 0 else ("ite", ("lt", i, C(0)), ("add", i, n), i)), STR
        if is_map(tr):
            kt, vt = tr.elem.parts
            k, tk = self.expr(idx)
            if tk == OBJ:
                k, tk = self.convert(k, tk, kt), kt
            if tk != kt:
                return self.opaque("the subscript at this line raises nothing and modifies no list")
            has, val = self.reg(tr)
            k = self.hold(k, kt)
            self.guard(("load", has, r, k), "raise:KeyError")
            return ("load", val, r, k), vt
        return None

    def element(self, base, idx, pre=None):
        """Checked element address: returns (key, ref, index, elem type)."""
        L = self.lang
        r, tr = pre or self.expr(base)
        if L == "python" and tr.kind != "ref":
            i, ti = self.expr(idx)
            return None, r, i, OBJ
        if tr.kind != "ref":
            self.bad("indexing a value of type %s" % tr)
        i, ti = self.expr(idx)
        n = ("len", r)
        if L == "python":
            i = self.int_index(i, ti)
            self.guard(AND(("le", ("neg", n), i), ("lt", i, n)), "raise:IndexError")
            i = i if i[0] == "const" and i[1] >= 0 else ("ite", ("lt", i, C(0)), ("add", i, n), i)
        else:
            if L == "rust":
                i = self.convert(i, ti, U64)
            elif ti == LIT or ti.kind != "bv":
                i, ti = self.resolve(i, ti, I32) if ti == LIT else self.bad("index of type %s" % ti)
            if L == "java":
                self.guard(("ne", r, C(0)), "throw:NullPointerException")
            self.guard(AND(fold(("le", C(0), i)), ("lt", i, n)),
                       {"c": "ub:out-of-bounds", "cpp": "ub:out-of-bounds", "rust": "panic:index-out-of-bounds",
                        "java": "throw:ArrayIndexOutOfBoundsException"}[L])
        return self.heap_key(tr.elem), r, i, tr.elem

    def expr(self, e):
        k, L = e[0], self.lang
        if k == "num":
            if e[2] is not None:
                return C(e[1]), e[2]
            if L == "python":
                return C(e[1]), INT
            if L == "rust":
                return C(e[1]), LIT
            if L == "java":
                if not -(1 << 31) <= e[1] <= (1 << 31):
                    self.bad("integer literal out of range")
                return C(e[1]), I32
            return C(e[1]), (I32 if e[1] <= I32.hi else I64 if e[1] <= I64.hi else U64)
        if k == "bool":
            return C(e[1]), BOOL
        if k == "name":
            return self.read(e[1])
        if k == "str":
            return C(e[1]), STR
        if k == "tuple":
            vals = [self.expr(x) for x in e[1]]
            vals = [(self.hold(v, t), t) for v, t in vals]
            return ("$tuple", tuple(vals)), tup(t for _, t in vals)
        if k == "list":
            for x in e[1]:
                self.expr(x)
            return self.opaque(None)        # a new list: building it cannot fail; its contents are not modelled
        if k == "fstr":
            types = [t for _, t in self.seq(e[1])]
            sure = e[2] and all(t in (STR, BOOL) for t in types)
            return self.opaque(None if sure else "string formatting raises nothing and modifies no list", ty=STR)
        if k in ("and", "or") and L == "python":
            return self.short(e)
        if k == "newmap":
            ty = ref(Ty("map", parts=e[1].elem.parts, elem=Ty(self.making) if self.making else None))
            return self.new_map(ty), ty
        if k == "dict":
            pairs = []
            for a, b in e[1]:
                ka, ta = self.expr(a)
                kb, tb = self.expr(b)
                pairs.append((self.hold(ka, ta), ta, self.hold(kb, tb), tb))
            kts, vts = {p[1] for p in pairs}, {p[3] for p in pairs}
            if len(kts) != 1 or len(vts) != 1 or not kts <= {INT, STR} or not vts <= set(SCALARS):
                # Building a dict fails only on an unhashable key: int, bool and str keys cannot.
                return self.opaque(None if kts <= set(SCALARS) else e[2] + " raises nothing and modifies no list")
            ty = ref(Ty("map", parts=(pairs[0][1], pairs[0][3]), elem=Ty(self.making) if self.making else None))
            d = self.new_map(ty)
            for ka, _, kb, _ in pairs:
                self.map_put(d, ty, ka, kb)
            return d, ty
        if k == "in":
            x, tx = self.expr(e[1])
            x = self.hold(x, tx)
            c, tc = self.expr(e[2])
            res = None
            if tc.kind == "tup":
                parts = [self.equal(x, tx, p, tp) for p, tp in c[1]]
                if None not in parts:
                    res = FALSE
                    for part in reversed(parts):
                        res = part if res == FALSE else TRUE if part == TRUE else res if part == FALSE else ("or", part, res)
            elif tc == STR and tx == STR:
                res = ("sin", x, c)
            elif is_map(tc) and tx == tc.elem.parts[0]:
                res = ("load", self.reg(tc)[0], c, x)
            elif tc.kind == "ref" and not is_map(tc) and tx == tc.elem and tx in (INT, BOOL):
                q = "$q%d" % len(self.blocks)
                res = ("exists", q, C(0), ("len", c), ("eq", ("load", self.heap_key(tc.elem), c, ("var", q)), x))
            if res is None:
                res, _ = self.opaque("comparison %s raises nothing and modifies no list" % e[4], ty=BOOL)
            return (fold(("not", res)) if e[3] else res), BOOL
        if k == "slice":
            r, tr = self.expr(e[1])
            given = iter(self.seq([b for b in e[2:4] if b is not None]))
            bounds = [None if b is None else next(given) for b in e[2:4]]
            if tr == STR and all(b is None or b[1] == INT for b in bounds):
                n = ("slen", r)

                def clamp(b, default):
                    if b is None:
                        return default
                    t = self.tmp(INT)
                    x = b[0]
                    self.emit(("assign", t, ("ite", ("lt", x, C(0)),
                                             ("ite", ("lt", ("add", x, n), C(0)), C(0), ("add", x, n)),
                                             ("ite", ("gt", x, n), n, x))))
                    return ("var", t)

                lo, hi = clamp(bounds[0], C(0)), clamp(bounds[1], n)
                return ("ssub", r, lo, ("ite", ("gt", hi, lo), ("sub", hi, lo), C(0))), STR
            return self.opaque("slice %s raises nothing and modifies no list" % e[4], ty=STR if tr == STR else OBJ)
        if k == "mcall" and e[1] == "append" and len(e[3]) == 1 and self.own_list(e[2]):
            self.expr(e[3][0])
            n = self.read(e[2][1] + ".len")[0]
            self.emit(("assign", n[1], ("add", n, C(1))))
            return self.expr(("constobj", "NoneType:None"))
        if k == "mcall":
            _, name, recv, args, text = e
            r, tr = self.expr(recv)
            r = self.hold(r, tr)
            vals = self.seq(args)
            tys = [t for _, t in vals]
            if tr == STR:
                if name in ("startswith", "endswith") and tys == [STR]:
                    return ("spre" if name == "startswith" else "ssuf", vals[0][0], r), BOOL
                if name == "find" and tys == [STR]:
                    return ("sidx", r, vals[0][0]), INT
                if name in ("find", "rfind", "index", "rindex", "count") and tys and tys[0] == STR:
                    # Only the range of the result is modelled: a position in the string, or -1 from find.
                    plain = all(t == INT for t in tys[1:])
                    n, _ = self.opaque(None if plain and name in ("find", "rfind", "count") else
                                       "call to %s %s" % (text, "raises nothing" if plain else "returns normally"),
                                       heap=not plain, ty=INT)
                    low = -1 if name in ("find", "rfind") else 0
                    self.emit(("assume", ("and", ("le", C(low), n), ("le", n, ("slen", r)))))
                    return n, INT
                if not args and name in STR_SAME:
                    return self.opaque(None, ty=STR)
                if not args and name in STR_TEST:
                    return self.opaque(None, ty=BOOL)
                if all(t in SCALARS for t in tys):
                    return self.opaque("call to %s raises nothing" % text)
            if is_map(tr) and name == "get" and tys and tys[0] == tr.elem.parts[0]:
                has, val = self.reg(tr)
                key = vals[0][0]
                if len(tys) == 2 and tys[1] == tr.elem.parts[1]:
                    return ("ite", ("load", has, r, key), ("load", val, r, key), vals[1][0]), tys[1]
                if len(tys) <= 2:
                    return self.opaque(None)
            return self.opaque("call to %s returns normally" % text, heap=True)
        if k == "constobj":
            # A constant of a type the engine does not model: a fixed identity, nothing else.
            return C(-1 - self.constants.setdefault(e[1], len(self.constants))), OBJ
        if k == "attr":
            v, tv = self.expr(e[1])
            text = "attribute .%s exists and reading it changes nothing" % e[2]
            if tv != OBJ:
                return self.opaque(text)
            slot = SLOT_NAMED + self.slots.setdefault(e[2], len(self.slots))
            return self.view(v, slot, OBJ, text), OBJ
        if k == "isnone":
            v, tv = self.expr(e[1])
            if e[1][0] == "constobj":
                return C(e[1][1].startswith("NoneType:") != e[2]), BOOL
            if tv != OBJ:
                return C(bool(e[2])), BOOL      # a value of a declared type is not None
            t = self.view(v, SLOT_NONE, BOOL, None)
            return (("not", t) if e[2] else t), BOOL
        if k == "opq":
            _, what, subs, raises, heap, res = e
            for sub in subs:
                self.expr(sub)
            text = None
            if raises:
                text = what + (" returns normally" if heap else " raises nothing and modifies no list")
            return self.opaque(text, heap, BOOL if res == "bool" else STR if res == "str" else OBJ)
        if k == "bin":
            (a, ta), (b, tb) = self.seq([e[2], e[3]])
            if L == "python" and STR in (ta, tb):
                if e[1] == "+" and ta == tb:
                    return ("scat", a, b), STR
                if e[1] == "+" and {ta, tb} <= set(SCALARS):
                    self.guard(FALSE, "raise:TypeError")
                    return self.opaque(None, ty=STR)
                if e[1] == "*" and {ta, tb} == {STR, INT}:
                    return self.opaque(None, ty=STR)        # repetition cannot raise; its value is not modelled
                if e[1] == "%" and ta == STR:
                    return self.opaque("string formatting raises nothing and modifies no list", ty=STR)
            if L == "python" and {ta, tb} == {INT, OBJ} and "constobj" not in (e[2][0], e[3][0]) \
                    and not (e[1] == "%" and ta == OBJ) and not self.floaty(e[2]) and not self.floaty(e[3]):
                # One operand is an int: treat the other as an int too, as a stated assumption.
                a, b = self.convert(a, ta, INT), self.convert(b, tb, INT)
                ta = tb = INT
            if L == "python" and (ta != INT or tb != INT):
                if e[1] in ("/", "//") and tb == INT:
                    # Every numeric type raises on an int divisor of zero. The left operand is
                    # unknown, so a hit here can only ever be reported as a potential failure.
                    self.guard(("ne", b, C(0)), "raise:ZeroDivisionError")
                return self.opaque("operator %s is defined for these operands, raises nothing and modifies no list"
                                   % e[1])
            if L == "python":
                try:
                    return self.arith(e[1], a, ta, b, tb)
                except Unsupported as u:
                    # An integer operation the engine has no exact model for: the result is unknown.
                    return self.opaque("operator %s behaves as on ints (%s)" % (e[1], u.why), ty=INT)
            return self.arith(e[1], a, ta, b, tb)
        if k == "un":
            a, ta = self.expr(e[2])
            if L == "python" and e[1] != "!" and ta != INT:
                return self.opaque("unary %s is defined for this operand and raises nothing" % e[1])
            if e[1] == "!" and L == "rust" and ta.kind in ("bv", "lit"):
                e = ("un", "~", e[2])
            elif e[1] == "!":
                return fold(("not", self.boolean(a, ta))), BOOL
            if e[1] == "+":
                return a, ta
            if ta == LIT:
                if a[0] != "const":
                    self.bad("cannot determine the integer type here; add a type annotation")
                return C(-a[1] if e[1] == "-" else -a[1] - 1), LIT
            if L != "python":
                a, ta = self.promote(a, ta)
            if ta.kind not in ("int", "bv"):
                self.bad("unary %s on %s" % (e[1], ta))
            if e[1] == "-":
                if L == "rust" and not ta.signed:
                    self.bad("negation of an unsigned value")
                return self.overflow(fold(("neg", a)), ta), ta
            if e[1] == "~":
                m = ("sub", ("neg", a), C(1))
                return (m if ta == INT or ta.signed else ("wrap", ta.width, False, m)), ta
            self.bad("unary operator " + e[1])
        if k == "cmp":
            (a, ta), (b, tb) = self.seq([e[2], e[3]])
            op = {"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[e[1]]
            if L == "python" and (ta, tb) != (INT, INT):
                if op in ("eq", "ne"):
                    same = self.equal(a, ta, b, tb)
                    if same is not None:
                        return (same if op == "eq" else fold(("not", same))), BOOL
                elif ta == tb == STR:
                    x, y = (a, b) if op in ("lt", "le") else (b, a)
                    return ("slt" if op in ("lt", "gt") else "sle", x, y), BOOL
            if ta.kind == "bool" and tb.kind == "bool" and op in ("eq", "ne"):
                return (op, a, b) if op == "eq" else ("not", ("eq", a, b)), BOOL
            if L == "python" and {ta, tb} == {INT, OBJ} and "constobj" not in (e[2][0], e[3][0]) \
                    and not self.floaty(e[2]) and not self.floaty(e[3]):
                a, b = self.convert(a, ta, INT), self.convert(b, tb, INT)
                ta = tb = INT
            if L == "python" and (ta != INT or tb != INT):
                return self.opaque("comparison %s raises nothing and modifies no list" % e[1], ty=BOOL)
            if ta.kind == "ref" or tb.kind == "ref":
                self.bad("comparison of references")
            if ta == LIT and tb == LIT:
                return fold((op, a, b)), BOOL
            a, b, _ = self.unify(a, ta, b, tb)
            return fold((op, a, b)), BOOL
        if k in ("and", "or", "cond"):
            if k == "cond":
                return self.conditional(e)
            t = self.tmp(BOOL)
            bt, bf, j = self.new(), self.new(), self.new()
            outer, self.nonbool = self.nonbool, False
            self.branch(e, bt, bf, strict=L == "python")
            mixed, self.nonbool = self.nonbool, outer
            for lab, v in ((bt, TRUE), (bf, FALSE)):
                self.cur = lab
                self.emit(("assign", t, v))
                self.term(("goto", j))
            self.cur = j
            if mixed:
                # and/or over non-booleans yields one of the operands: its value is not tracked.
                return self.opaque(None)
            return ("var", t), BOOL
        if k == "index" and self.own_list(e[1]):
            self.own_index(e[1], e[2])
            return self.opaque(None)
        if k == "index":
            pre = None
            if L == "python":
                pre = self.expr(e[1])
                got = self.subscript(pre[0], pre[1], e[2])
                if got is not None:
                    return got
            key, r, i, elem = self.element(e[1], e[2], pre)
            if key is None:
                return self.opaque("the subscript at this line raises nothing and modifies no list")
            return ("load", key, r, i), elem
        if k == "len" and self.own_list(e[1]):
            return self.read(e[1][1] + ".len")
        if k == "len":
            r, tr = self.expr(e[1])
            if tr == STR:
                return ("slen", r), INT
            if tr.kind == "tup":
                return C(len(tr.parts)), INT
            if L == "python" and tr == OBJ:
                n, _ = self.opaque("len() of this value returns normally and modifies no list", ty=INT)
                self.emit(("assume", ("and", ("eq", n, ("len", r)), ("ge", n, C(0)))))
                return n, INT
            if L == "python" and tr.kind != "ref":
                return self.opaque("len() of this value returns normally and modifies no list", ty=INT)
            if tr.kind != "ref":
                self.bad("length of %s" % tr)
            if L == "java":
                self.guard(("ne", r, C(0)), "throw:NullPointerException")
            if L == "c":
                self.bad("length of a pointer")
            return ("len", r), {"python": INT, "java": I32}.get(L, U64)
        if k == "cast":
            a, ta = self.expr(e[2])
            if ta == LIT and a[0] == "const" and e[1].kind == "bv":
                return C(_wrap(e[1], a[1])), e[1]
            if ta == LIT:
                self.bad("cannot determine the integer type here; add a type annotation")
            return self.convert(a, ta, e[1], explicit=True), e[1]
        if k == "call":
            return self.call(e)
        if k == "method":
            return self.method(e)
        if k == "alloc":
            n, tn = self.expr(e[2])
            if L == "python":
                if tn != INT:
                    self.bad("list repetition by %s" % tn)
                n = ("ite", ("lt", n, C(0)), C(0), n)
            elif L == "java":
                n = self.convert(n, tn, I32)
                self.guard(("ge", n, C(0)), "throw:NegativeArraySizeException")
            else:
                n = self.convert(n, tn, U64)
            t = self.tmp(ref(e[1]))
            self.emit(("alloc", t, self.heap_key(e[1]), n))
            return ("var", t), ref(e[1])
        self.bad("expression form " + str(k))

    def own_list(self, e):
        """Is this the name of a list only this function can reach, already created?"""
        return e[0] == "name" and e[1] in self.lists and self.lookup(e[1] + ".len") is not None

    def own_index(self, base, idx):
        n = self.read(base[1] + ".len")[0]
        self.read(base[1])
        i, ti = self.expr(idx)
        i = self.int_index(i, ti)
        self.guard(AND(("le", ("neg", n), i), ("lt", i, n)), "raise:IndexError")

    def short(self, e):
        """Python's ``a and b`` / ``a or b`` as a value: the first operand when it
        decides the result, otherwise the second."""
        a, ta = self.expr(e[1])
        if ta.kind == "tup":
            a, ta = self.convert(a, ta, OBJ), OBJ
        held = self.tmp(ta)
        self.emit(("assign", held, a))
        a = ("var", held)
        bt, bf, j = self.new(), self.new(), self.new()
        self.term(("br", fold(self.boolean(a, ta)), bt, bf))
        same, other = (bt, bf) if e[0] == "or" else (bf, bt)
        self.cur = other
        b, tb = self.expr(e[2])
        if tb.kind == "tup":
            b, tb = self.convert(b, tb, OBJ), OBJ
        end_b, ty = self.cur, ta
        if ta != tb:
            ty = OBJ
            b = self.convert(b, tb, OBJ)
            end_b = self.cur
            self.cur = same
            a = self.convert(a, ta, OBJ)
            same = self.cur
        t = self.tmp(ty)
        for lab, v in ((same, a), (end_b, b)):
            self.cur = lab
            self.emit(("assign", t, v))
            self.term(("goto", j))
        self.cur = j
        return ("var", t), ty

    def conditional(self, e):
        bt, bf, j = self.new(), self.new(), self.new()
        self.branch(e[1], bt, bf)
        self.cur = bt
        a, ta = self.expr(e[2])
        end_a = self.cur
        self.cur = bf
        b, tb = self.expr(e[3])
        end_b = self.cur
        if ta == LIT and tb == LIT:
            self.bad("cannot determine the integer type here; add a type annotation")
        if ta.kind in ("bv", "lit") and tb.kind in ("bv", "lit") and ta != tb:
            self.cur = end_a
            if self.lang == "rust" or LIT in (ta, tb):
                tt = tb if ta == LIT else ta
            else:
                _, _, tt = self.unify(a, ta, b, tb)
            a = self.convert(a, ta, tt)
            self.cur = end_b
            b = self.convert(b, tb, tt)
            ta = tb = tt
        if (ta != tb or ta.kind == "tup") and self.lang == "python":
            self.cur = end_a
            a = self.convert(a, ta, OBJ)
            end_a = self.cur
            self.cur = end_b
            b = self.convert(b, tb, OBJ)
            end_b = self.cur
            ta = tb = OBJ
        if ta != tb:
            self.bad("conditional branches of types %s and %s" % (ta, tb))
        t = self.tmp(ta)
        for lab, v in ((end_a, a), (end_b, b)):
            self.cur = lab
            self.emit(("assign", t, v))
            self.term(("goto", j))
        self.cur = j
        return ("var", t), ta

    def branch(self, e, bt, bf, strict=False):
        k = e[0]
        if k == "and":
            mid = self.new()
            self.branch(e[1], mid, bf, strict)
            self.cur = mid
            self.branch(e[2], bt, bf, strict)
        elif k == "or":
            mid = self.new()
            self.branch(e[1], bt, mid, strict)
            self.cur = mid
            self.branch(e[2], bt, bf, strict)
        elif k == "un" and e[1] == "!" and self.lang != "rust":
            self.branch(e[2], bf, bt)
        elif self.own_list(e):
            self.term(("br", ("ne", self.read(e[1] + ".len")[0], C(0)), bt, bf))
        else:
            c, tc = self.expr(e)
            if strict and tc.kind != "bool":
                if self.lang != "python":
                    self.bad("and/or over non-boolean values yields an operand, not a boolean")
                self.nonbool = True
            c = fold(self.boolean(c, tc))
            self.term(("br", c, bt, bf))

    def call(self, e):
        L, name, args = self.lang, e[1], e[2]
        vals = None
        if L == "python":
            local = self.lookup(name) is not None or name in self.fs.get("locals", ())
            vals = self.seq(args)
            sig = None if local else self.sigs.get(name)
            builtin = not local and sig is None and name in ("abs", "min", "max") and all(t == INT for _, t in vals)
            if not builtin and (sig is None or len(sig[0]) != len(args)):
                if local:
                    self.read(name)
                if not local and name in PURE and name not in self.sigs:
                    return self.opaque("call to %s raises nothing and modifies no list" % name,
                                       ty=BOOL if name in BOOLEAN else STR if name == "str" else OBJ)
                return self.opaque("call to %s returns normally" % name, heap=True)
        if name in ("abs", "min", "max") and L in ("python", "java") and name not in self.sigs:
            vals = vals if vals is not None else self.seq(args)
            if name == "abs" and len(vals) == 1:
                a, ta = self.promote(*vals[0])
                if ta.kind not in ("int", "bv"):
                    self.bad("abs of %s" % ta)
                m = ("ite", ("lt", a, C(0)), ("neg", a), a)
                return (m if ta == INT else ("wrap", ta.width, ta.signed, m)), ta
            if name in ("min", "max") and len(vals) == 2:
                a, b, t = self.unify(vals[0][0], vals[0][1], vals[1][0], vals[1][1])
                c = ("le", a, b) if name == "min" else ("ge", a, b)
                return ("ite", c, a, b), t
            self.bad("call to %s with these arguments" % name)
        if name not in self.sigs:
            self.bad("call to %s, which is not defined in this file" % name)
        ptys, rty = self.sigs[name]
        if len(ptys) != len(args):
            self.bad("call to %s with a different number of arguments" % name)
        given, vals = vals if vals is not None else self.seq(args), []
        for k, (a, pt) in enumerate(zip(args, ptys)):
            v, tv = given[k]
            if pt is None and L == "python":
                pt = OBJ
            if pt is None:
                self.bad("callee %s has an unsupported parameter type" % name)
            vals.append(self.convert(v, tv, pt))
        if rty is None and L == "python":
            rty = OBJ
        if rty is None:
            self.bad("callee %s has an unsupported return type" % name)
        dst = None if rty == VOID else self.tmp(rty)
        self.emit(("call", dst, name, vals, self.line))
        return (("var", dst) if dst else C(0)), rty

    def method(self, e):
        _, name, recv, args = e
        L = self.lang
        if L == "rust" and name in ("wrapping_add", "wrapping_sub", "wrapping_mul") and len(args) == 1:
            (a, ta), (b, tb) = self.seq([recv, args[0]])
            if ta == LIT:
                self.bad("cannot determine the integer type here; add a type annotation")
            b = self.convert(b, tb, ta)
            op = {"wrapping_add": "add", "wrapping_sub": "sub", "wrapping_mul": "mul"}[name]
            return ("wrap", ta.width, ta.signed, (op, a, b)), ta
        if L == "cpp" and name == "at" and len(args) == 1:
            (r, tr), (i, ti) = self.seq([recv, args[0]])
            if tr.kind != "ref":
                self.bad("at() on %s" % tr)
            i = self.convert(i, ti, U64) if ti != LIT else i
            self.guard(AND(fold(("le", C(0), i)), ("lt", i, ("len", r))), "throw:std::out_of_range")
            return ("load", self.heap_key(tr.elem), r, i), tr.elem
        self.bad("method " + name)

    # ---- statements ----
    def push(self):
        if self.lang != "python":
            self.scopes.append({})

    def pop(self):
        if self.lang != "python":
            self.scopes.pop()

    def assign_var(self, name, v, tv, declared=None, new_scope_decl=False):
        if tv == LIT and v[0] != "const":
            self.bad("cannot determine the integer type here; add a type annotation")
        if tv.kind == "tup":
            v, tv = self.convert(v, tv, OBJ), OBJ
        ir = self.lookup(name) if not new_scope_decl else None
        if self.lang == "python":
            if ir is None and name in self.forced:
                v, tv = self.convert(v, tv, OBJ), OBJ
            elif ir is not None and self.vars[ir] != tv and self.vars[ir] != OBJ and ir not in self.params_ir:
                self.retype(name)
        if ir is None:
            ty = declared or tv
            if ty == LIT and v[0] != "const":
                self.bad("cannot determine the integer type here; add a type annotation")
            if declared is not None:
                v = self.convert(v, tv, declared)
            ir = self.declare(name, ty)
            if self.lang == "python":
                self.flagged.add(ir)
        else:
            ty = self.vars[ir]
            if ty == LIT and tv != LIT:
                self.vars[ir] = ty = tv
            v = self.convert(v, tv, ty) if not (ty == LIT and tv == LIT) else v
        self.emit(("assign", ir, v))
        if ir in self.flagged:
            self.emit(("assign", "$def_" + ir, TRUE))
        return ir

    def spread(self, names, parts):
        """Assign the parts of a tuple to names, all read before any is written."""
        held = []
        for v, t in parts:
            if t.kind == "tup":
                v, t = self.convert(v, t, OBJ), OBJ
            if v[0] != "const":
                tmp = self.tmp(t)
                self.emit(("assign", tmp, v))
                v = ("var", tmp)
            held.append((v, t))
        for name, (v, t) in zip(names, held):
            self.assign_var(name, v, t)

    def stmts(self, body):
        for st in body:
            self.stmt(st)

    def scoped(self, body):
        self.push()
        self.stmts(body)
        self.pop()

    def stmt(self, st):
        k, L = st[0], self.lang
        if k == "block":
            return self.scoped(st[1])
        if k == "unsupported":
            raise Unsupported(st[1], st[2])
        if k == "decl":
            _, name, ty, init, self.line = st
            if init is None:
                if ty is None:
                    self.bad("declaration without a type")
                ir = self.declare(name, ty)
                if L in ("c", "cpp"):
                    self.flagged.add(ir)
                    self.emit(("assign", "$def_" + ir, FALSE))
                return
            self.order(init)
            v, tv = self.expr(init)
            self.assign_var(name, v, tv, declared=ty, new_scope_decl=True)
            return
        if k == "assign":
            _, target, value, self.line, compound = st
            self.order(value, target)
            if compound and self.has_call(target):
                self.bad("compound assignment to a target containing a call")
            if target[0] == "name" and target[1] in self.tuples:
                v, tv = self.expr(value)
                if tv.kind != "tup" or len(tv.parts) != self.tuples[target[1]]:
                    self.bad("tuple variable %s bound to something else" % target[1])
                self.spread(["%s#%d" % (target[1], i) for i in range(len(tv.parts))], v[1])
                return
            if target[0] == "name" and target[1] in self.lists and value[0] == "list":
                v, tv = self.expr(value)
                self.assign_var(target[1], v, tv)
                self.assign_var(target[1] + ".len", C(len(value[1])), INT)
                return
            if target[0] == "index" and self.own_list(target[1]) and L == "python":
                self.expr(value)
                self.own_index(target[1], target[2])
                return
            if target[0] == "name":
                self.making = target[1] if target[1] in self.private and value[0] in ("dict", "newmap") else None
                v, tv = self.expr(value)
                self.making = None
                if L != "python" and self.lookup(target[1]) is None:
                    self.bad("assignment to undeclared name " + target[1])
                if compound and L in ("java", "c", "cpp"):
                    ir = self.lookup(target[1])
                    v, tv = self.convert(v, tv, self.vars[ir], explicit=True), self.vars[ir]
                self.assign_var(target[1], v, tv)
                return
            if target[0] == "index":
                if L == "python":
                    v, tv = self.expr(value)
                    v = self.hold(v, tv)
                    pre = self.expr(target[1])
                    if pre[1] == STR or pre[1].kind == "tup":
                        self.expr(target[2])
                        self.guard(FALSE, "raise:TypeError")
                        return
                    if is_map(pre[1]):
                        kt, vt = pre[1].elem.parts
                        k, tk = self.expr(target[2])
                        if tk == OBJ:
                            k, tk = self.convert(k, tk, kt), kt
                        if tv == OBJ:
                            v, tv = self.convert(v, tv, vt), vt
                        if tk != kt or tv != vt:
                            self.bad("a dict used with keys or values of more than one type")
                        self.map_put(pre[0], pre[1], self.hold(k, kt), v)
                        return
                    key, r, i, elem = self.element(target[1], target[2], pre)
                    if key is None:
                        self.opaque("the item assignment at this line returns normally", heap=True)
                        return
                else:
                    key, r, i, elem = self.element(target[1], target[2])
                    if self.has_call(value) or value[0] in ("and", "or", "cond"):
                        ti = self.tmp(INT)
                        self.emit(("assign", ti, i))
                        i = ("var", ti)
                    v, tv = self.expr(value)
                self.emit(("store", key, r, i, self.convert(v, tv, elem, explicit=compound and L != "rust")))
                return
            self.bad("assignment target")
        if k == "if":
            _, c, then, els, self.line = st
            self.order(c)
            bt, bf, j = self.new(), self.new(), self.new()
            self.branch(c, bt, bf)
            self.cur = bt
            self.scoped(then)
            self.term(("goto", j))
            self.cur = bf
            self.scoped(els)
            self.term(("goto", j))
            self.cur = j
            return
        if k == "loop":
            _, c, body, step, self.line, post = st
            line = self.line
            self.order(c)
            self.push()
            head, bodyb, stepb, exitb = self.new(), self.new(), self.new(), self.new()
            if post:
                # do { body } while (c): the cut point is the body entry.
                self.jump(bodyb)
                self.loop_lines[bodyb] = line
                self.loops.append((exitb, stepb))
                self.scoped(body)
                self.term(("goto", stepb))
                self.loops.pop()
                self.cur = stepb
                self.line = line
                self.branch(c, bodyb, exitb) if c is not None else self.term(("goto", bodyb))
            else:
                self.jump(head)
                self.loop_lines[head] = line
                self.branch(c, bodyb, exitb) if c is not None else self.term(("goto", bodyb))
                self.loops.append((exitb, stepb))
                self.cur = bodyb
                self.scoped(body)
                self.term(("goto", stepb))
                self.loops.pop()
                self.cur = stepb
                self.stmts(step)
                self.term(("goto", head))
            self.pop()
            self.cur = exitb
            return
        if k in ("pyrange", "rsrange", "each"):
            return self.counted(st)
        if k == "unpack":
            _, targets, value, self.line = st[:4]
            v, tv = self.expr(value)
            if tv.kind == "tup" and len(st) > 4 and st[4] and not any(t[1] in self.tuples for t in targets):
                if len(tv.parts) == len(targets):
                    self.spread([t[1] for t in targets], v[1])
                    return
                self.guard(FALSE, "raise:ValueError")
            self.opaque("the unpacking at this line succeeds")
            for tg in targets:
                if tg[0] == "name":
                    v, tv = self.opaque(None)
                    self.assign_var(tg[1], v, tv)
                else:
                    self.stmt(("opqstore", "assignment", [tg[1]], self.line))
            return
        if k == "opqstore":
            _, what, subs, self.line = st
            for sub in subs:
                self.expr(sub)
            self.opaque(what + " returns normally", heap=True)
            return
        if k == "bind":
            _, names, self.line, what = st
            for name in names:
                v, tv = self.opaque(what + " succeeds" if what else None)
                self.assign_var(name, v, tv)
            return
        if k == "try":
            _, body, handlers, orelse, final, self.line = st
            labels = [(types, self.new(), {"var": self.tmp(INT, "$exc"), "kinds": []}) for types, _, _ in handlers]
            after = self.new()
            if final:
                self.finals.append((final, len(self.loops), len(self.tries)))
            self.tries.append(labels)
            self.stmts(body)
            self.tries.pop()
            self.stmts(orelse)
            self.term(("goto", after))
            for (types, name, hbody), (_, lab, info) in zip(handlers, labels):
                self.cur = lab
                if name:
                    v, tv = self.opaque(None)
                    self.assign_var(name, v, tv)
                self.caught.append((types, info))
                self.stmts(hbody)
                self.caught.pop()
                self.term(("goto", after))
            if final:
                self.finals.pop()
            self.cur = after
            self.stmts(final)
            return
        if k == "return":
            self.line = st[2]
            if st[1] is None:
                if self.ret == OBJ:
                    self.run_finals()
                    self.term(("ret", C(0)))
                    return self.dead()
                if self.ret != VOID:
                    if L == "python":
                        self.term(("trap", "defect:returns-None", self.line))
                        return self.dead()
                    self.bad("return without a value")
                self.run_finals()
                self.term(("ret", None))
                return self.dead()
            self.order(st[1])
            v, tv = self.expr(st[1])
            if self.ret == VOID:
                self.bad("returning a value from a function without a result")
            v = self.convert(v, tv, self.ret)
            if self.finals:
                held = self.tmp(self.ret)
                self.emit(("assign", held, v))
                v = ("var", held)
                self.run_finals()
            self.term(("ret", v))
            return self.dead()
        if k in ("break", "continue"):
            self.line = st[1]
            if not self.loops:
                self.bad(k + " outside a loop")
            self.run_finals(len(self.loops))
            self.term(("goto", self.loops[-1][0 if k == "break" else 1]))
            return self.dead()
        if k == "expr":
            self.line = st[2]
            if st[1][0] == "opq" and not st[1][3] and not st[1][4]:
                for sub in st[1][2]:
                    self.expr(sub)
                return
            self.order(st[1])
            self.expr(st[1])
            return
        if k == "assert":
            self.line = st[2]
            self.order(st[1])
            ok, bad = self.new(), self.new()
            self.branch(st[1], ok, bad)
            self.cur = bad
            self.fail({"python": "raise:AssertionError", "java": "throw:AssertionError",
                       "rust": "panic:assert"}.get(L, "abort:assert"))
            self.cur = ok
            return
        if k == "raise":
            self.line = st[2]
            kind = st[1]
            if kind == "raise:?":
                if not self.caught:
                    self.bad("re-raise outside an exception handler")
                types, info = self.caught[-1]
                for i, arrived in enumerate(info["kinds"]):
                    same, other = self.new(), self.new()
                    self.term(("br", ("eq", ("var", info["var"]), C(i + 1)), same, other))
                    self.cur = same
                    self.explicit.add((arrived, self.line))
                    self.fail(arrived)
                    self.cur = other
                kind = "raise:" + (types[0].lstrip("?") if types else "Exception")
            self.explicit.add((kind, self.line))
            self.fail(kind)
            return self.dead()
        self.bad("statement form " + str(k))

    def counted(self, st):
        L = self.lang
        kind = st[0]
        self.push()
        if kind == "each":
            _, var, seq, body, self.line = st[:5]
            if self.own_list(seq):
                self.read(seq[1])
                return self.each_opaque(var, body, own=self.read(seq[1] + ".len")[0])
            r, tr = self.expr(seq)
            if tr.kind == "tup" and len(tr.parts) <= 8 and var not in self.tuples:
                return self.each_part(var, r[1], body)
            if L == "python" and tr.kind != "ref" and tr != STR:
                return self.each_opaque(var, body, len(st) > 6 and st[6])
            if is_map(tr):
                return self.each_opaque(var, body)
            if tr.kind != "ref" and tr != STR:
                self.bad("iteration over %s" % tr)
            if len(st) > 5 and st[5] is not None and st[5] != tr.elem:
                self.bad("loop variable of type %s over elements of type %s" % (st[5], tr.elem))
            if L == "java":
                self.guard(("ne", r, C(0)), "throw:NullPointerException")
            rv = self.tmp(tr, "$seq")
            self.emit(("assign", rv, r))
            it = self.tmp(INT, "$it")
            self.emit(("assign", it, C(0)))
            if tr == STR:
                cond = ("lt", ("var", it), ("slen", ("var", rv)))
                value, vty = ("sat", ("var", rv), ("var", it)), STR
            else:
                cond = ("lt", ("var", it), ("len", ("var", rv)))
                value, vty = ("load", self.heap_key(tr.elem), ("var", rv), ("var", it)), tr.elem
            inc, incl = C(1), False
        else:
            if kind == "pyrange":
                _, var, lo, hi, step, body, self.line = st
                incl = False
            else:
                _, var, lo, hi, incl, body, self.line = st
                step = 1
            (a, ta), (b, tb) = self.seq([lo, hi])
            if L == "python":
                a, b = self.convert(a, ta, INT), self.convert(b, tb, INT)
                vty = INT
            else:
                if ta == LIT and tb == LIT:
                    if a[0] != "const" or b[0] != "const":
                        self.bad("cannot determine the integer type here; add a type annotation")
                    ta = tb = I32
                a, b, vty = self.unify(a, ta, b, tb)
            it, hv = self.tmp(vty, "$it"), self.tmp(vty, "$hi")
            self.emit(("assign", it, a))
            self.emit(("assign", hv, b))
            op = ("le" if incl else "lt") if step > 0 else "gt"
            cond = (op, ("var", it), ("var", hv))
            value, inc = ("var", it), C(step)
        line = self.line
        head, bodyb, stepb, exitb = self.new(), self.new(), self.new(), self.new()
        self.jump(head)
        self.loop_lines[head] = line
        self.term(("br", cond, bodyb, exitb))
        self.cur = bodyb
        ir = self.lookup(var) if L == "python" else None
        if ir is None:
            ir = self.declare(var, vty)
            if L == "python":
                self.flagged.add(ir)
        elif self.vars[ir] != vty and L == "python":
            if self.vars[ir] != OBJ:
                self.retype(var)
            value = self.convert(value, vty, OBJ)
        elif self.vars[ir] != vty:
            self.bad("loop variable %s changes type" % var)
        if L == "python" and var in self.forced and self.vars[ir] != OBJ:
            self.bad("loop variable %s cannot be given a single type" % var)
        self.emit(("assign", ir, value))
        if ir in self.flagged:
            self.emit(("assign", "$def_" + ir, TRUE))
        self.loops.append((exitb, stepb))
        self.scoped(body)
        self.term(("goto", stepb))
        self.loops.pop()
        self.cur = stepb
        if incl:
            # Inclusive ranges stop without incrementing past the bound.
            nxt = self.new()
            self.term(("br", ("eq", ("var", it), ("var", hv)), exitb, nxt))
            self.cur = nxt
        self.emit(("assign", it, ("add", ("var", it), inc)))
        self.term(("goto", head))
        self.pop()
        self.cur = exitb

    def each_part(self, var, parts, body):
        """A loop over a tuple display: one copy of the body per element."""
        line, held = self.line, []
        for v, t in parts:
            if t.kind == "tup":
                v, t = self.convert(v, t, OBJ), OBJ
            tmp = self.tmp(t)
            self.emit(("assign", tmp, v))
            held.append((("var", tmp), t))
        exitb = self.new()
        for v, t in held:
            nxt = self.new()
            self.line = line
            self.assign_var(var, v, t)
            self.loops.append((exitb, nxt))
            self.scoped(body)
            self.loops.pop()
            self.term(("goto", nxt))
            self.cur = nxt
        self.term(("goto", exitb))
        self.pop()
        self.cur = exitb

    def each_opaque(self, var, body, nonempty=False, own=None):
        """A loop over a value that is not a typed list: any number of rounds,
        each binding an unknown element. A literal with elements runs at least once.
        Over a list only this function can reach, the rounds are counted against
        its current length, as CPython's list iterator does."""
        line = self.line
        if own is None:
            self.opaque("iterating over this value raises nothing and modifies no list")
        else:
            it = self.tmp(INT, "$it")
            self.emit(("assign", it, C(0)))
        head, bodyb, exitb = self.new(), self.new(), self.new()
        if nonempty:
            v, tv = self.opaque(None)
            self.assign_var(var, v, tv)
            self.loops.append((exitb, head))
            self.scoped(body)
            self.loops.pop()
            self.line = line
        self.jump(head)
        self.loop_lines[head] = line
        if own is None:
            more, _ = self.opaque(None, ty=BOOL)
        else:
            more = ("lt", ("var", it), own)
        self.term(("br", more, bodyb, exitb))
        self.cur = bodyb
        if own is not None:
            self.emit(("assign", it, ("add", ("var", it), C(1))))
        v, tv = self.opaque(None)
        self.assign_var(var, v, tv)
        self.loops.append((exitb, head))
        self.scoped(body)
        self.term(("goto", head))
        self.loops.pop()
        self.pop()
        self.cur = exitb

    # ---- whole function ----
    def lower(self):
        fs, L = self.fs, self.lang
        params = []
        self.params_ir = set()
        for name, ty in fs["params"]:
            if ty is None and L == "python":
                ty = OBJ
            if ty is None:
                raise Unsupported("parameter %s has an unsupported or missing type" % name, fs["line"])
            ir = self.declare(name, ty)
            if ty.kind == "ref":
                self.reg(ty)
            self.params_ir.add(ir)
            params.append((ir, ty))
        if fs["ret"] is None and L != "python":
            raise Unsupported("unsupported or missing return type", fs["line"])
        self.ret = fs["ret"] if fs["ret"] is not None else OBJ
        if self.ret.kind == "ref":
            self.reg(self.ret)
        self.scopes.append({})
        self.stmts(fs["body"])
        self.line = fs.get("end_line", fs["line"])
        if self.ret == VOID:
            self.term(("ret", None))
        elif self.ret == OBJ:
            self.term(("ret", C(0)))
        elif L in ("c", "cpp") and fs["name"] == "main" and self.ret.kind == "bv":
            # Reaching the end of main returns 0 (C11 5.1.2.2.3, C++ [basic.start.main]).
            self.term(("ret", C(0)))
        else:
            self.term(("trap", {"python": "defect:returns-None", "c": "ub:missing-return",
                                "cpp": "ub:missing-return"}.get(L, "internal:missing-return"), self.line))
        # Unresolved Rust literals default to i32.
        for v, t in list(self.vars.items()):
            if t == LIT:
                self.vars[v] = I32
        # Keep only reachable blocks and the definedness flags that are read.
        seen, work = set(), [self.entry]
        while work:
            b = work.pop()
            if b in seen:
                continue
            seen.add(b)
            t = self.blocks[b][1]
            work += [t[1]] if t[0] == "goto" else [t[2], t[3]] if t[0] == "br" else []
        blocks = {}
        keep = {"$def_" + v for v in self.flag_reads}
        for b in sorted(seen, key=lambda x: int(x[1:])):
            stmts, t = self.blocks[b]
            blocks[b] = [[s for s in stmts if not (s[0] == "assign" and s[1].startswith("$def_") and s[1] not in keep)], t]
        for f in keep:
            self.vars[f] = BOOL
        if keep and L == "python":
            blocks[self.entry][0][:0] = [("assign", f, FALSE) for f in sorted(keep)]
        fn = Function(fs["name"], L, params, self.ret, dict(self.vars), blocks, self.entry, fs["line"],
                      {h: l for h, l in self.loop_lines.items() if h in seen},
                      list(LANG_ASSUMPTIONS[L]), dict(self.elems), fs.get("source", ""))
        fn.exclusive = [p for p in fs.get("exclusive", []) if p in self.params_ir]
        fn.opaque = sorted(self.opq)
        fn.explicit = sorted(self.explicit)
        return fn


def _wrap(ty, v):
    v %= 1 << ty.width
    return v - (1 << ty.width) if ty.signed and v > ty.hi else v


def lower_function(fs, sigs, lang):
    forced = set()
    while True:
        try:
            return Lowerer(fs, sigs, lang, forced).lower()
        except Retype as r:
            if r.name in forced or len(forced) > 64:
                raise Unsupported("variable %s cannot be given a single type" % r.name, fs["line"])
            forced.add(r.name)
