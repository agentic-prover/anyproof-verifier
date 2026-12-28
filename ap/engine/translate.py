"""Translate AnyProof clauses for external verifiers, or refuse.

A clause is written over mathematical integers. A translation is produced only
when the target expression has exactly the clause's meaning for every value of
the parameters; anything else raises Untranslatable and the tool is not asked.
Only functions whose parameters and result are fixed-width integers or bools
are handled: sequences, quantifiers and len are refused.

Rust: integer terms are evaluated in i128. A static bound on the magnitude of
every sub-term guarantees that no i128 operation overflows.
ACSL: integer terms are ACSL ``integer`` terms, which are mathematical.
Division and remainder, rounding down (`//`, `%`) or toward zero (`tdiv`, `rem`: `/` and `%` as written in C, Java
and Rust), are accepted for a non-zero literal divisor only.
"""
import ast

from .spec import _split_implies

LIMIT = 126     # bits a signed i128 term may need, with one bit to spare


class Untranslatable(Exception):
    pass


def bits_of(n):
    return abs(n).bit_length() + 1


def scalar(ty):
    return ty is not None and (ty.kind == "bool" or (ty.kind == "bv" and ty.width <= 64))


class Target:
    """Shared walk over the clause syntax. Returns (text, kind, bits)."""

    limit = LIMIT

    def __init__(self, params, ret):
        self.params, self.ret = dict(params), ret
        for name, ty in list(self.params.items()) + [("result", ret)]:
            if not scalar(ty) and not (name == "result" and ty is not None and ty.kind == "void"):
                raise Untranslatable("%s is not a fixed-width integer or bool" % name)

    def clause(self, text):
        t, k, _ = self.top(text)
        if k != "bool":
            raise Untranslatable("clause is not a condition")
        return t

    def top(self, text):
        sp = _split_implies(text)
        if sp:
            a, ka, _ = self.top(sp[0])
            b, kb, _ = self.top(sp[1])
            if ka != "bool" or kb != "bool":
                raise Untranslatable("==> needs conditions")
            return self.implies(a, b), "bool", 1
        try:
            tree = ast.parse(text.strip(), mode="eval").body
        except SyntaxError:
            raise Untranslatable("cannot parse clause")
        return self.go(tree)

    def want(self, n, kind):
        t, k, b = self.go(n)
        if k != kind:
            raise Untranslatable("expected %s" % kind)
        return t, b

    def fit(self, text, bits):
        if bits > self.limit:
            raise Untranslatable("an intermediate value may not fit the target integer")
        return text, "int", bits

    def name(self, ident):
        if ident == "result":
            ty = self.ret
            if ty is None or ty.kind == "void":
                raise Untranslatable("result of a function without a result")
        elif ident in self.params:
            ty = self.params[ident]
        else:
            raise Untranslatable("unknown name " + ident)
        if ty.kind == "bool":
            return self.boolvar(ident), "bool", 1
        return self.fit(self.intvar(ident), ty.width + 1)     # the cast itself must be exact

    @staticmethod
    def literal(d):
        if isinstance(d, ast.UnaryOp) and isinstance(d.op, ast.USub) and isinstance(d.operand, ast.Constant):
            return -d.operand.value if type(d.operand.value) is int else None
        return d.value if isinstance(d, ast.Constant) and type(d.value) is int else None

    def quotient(self, a, d, whole):
        """C, Java, Rust and ACSL all round `/` toward zero, and `%` goes with it."""
        return "(%s %s %s)" % (a, "/" if whole else "%", self.integer(d))

    def go(self, n):
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool):
                return self.boolean(n.value), "bool", 1
            if isinstance(n.value, int):
                return self.fit(self.integer(n.value), bits_of(n.value))
            raise Untranslatable("constant")
        if isinstance(n, ast.Name):
            return self.name(n.id)
        if isinstance(n, ast.BinOp):
            (a, ba), (b, bb) = self.want(n.left, "int"), self.want(n.right, "int")
            if isinstance(n.op, ast.Add):
                return self.fit(self.binary("+", a, b), max(ba, bb) + 1)
            if isinstance(n.op, ast.Sub):
                return self.fit(self.binary("-", a, b), max(ba, bb) + 1)
            if isinstance(n.op, ast.Mult):
                return self.fit(self.binary("*", a, b), ba + bb)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                value = self.literal(n.right)
                if not value:
                    raise Untranslatable("division by something that is not a non-zero literal")
                self.fit("", max(ba, bb) + 3)       # the helper's intermediate values
                if isinstance(n.op, ast.FloorDiv):
                    return self.fit(self.fdiv(a, value), ba + 1)
                return self.fit(self.fmod(a, value), bb + 1)
            raise Untranslatable("operator")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return self.negation(self.want(n.operand, "bool")[0]), "bool", 1
            if isinstance(n.op, ast.USub):
                a, ba = self.want(n.operand, "int")
                return self.fit(self.minus(a), ba + 1)
            raise Untranslatable("operator")
        if isinstance(n, ast.BoolOp):
            parts = [self.want(v, "bool")[0] for v in n.values]
            return self.junction(isinstance(n.op, ast.And), parts), "bool", 1
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            vals = [self.go(o) for o in [n.left] + list(n.comparators)]
            parts = []
            for o, (a, ka, _), (b, kb, _) in zip(n.ops, vals, vals[1:]):
                if type(o) not in ops or ka != kb or (ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                    raise Untranslatable("comparison")
                parts.append(self.compare(ops[type(o)], a, b, ka))
            return self.junction(True, parts), "bool", 1
        if isinstance(n, ast.IfExp):
            c = self.want(n.test, "bool")[0]
            a, ka, ba = self.go(n.body)
            b, kb, bb = self.go(n.orelse)
            if ka != kb:
                raise Untranslatable("branches of different kinds")
            return self.choice(c, a, b, ka), ka, max(ba, bb)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1:
                # Parameters are passed by value and result is not allowed here:
                # the entry value of a scalar parameter is the parameter.
                if any(isinstance(x, ast.Name) and x.id == "result" for x in ast.walk(a[0])):
                    raise Untranslatable("old(result)")
                return self.go(a[0])
            if f == "implies" and len(a) == 2:
                return self.implies(self.want(a[0], "bool")[0], self.want(a[1], "bool")[0]), "bool", 1
            if f in ("min", "max") and len(a) == 2:
                (x, bx), (y, by) = self.want(a[0], "int"), self.want(a[1], "int")
                c = self.compare("<=" if f == "min" else ">=", x, y, "int")
                return self.choice(c, x, y, "int"), "int", max(bx, by)
            if f in ("tdiv", "rem") and len(a) == 2:        # the target's own division, for a divisor that is never zero
                (x, bx), (y, by), d = self.want(a[0], "int"), self.want(a[1], "int"), self.literal(a[1])
                if not d:
                    raise Untranslatable("division by something that is not a non-zero literal")
                self.fit("", max(bx, by) + 3)
                return self.fit(self.quotient(x, d, f == "tdiv"), bx + 1 if f == "tdiv" else by + 1)
            if f == "abs" and len(a) == 1:
                x, bx = self.want(a[0], "int")
                self.fit("", bx + 1)
                return self.choice(self.compare("<", x, self.integer(0), "int"), self.minus(x), x, "int"), "int", bx + 1
        raise Untranslatable("not available for this tool: " + ast.unparse(n)[:60])


class Rust(Target):
    """Terms in i128. Rust64 is the same in i64, for clauses whose terms fit:
    a solver handles 64-bit products far better than 128-bit ones."""
    ity = "i128"
    HELPERS = "".join(
        "fn anyproof_fdiv_%s(a: %s, b: %s) -> %s { let q = a / b; "
        "if a %% b != 0 && ((a < 0) != (b < 0)) { q - 1 } else { q } }\n"
        "fn anyproof_fmod_%s(a: %s, b: %s) -> %s { a - b * anyproof_fdiv_%s(a, b) }\n" % ((t,) * 9)
        for t in ("i128", "i64"))

    def boolean(self, v): return "true" if v else "false"
    def integer(self, v): return "(%d%s)" % (v, self.ity)
    def boolvar(self, n): return n
    def intvar(self, n): return "(%s as %s)" % (n, self.ity)
    def binary(self, op, a, b): return "(%s %s %s)" % (a, op, b)
    def minus(self, a): return "(-%s)" % a
    def negation(self, a): return "(!%s)" % a
    def junction(self, conj, parts): return "(" + (" && " if conj else " || ").join(parts) + ")"
    def compare(self, op, a, b, kind): return "(%s %s %s)" % (a, op, b)
    def implies(self, a, b): return "(!%s || %s)" % (a, b)
    def choice(self, c, a, b, kind): return "(if %s { %s } else { %s })" % (c, a, b)
    def fdiv(self, a, d): return "anyproof_fdiv_%s(%s, (%d%s))" % (self.ity, a, d, self.ity)
    def fmod(self, a, d): return "anyproof_fmod_%s(%s, (%d%s))" % (self.ity, a, d, self.ity)


class Rust64(Rust):
    ity, limit = "i64", 62


class Acsl(Target):
    def boolean(self, v): return r"\true" if v else r"\false"
    def integer(self, v): return "(%d)" % v
    def boolvar(self, n): return "(%s != 0)" % (r"\result" if n == "result" else n)
    def intvar(self, n): return r"\result" if n == "result" else n
    def binary(self, op, a, b): return "(%s %s %s)" % (a, op, b)
    def minus(self, a): return "(-%s)" % a
    def negation(self, a): return "(!%s)" % a
    def junction(self, conj, parts): return "(" + (" && " if conj else " || ").join(parts) + ")"
    def compare(self, op, a, b, kind):
        return "(%s %s %s)" % (a, {"==": "<==>", "!=": "^^"}[op] if kind == "bool" else op, b)
    def implies(self, a, b): return "(%s ==> %s)" % (a, b)
    def choice(self, c, a, b, kind): return "(%s ? %s : %s)" % (c, a, b)
    def fmod(self, a, d): return "(((%s %% (%d)) + (%d)) %% (%d))" % (a, d, d, d)
    def fdiv(self, a, d): return "((%s - %s) / (%d))" % (a, self.fmod(a, d), d)


class C(Target):
    """Terms in __int128, which CBMC supports on 64-bit targets. Parameters of
    8-bit types are refused: whether plain char is signed is the platform's choice."""
    HELPERS = ("static __int128 anyproof_fdiv(__int128 a, __int128 b) { __int128 q = a / b; "
               "return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }\n"
               "static __int128 anyproof_fmod(__int128 a, __int128 b) { return a - b * anyproof_fdiv(a, b); }\n")
    TYPES = {("bv", 16, True): "short", ("bv", 16, False): "unsigned short", ("bv", 32, True): "int",
             ("bv", 32, False): "unsigned int", ("bv", 64, True): "long long", ("bv", 64, False): "unsigned long long"}

    def __init__(self, params, ret):
        super().__init__(params, ret)
        for name, ty in list(self.params.items()) + [("result", ret)]:
            if ty.kind == "bv" and ty.width == 8:
                raise Untranslatable("%s has an 8-bit type" % name)

    @classmethod
    def ctype(cls, ty):
        return "_Bool" if ty.kind == "bool" else cls.TYPES[(ty.kind, ty.width, ty.signed)]

    def boolean(self, v): return "1" if v else "0"
    def integer(self, v):
        if not -2 ** 63 < v < 2 ** 64:
            raise Untranslatable("an integer literal wider than 64 bits")
        return "((__int128)%d%s)" % (v, "LL" if v < 2 ** 63 else "ULL")
    def boolvar(self, n): return "(%s != 0)" % n
    def intvar(self, n): return "((__int128)%s)" % n
    def binary(self, op, a, b): return "(%s %s %s)" % (a, op, b)
    def minus(self, a): return "(-%s)" % a
    def negation(self, a): return "(!%s)" % a
    def junction(self, conj, parts): return "(" + (" && " if conj else " || ").join(parts) + ")"
    def compare(self, op, a, b, kind): return "(%s %s %s)" % (a, op, b)
    def implies(self, a, b): return "(!%s || %s)" % (a, b)
    def choice(self, c, a, b, kind): return "(%s ? %s : %s)" % (c, a, b)
    def fdiv(self, a, d): return "anyproof_fdiv(%s, %s)" % (a, self.integer(d))
    def fmod(self, a, d): return "anyproof_fmod(%s, %s)" % (a, self.integer(d))


class Java(Target):
    """Terms in long. A clause is refused when an intermediate value may need
    more than 63 bits, which rules out products of two ints."""
    limit = 62
    HELPERS = ("    static long anyproofFdiv(long a, long b) { long q = a / b; "
               "return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }\n"
               "    static long anyproofFmod(long a, long b) { return a - b * anyproofFdiv(a, b); }\n")
    TYPES = {8: "byte", 16: "short", 32: "int", 64: "long"}

    def __init__(self, params, ret):
        super().__init__(params, ret)
        for name, ty in list(self.params.items()) + [("result", ret)]:
            if ty.kind == "bv" and not ty.signed:
                raise Untranslatable("%s is char: its harness is not written" % name)

    @classmethod
    def jtype(cls, ty):
        return "boolean" if ty.kind == "bool" else cls.TYPES[ty.width]

    def boolean(self, v): return "true" if v else "false"
    def integer(self, v): return "(%dL)" % v
    def boolvar(self, n): return n
    def intvar(self, n): return "((long)%s)" % n
    def binary(self, op, a, b): return "(%s %s %s)" % (a, op, b)
    def minus(self, a): return "(-%s)" % a
    def negation(self, a): return "(!%s)" % a
    def junction(self, conj, parts): return "(" + (" && " if conj else " || ").join(parts) + ")"
    def compare(self, op, a, b, kind): return "(%s %s %s)" % (a, op, b)
    def implies(self, a, b): return "(!%s || %s)" % (a, b)
    def choice(self, c, a, b, kind): return "(%s ? %s : %s)" % (c, a, b)
    def fdiv(self, a, d): return "anyproofFdiv(%s, (%dL))" % (a, d)
    def fmod(self, a, d): return "anyproofFmod(%s, (%dL))" % (a, d)


def contract(spec, params, ret, target):
    """(requires, ensures) as lists of target conditions, or Untranslatable."""
    if set(spec) - {"requires", "ensures"}:
        raise Untranslatable("only requires and ensures clauses are translated")
    base = target(params, ret)
    narrow = Rust64(params, ret) if target is Rust else None

    def one(c):
        if narrow:
            try:
                return narrow.clause(c)
            except Untranslatable:
                pass
        return base.clause(c)
    return [one(c) for c in spec.get("requires", [])], [one(c) for c in spec.get("ensures", [])]
