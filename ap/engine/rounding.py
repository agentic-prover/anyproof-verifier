"""A weaker, much faster view of a formula with floats, used only to show that it has no solution.

The solver decides IEEE arithmetic bit by bit, and a division followed by a multiplication is often out of its reach. Here
each float is a real number, and each operation gives some real number within the rounding error that IEEE 754 guarantees for
rounding to nearest: |result - exact| <= u*|exact| + s, with u = 2**-p for p bits of precision and s the smallest positive
float. Rounding also never crosses a number that is itself a float, which is stated for -1, 0 and 1. What is not described
this way becomes an unknown of which nothing is assumed. Every solution of the formula is then also a solution of the weaker
one, so when the weaker one has none, neither has the formula. The other direction does not hold: a solution of the weaker
one is a guess, and callers must put it to the exact formula.

A float is (finite, nan, real): whether it is finite, whether it is NaN if it is not finite, and its value if it is finite.
The sign of a zero is not kept, so a structural comparison of two zeros is left open."""
import z3

ARITHMETIC = {z3.Z3_OP_FPA_ADD: "add", z3.Z3_OP_FPA_SUB: "sub", z3.Z3_OP_FPA_MUL: "mul", z3.Z3_OP_FPA_DIV: "div"}
COMPARE = {z3.Z3_OP_FPA_EQ: lambda a, b: a == b, z3.Z3_OP_FPA_LT: lambda a, b: a < b, z3.Z3_OP_FPA_LE: lambda a, b: a <= b,
           z3.Z3_OP_FPA_GT: lambda a, b: a > b, z3.Z3_OP_FPA_GE: lambda a, b: a >= b}


def is_fp(t):
    return t.sort().kind() == z3.Z3_FLOATING_POINT_SORT


class Weaker:
    def __init__(self, inside):
        self.inside = inside
        self.facts, self.floats, self.others, self.keep = [], {}, {}, []
        self.hard = False           # a product or quotient of two unknowns was met

    def fresh_float(self, sort):
        fin, nan, v = z3.FreshBool("fin"), z3.FreshBool("nan"), z3.FreshReal("fl")
        top = self.limits(sort)[0]
        self.facts.append(z3.Implies(fin, z3.And(-top <= v, v <= top)))
        return fin, nan, v

    @staticmethod
    def limits(sort):
        e, p = sort.ebits(), sort.sbits()
        emax = 2 ** (e - 1) - 1
        return (z3.RealVal((2 ** p - 1) * 2 ** (emax - p + 1)), z3.Q(1, 2 ** p), z3.Q(1, 2 ** (emax - 1 + p - 1)))

    def rounded(self, sort, given, exact):
        """The float nearest to `exact`, a real that is meaningful when `given` holds."""
        fin, nan, v = self.fresh_float(sort)
        top, u, least = self.limits(sort)
        size = z3.If(exact >= 0, exact, -exact)
        self.facts.append(z3.Implies(z3.And(given, size <= top), z3.And(
            fin, v - exact <= u * size + least, exact - v <= u * size + least,
            *[z3.And(z3.Implies(exact >= c, v >= c), z3.Implies(exact <= c, v <= c)) for c in (-1, 0, 1)])))
        return fin, nan, v

    def of_int(self, sort, a):
        """An integer as a float, for an integer of at most 64 bits."""
        x = z3.ToReal(a)
        inside = z3.And(a >= -2 ** 63, a < 2 ** 63)
        fin, nan, v = self.rounded(sort, inside, x)
        exact = 2 ** sort.sbits()
        self.facts.append(z3.Implies(z3.And(-exact <= a, a <= exact), v == x))
        return fin, nan, v

    def float(self, t):
        key = t.get_id()
        if key not in self.floats:
            self.keep.append(t)     # an id is only good for as long as its term lives
            self.floats[key] = self.make_float(t)
        return self.floats[key]

    def make_float(self, t):
        sort, kind = t.sort(), t.decl().kind()
        if z3.is_fp_value(t):
            if t.isNaN() or t.isInf():
                return z3.BoolVal(False), z3.BoolVal(bool(t.isNaN())), z3.RealVal(0)
            r = z3.simplify(z3.fpToReal(t))
            return (z3.BoolVal(True), z3.BoolVal(False), r) if z3.is_rational_value(r) else self.fresh_float(sort)
        if kind == z3.Z3_OP_ITE:
            c, a, b = self.other(t.arg(0)), self.float(t.arg(1)), self.float(t.arg(2))
            return tuple(z3.If(c, x, y) for x, y in zip(a, b))
        if kind in (z3.Z3_OP_FPA_NEG, z3.Z3_OP_FPA_ABS):
            fin, nan, v = self.float(t.arg(0))
            return fin, nan, (-v if kind == z3.Z3_OP_FPA_NEG else z3.If(v >= 0, v, -v))
        if kind in ARITHMETIC and t.arg(0).eq(z3.RNE()):
            (fa, _, a), (fb, _, b) = self.float(t.arg(1)), self.float(t.arg(2))
            what, given = ARITHMETIC[kind], z3.And(fa, fb)
            if what in ("mul", "div") and not z3.is_rational_value(b) and (what == "div" or not z3.is_rational_value(a)):
                self.hard = True
            if what == "div":
                exact = z3.FreshReal("quotient")
                self.facts.append(z3.Implies(b != 0, exact * b == a))
                given = z3.And(given, b != 0)
            else:
                exact = a + b if what == "add" else a - b if what == "sub" else a * b
            return self.rounded(sort, given, exact)
        if kind == z3.Z3_OP_FPA_TO_FP and t.num_args() == 2 and t.arg(0).eq(z3.RNE()):
            x = t.arg(1)
            if z3.is_bv(x) and x.decl().kind() == z3.Z3_OP_INT2BV and x.size() == 64:
                if t.eq(z3.fpSignedToFP(z3.RNE(), x, sort)):
                    return self.of_int(sort, self.other(x.arg(0)))
        return self.fresh_float(sort)

    def truncated(self, t):
        """int(x) or round(x) of a float, as the engine writes them, or None."""
        found, todo = None, [t]
        while todo and found is None:
            x = todo.pop()
            if x.decl().kind() == z3.Z3_OP_FPA_TO_SBV:
                found = x
            elif x.num_args() and len(todo) < 8:
                todo += x.children()
        if found is None or found.size() != 64 or not t.eq(z3.BV2Int(found, True)):
            return None
        fin, _, v = self.float(found.arg(1))
        n = z3.FreshInt("whole")
        x, given = z3.ToReal(n), z3.And(fin, v > -2 ** 63, v < 2 ** 63)
        if found.arg(0).eq(z3.RTZ()):
            self.facts.append(z3.Implies(z3.And(given, v >= 0), z3.And(x <= v, v < x + 1)))
            self.facts.append(z3.Implies(z3.And(given, v <= 0), z3.And(x - 1 < v, v <= x)))
        elif found.arg(0).eq(z3.RNE()):
            self.facts.append(z3.Implies(given, z3.And(2 * (x - v) <= 1, 2 * (v - x) <= 1)))
        return n

    def other(self, t):
        """A term that is not itself a float."""
        key = t.get_id()
        if key not in self.others:
            self.keep.append(t)
            self.others[key] = self.make_other(t)
        return self.others[key]

    def make_other(self, t):
        if t.get_id() not in self.inside:
            return t
        if not z3.is_app(t):        # a quantifier over floats: nothing is assumed of it
            return z3.FreshConst(t.sort(), "open")
        kind = t.decl().kind()
        args = t.children()
        if kind in COMPARE:
            (fa, na, a), (fb, nb, b) = self.float(args[0]), self.float(args[1])
            free = z3.FreshBool("cmp")
            self.facts.append(z3.Implies(z3.Or(z3.And(z3.Not(fa), na), z3.And(z3.Not(fb), nb)), z3.Not(free)))
            return z3.If(z3.And(fa, fb), COMPARE[kind](a, b), free)
        if kind in (z3.Z3_OP_FPA_IS_NAN, z3.Z3_OP_FPA_IS_INF):
            fin, nan, _ = self.float(args[0])
            return z3.And(z3.Not(fin), nan if kind == z3.Z3_OP_FPA_IS_NAN else z3.Not(nan))
        if kind == z3.Z3_OP_FPA_TO_REAL:
            fin, _, v = self.float(args[0])
            return z3.If(fin, v, z3.FreshReal("open"))
        if kind in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT) and len(args) == 2 and is_fp(args[0]):
            (fa, na, a), (fb, nb, b) = self.float(args[0]), self.float(args[1])
            same = z3.FreshBool("same")
            self.facts.append(z3.Implies(same, z3.And(fa == fb, z3.Implies(fa, a == b), z3.Implies(z3.Not(fa), na == nb))))
            self.facts.append(z3.Implies(z3.And(fa, fb, a == b, a != 0), same))
            return same if kind == z3.Z3_OP_EQ else z3.Not(same)
        if z3.is_int(t):
            n = self.truncated(t)
            if n is not None:
                return n
        if any(not plain_sort(x.sort()) for x in args) or not plain_sort(t.sort()):
            return z3.FreshConst(t.sort(), "open")
        return t.decl()(*[self.other(x) for x in args])


def plain_sort(s):
    return s.kind() in (z3.Z3_BOOL_SORT, z3.Z3_INT_SORT, z3.Z3_REAL_SORT, z3.Z3_SEQ_SORT)


PLAIN = {}      # (context, id) -> a term without floats, kept alive so that the id stays its own


def with_floats(formulas):
    """The ids of all terms in which a float occurs. The terms must outlive the answer. The formulas of one function share
    most of their terms, so terms without floats are remembered: walking them for every question took most of the time."""
    if len(PLAIN) > 200000:
        PLAIN.clear()
    inside, done, stack = set(), set(), [(f, False) for f in formulas]
    while stack:
        t, children_done = stack.pop()
        if t.get_id() in done or (t.ctx_ref().value, t.get_id()) in PLAIN:
            continue
        below = [t.body()] if z3.is_quantifier(t) else t.children()
        if not children_done:
            stack.append((t, True))
            stack += [(x, False) for x in below if x.get_id() not in done]
            continue
        done.add(t.get_id())
        if t.sort().kind() in (z3.Z3_FLOATING_POINT_SORT, z3.Z3_ROUNDING_MODE_SORT) or any(x.get_id() in inside for x in below):
            inside.add(t.get_id())
        else:
            PLAIN[t.ctx_ref().value, t.get_id()] = t
    return inside


def weaker(formulas):
    """(formulas without floats, whether a product or quotient of unknowns occurs), or None when no float occurs."""
    formulas = list(formulas)
    inside = with_floats(formulas)
    if not inside:
        return None
    w = Weaker(inside)
    try:
        out = [w.other(f) for f in formulas]
    except (RecursionError, z3.Z3Exception):
        return None
    return out + w.facts, w.hard
