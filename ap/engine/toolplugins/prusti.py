"""Prusti: a deductive verifier for Rust, built on Viper (github.com/viperproject/prusti-dev).

What is sent to Prusti is the user's file with three additions and one reduction:

  * `#[requires(..)]` and `#[ensures(..)]` above the function, printed from the written contract;
  * `body_invariant!(..)` at the start of each `while` body: the loop's own condition, and the
    `// invariant:` comments above the loop. These are aids to the proof, checked by Prusti itself;
  * `use prusti_contracts::*;` at the end of the file;
  * top-level functions the target cannot reach are blanked out, so that an unrelated function
    Prusti cannot verify does not decide the answer. Everything that stays must verify: a proof
    is reported only when Prusti exits with status 0 and reports no error for the whole file.

Facts about Prusti 0.3.0 established by experiment, and what this adapter does about each:

  * Overflow, division by zero, array and slice indexing, `assert!` and `panic!` are checked by
    default (`check_overflows`). PRUSTI_CHECK_OVERFLOWS=false switches the arithmetic checks off, so
    every PRUSTI_* variable of the caller is dropped, the option is set to true, and once per process
    a file of functions that must each fail is verified: if any of them passes, nothing is proved.
  * A specification is evaluated in Rust's types, and Prusti ASSUMES that it evaluates without
    overflow and with every index in range: `#[ensures(x + 1 > x)] #[ensures(x < i32::MAX)]` and
    `#[ensures(a[i] == a[i] && i < a.len())]` both verify for an empty function. A clause of the
    contract language is over mathematical integers, so: arithmetic is printed in i128 and accepted
    only when interval arithmetic over the parameter types shows that no intermediate value can
    leave i128; and every clause that reads `a[e]` is printed as `(0 <= e < a.len() ...) && clause`,
    the definedness condition first (Prusti checks conjuncts in order: the same two examples with
    the guard written first are rejected).
  * Calls into the standard library are assumed not to panic: `x.abs()`, `o.unwrap()` and `v[i]` on
    a Vec all verify. So the file is refused unless it uses only integers, bools, chars, tuples,
    arrays, slices and its own structs, calls only its own functions and a short list of methods
    that cannot panic, and uses only the assert and panic macros.
  * Prusti proves partial correctness: a function that does not return satisfies any contract.
    Termination is not claimed. Beside every run a second one asks for `ensures(false)` on the
    target as well: Prusti must refuse exactly that. If it does not, no input meets the requires
    clauses or the function never returns, and nothing is reported as proved. The refusal also
    shows that Prusti did look at the target.
  * This release prints no counterexample. A failed proof is reported as inconclusive with
    Prusti's message; it is never called a counterexample.
"""
import ast
import glob
import os
import re
import signal
import struct
import subprocess
import sys
import tempfile
import time

from .. import procs, backends, translate
from ..spec import _split_implies

Untranslatable = translate.Untranslatable

INTS = {"i8": (-2 ** 7, 2 ** 7 - 1), "i16": (-2 ** 15, 2 ** 15 - 1), "i32": (-2 ** 31, 2 ** 31 - 1),
        "i64": (-2 ** 63, 2 ** 63 - 1), "isize": (-2 ** 63, 2 ** 63 - 1), "u8": (0, 2 ** 8 - 1),
        "u16": (0, 2 ** 16 - 1), "u32": (0, 2 ** 32 - 1), "u64": (0, 2 ** 64 - 1), "usize": (0, 2 ** 64 - 1)}
I128 = (-2 ** 127, 2 ** 127 - 1)
ANY = (-2 ** 63, 2 ** 64 - 1)       # a local variable of unknown integer type (128-bit types are refused)
USIZE = INTS["usize"]

# methods of integers and slices that cannot panic; Prusti treats their result as unknown
METHODS = {"len", "is_empty", "wrapping_add", "wrapping_sub", "wrapping_mul", "saturating_add", "saturating_sub",
           "min", "max"}
MACROS = {"assert", "debug_assert", "panic", "unreachable", "assert_eq", "assert_ne", "debug_assert_eq",
          "debug_assert_ne", "todo", "unimplemented"}
BEFORE_PAREN = {"if", "while", "match", "return", "in", "let", "mut", "else", "break", "ref", "pub"}
SPEC_WORDS = {"forall", "exists", "old", "result", "snap", "requires", "ensures", "body_invariant", "prusti_assert",
              "prusti_assume", "prusti_refute", "pure", "trusted", "invariant", "predicate"}
PRIMITIVES = set(INTS) | {"bool", "char"}
TOP_ITEMS = {"function_item", "struct_item", "enum_item", "const_item", "type_item", "attribute_item",
             "line_comment", "block_comment", "empty_statement"}
REFUSED_NODES = {"impl_item", "trait_item", "use_declaration", "mod_item", "extern_crate_declaration",
                 "foreign_mod_item", "macro_definition", "union_item", "static_item", "closure_expression",
                 "range_expression", "unsafe_block", "async_block", "await_expression", "pointer_type",
                 "function_type", "dynamic_type", "abstract_type", "generic_type", "scoped_type_identifier",
                 "inner_attribute_item", "generic_function", "try_expression", "for_expression",
                 "bounded_type", "type_parameters", "where_clause", "self_parameter", "variadic_parameter"}
REFUSED_WORDS = re.compile(r"\b(prusti\w*|trusted|assume\w*|unsafe|extern|f32|f64|i128|u128|str|dyn|impl|static)\b")
ATTRIBUTE = re.compile(r"#\[\s*(allow\s*\([\w\s,:]*\)|inline(\s*\(\s*(always|never)\s*\))?|must_use)\s*\]$")
GUARD = re.compile(r"[\w\s\[\]()<>=!&|+\-*/%.]+")

CANARY = """fn c01(x: i32) -> i32 { x + 1 }
fn c02(a: &[i32], i: usize) -> i32 { a[i] }
fn c03(x: i32, y: i32) -> i32 { if y == -1 { 0 } else { x / y } }
fn c04(x: i32) -> i32 { -x }
fn c05(x: u32) -> u32 { x - 1 }
fn c06(x: u32, y: u32) -> u32 { x << y }
fn c07(x: i32) { assert!(x > 0); }
fn c08(x: i64, y: i64) -> i64 { x * y }
fn c09(x: u32, y: u32) -> u32 { x % y }
fn c10(a: &mut [i32], i: usize) { a[i] = 0; }
fn c11(x: i32) -> i32 { let mut y = x; y += 1; y }
fn c12(a: [i32; 4], i: usize) -> i32 { a[i] }
fn c13(x: i32) -> i32 { if x > 0 { unreachable!() } x }
#[ensures(result > x)] fn c14(x: i32) -> i32 { x }
#[ensures((i < a.len()) && (a[i] == a[i]))] fn c15(a: &[i32], i: usize) { }
fn c16(x: i32) -> i32 { x }
use prusti_contracts::*;
"""
CANARY_FAIL, CANARY_PASS = set(range(1, 16)), 16


# ------------------------------------------------------------------ clauses

class Term:
    """A printed sub-term of a clause.

    text    the term in i128 (integers) or as a Rust condition (bools)
    kind    "int", "bool", or "any" (a local variable whose type is not known: invariants only)
    lo, hi  bounds on an integer term's mathematical value
    wd      the condition under which the term has a value (every index in range), or None
    native  the term in its own Rust type when it is a variable, an element, a length or a literal
    nty     that type's name; None for a literal; "?" when not known
    """
    def __init__(self, text, kind, lo=0, hi=0, wd=None, native=None, nty=None, val=None, facts=()):
        self.text, self.kind, self.lo, self.hi, self.wd = text, kind, lo, hi, wd
        self.native, self.nty, self.val = native, nty, val
        self.facts = frozenset(facts) | {text}     # conditions that hold whenever this one does


def both(*conds):
    """The conjunction, in order, of the conditions that are not None. `wd` values are tuples of
    conjuncts, so that one already established by a guard to the left can be left out."""
    out = []
    for c in conds:
        for x in (c or ()):
            if x not in out:
                out.append(x)
    return tuple(out) or None


def conj(wd):
    return None if not wd else wd[0] if len(wd) == 1 else "(%s)" % " && ".join(wd)


def under(guard, wd, form):
    """`wd` as needed only when `guard` holds: the conjuncts the guard itself states are dropped."""
    rest = tuple(x for x in (wd or ()) if x not in guard.facts)
    return (form % (guard.text, conj(rest)),) if rest else None


def within(lo, hi):
    if lo < I128[0] or hi > I128[1]:
        raise Untranslatable("an intermediate value may not fit 128 bits")
    return lo, hi


class Printer:
    """Prints clauses of the contract language as Prusti specifications, or raises Untranslatable.

    env     {name: ("int", type) | ("bool",) | ("slice", element type)}
    ret     the result's type name, "bool", or None
    post    True for an ensures clause (result and old are allowed)
    loose   True for a loop invariant: other names are local variables of unknown type, and a
            quantifier's range need not be exact, since Prusti checks an invariant itself
    native  print comparisons between two terms of one Rust type without casts (Prusti instantiates
            quantifiers far better over `a[k] <= m` than over `(a[k] as i128) <= (m as i128)`)
    """
    def __init__(self, env, ret=None, post=False, loose=False, native=True):
        self.env, self.ret, self.post, self.loose, self.native = env, ret, post, loose, native

    def clause(self, text):
        t = self.cond(self.top(text, ()))
        return t.text if not t.wd else "(%s) && (%s)" % (conj(t.wd), t.text)

    def top(self, text, bound):
        sp = _split_implies(text)
        if sp:
            return self.implies(self.cond(self.top(sp[0], bound)), self.cond(self.top(sp[1], bound)))
        try:
            tree = ast.parse(text.strip(), mode="eval").body
        except (SyntaxError, ValueError, RecursionError):
            raise Untranslatable("cannot parse clause")
        return self.go(tree, bound, False)

    # --- kinds
    def num(self, t):
        if t.kind == "int":
            return t
        if t.kind == "any":
            return Term("(%s as i128)" % t.native, "int", ANY[0], ANY[1], t.wd, t.native, "?")
        raise Untranslatable("expected an integer")

    def cond(self, t):
        if t.kind == "bool":
            return t
        if t.kind == "any":
            return Term(t.native, "bool", wd=t.wd, native=t.native, nty="?")
        raise Untranslatable("expected a condition")

    @staticmethod
    def literal(v):
        within(v, v)
        return Term("(%di128)" % v, "int", v, v, native="(%d)" % v if v < 0 else "%d" % v, val=v)

    def implies(self, a, b):
        return Term("(!%s || %s)" % (a.text, b.text), "bool", wd=both(a.wd, under(a, b.wd, "(!%s || %s)")))

    # --- names
    def name(self, ident, bound, old):
        if ident in bound:
            return Term("(%s as i128)" % ident, "int", USIZE[0], USIZE[1], native=ident, nty="usize")
        if ident == "result":
            if not self.post or old or self.ret is None:
                raise Untranslatable("result is not available here")
            if self.ret == "bool":
                return Term("result", "bool", native="result", nty="bool")
            return Term("(result as i128)", "int", *INTS[self.ret], native="result", nty=self.ret)
        known = self.env.get(ident)
        if known is None:
            if not self.loose or ident in SPEC_WORDS or not re.fullmatch(r"[A-Za-z_]\w*", ident):
                raise Untranslatable("unknown name " + ident)
            return Term(ident, "any", native=ident, nty="?")
        if known[0] == "int":
            # inside a body a local may shadow the parameter: only "at most 64 bits" is relied on there
            lo, hi = ANY if self.loose else INTS[known[1]]
            return Term("(%s as i128)" % ident, "int", lo, hi, native=ident, nty=known[1])
        if known[0] == "bool":
            return Term(ident, "bool", native=ident, nty="bool")
        raise Untranslatable("%s is used as a value" % ident)

    def sequence(self, n):
        """(name, element type or None when not known) for the slice a clause indexes or measures."""
        if not isinstance(n, ast.Name):
            raise Untranslatable("only a named slice is indexed or measured")
        known = self.env.get(n.id)
        if known is not None and known[0] == "slice":
            return n.id, known[1]
        if known is None and self.loose and n.id not in SPEC_WORDS and n.id != "result":
            return n.id, None
        raise Untranslatable("%s is not a slice" % n.id)

    # --- comparisons
    def compare(self, op, a, b):
        wd = both(a.wd, b.wd)
        if a.kind == "bool" or b.kind == "bool":
            a, b = self.cond(a), self.cond(b)
            if op not in ("==", "!="):
                raise Untranslatable("an ordering of conditions")
            return Term("(%s %s %s)" % (a.text, op, b.text), "bool", wd=wd)
        if self.native and a.native and b.native and self.same_type(a, b):
            return Term("(%s %s %s)" % (a.native, op, b.native), "bool", wd=wd)
        # in i128; for two locals of unknown type the cast keeps the order of two integers and the
        # equality of two bools
        a, b = self.num(a), self.num(b)
        return Term("(%s %s %s)" % (a.text, op, b.text), "bool", wd=wd)

    @staticmethod
    def same_type(a, b):
        """True when `a op b` type-checks in Rust without a cast and means the comparison of the
        mathematical values: no arithmetic is involved, so nothing can overflow."""
        if a.nty is None and b.nty is None:
            return False
        for x, y in ((a, b), (b, a)):
            if x.nty is None:           # a literal: it must be a value of the other side's type
                return y.nty == "?" or (y.nty in INTS and INTS[y.nty][0] <= x.val <= INTS[y.nty][1])
        return a.nty == b.nty or "?" in (a.nty, b.nty)

    # --- the walk
    def go(self, n, bound, old):
        go = lambda x: self.go(x, bound, old)
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool):
                return Term("true" if n.value else "false", "bool")
            if type(n.value) is int:
                return self.literal(n.value)
            raise Untranslatable("constant")
        if isinstance(n, ast.Name):
            return self.name(n.id, bound, old)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                a = self.cond(go(n.operand))
                return Term("(!%s)" % a.text, "bool", wd=a.wd)
            if isinstance(n.op, ast.USub):
                if isinstance(n.operand, ast.Constant) and type(n.operand.value) is int:
                    return self.literal(-n.operand.value)
                a = self.num(go(n.operand))
                lo, hi = within(-a.hi, -a.lo)
                return Term("(-%s)" % a.text, "int", lo, hi, a.wd)
            raise Untranslatable("operator")
        if isinstance(n, ast.BinOp):
            a, b = self.num(go(n.left)), self.num(go(n.right))
            wd = both(a.wd, b.wd)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                if isinstance(n.op, ast.Add):
                    op, lo, hi = "+", a.lo + b.lo, a.hi + b.hi
                elif isinstance(n.op, ast.Sub):
                    op, lo, hi = "-", a.lo - b.hi, a.hi - b.lo
                else:
                    ends = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
                    op, lo, hi = "*", min(ends), max(ends)
                lo, hi = within(lo, hi)
                return Term("(%s %s %s)" % (a.text, op, b.text), "int", lo, hi, wd)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                # Rust truncates and the clause language floors: the same only for a dividend that
                # cannot be negative and a divisor that is positive
                if a.lo < 0 or b.lo < 1:
                    raise Untranslatable("division where the operands are not known to be non-negative and non-zero")
                if isinstance(n.op, ast.FloorDiv):
                    return Term("(%s / %s)" % (a.text, b.text), "int", a.lo // b.hi, a.hi // b.lo, wd)
                return Term("(%s %% %s)" % (a.text, b.text), "int", 0, min(a.hi, b.hi - 1), wd)
            raise Untranslatable("operator")
        if isinstance(n, ast.BoolOp):
            parts = [self.cond(go(v)) for v in n.values]
            every = isinstance(n.op, ast.And)
            out = parts[0]
            for p in parts[1:]:
                # the right side is read only when the left side does not decide the result
                if every:
                    out = Term("(%s && %s)" % (out.text, p.text), "bool", wd=both(out.wd, under(out, p.wd, "(!%s || %s)")),
                               facts=out.facts | p.facts)
                else:
                    need = p.wd and ("(%s || %s)" % (out.text, conj(p.wd)),)
                    out = Term("(%s || %s)" % (out.text, p.text), "bool", wd=both(out.wd, need))
            return out
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            vals = [go(o) for o in [n.left] + list(n.comparators)]
            parts = []
            for o, a, b in zip(n.ops, vals, vals[1:]):
                if type(o) not in ops:
                    raise Untranslatable("comparison")
                parts.append(self.compare(ops[type(o)], a, b))
            if len(parts) == 1:
                return parts[0]
            return Term("(%s)" % " && ".join(p.text for p in parts), "bool", wd=both(*[v.wd for v in vals]),
                        facts=[p.text for p in parts])
        if isinstance(n, ast.IfExp):
            c, a, b = self.cond(go(n.test)), go(n.body), go(n.orelse)
            if "any" in (a.kind, b.kind):
                a, b = (self.cond(a), self.cond(b)) if "bool" in (a.kind, b.kind) else (self.num(a), self.num(b))
            if a.kind != b.kind:
                raise Untranslatable("branches of different kinds")
            wd = both(c.wd, (a.wd or b.wd) and ("(if %s { %s } else { %s })" % (
                c.text, conj(a.wd) or "true", conj(b.wd) or "true"),))
            return Term("(if %s { %s } else { %s })" % (c.text, a.text, b.text), a.kind, min(a.lo, b.lo),
                        max(a.hi, b.hi), wd)
        if isinstance(n, ast.Subscript):
            return self.index(n, bound, old)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                seq, _ = self.sequence(a[0])
                return Term("(%s.len() as i128)" % seq, "int", USIZE[0], USIZE[1], native="%s.len()" % seq, nty="usize")
            if f == "old" and len(a) == 1:
                if not self.post or old or self.loose:
                    raise Untranslatable("old is not available here")
                t = self.go(a[0], bound, True)
                return Term("old(%s)" % t.text, t.kind, t.lo, t.hi, t.wd and tuple("old(%s)" % w for w in t.wd),
                            t.native and "old(%s)" % t.native, t.nty, t.val)
            if f == "implies" and len(a) == 2:
                return self.implies(self.cond(go(a[0])), self.cond(go(a[1])))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return self.quantifier(a[0].id, a[1], a[2], a[3], f == "forall", bound, old)
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp):
                g = a[0].generators
                if len(g) == 1 and not g[0].ifs and not g[0].is_async and isinstance(g[0].target, ast.Name) \
                        and isinstance(g[0].iter, ast.Call) and isinstance(g[0].iter.func, ast.Name) \
                        and g[0].iter.func.id == "range" and len(g[0].iter.args) in (1, 2) and not g[0].iter.keywords:
                    r = g[0].iter.args
                    return self.quantifier(g[0].target.id, r[0] if len(r) == 2 else ast.Constant(0), r[-1], a[0].elt,
                                           f == "all", bound, old)
            if f in ("tdiv", "rem") and len(a) == 2:        # the same as floor division where that is accepted
                return go(ast.BinOp(a[0], ast.FloorDiv() if f == "tdiv" else ast.Mod(), a[1]))
            if f in ("min", "max") and len(a) == 2:
                x, y = self.num(go(a[0])), self.num(go(a[1]))
                lo, hi = (min(x.lo, y.lo), min(x.hi, y.hi)) if f == "min" else (max(x.lo, y.lo), max(x.hi, y.hi))
                return Term("(if %s %s %s { %s } else { %s })" % (x.text, "<=" if f == "min" else ">=", y.text,
                                                                 x.text, y.text), "int", lo, hi, both(x.wd, y.wd))
            if f == "abs" and len(a) == 1:
                x = self.num(go(a[0]))
                within(-x.hi, -x.lo)
                hi = max(abs(x.lo), abs(x.hi))
                return Term("(if %s < (0i128) { (-%s) } else { %s })" % (x.text, x.text, x.text), "int",
                            0 if x.lo <= 0 <= x.hi else min(abs(x.lo), abs(x.hi)), hi, x.wd)
        raise Untranslatable("not available for Prusti: " + ast.unparse(n)[:60])

    def atom(self, n, bound, old):
        """A name of type usize or a small literal, as it is written in an index, or None."""
        if isinstance(n, ast.Constant) and type(n.value) is int and 0 <= n.value <= USIZE[1]:
            return "%dusize" % n.value
        if isinstance(n, ast.Name):
            t = self.name(n.id, bound, old)
            if t.kind in ("int", "any") and t.nty in ("usize", "?"):
                return t.native
        return None

    def index(self, n, bound, old):
        seq, elem = self.sequence(n.value)
        e = self.num(self.go(n.slice, bound, old))
        wide = "((0i128) <= %s && %s < (%s.len() as i128))" % (e.text, e.text, seq)
        one = self.atom(n.slice, bound, old)
        if one is not None:
            at, inb = one, "(%s < %s.len())" % (one, seq) if self.native else wide
        elif isinstance(n.slice, ast.BinOp) and isinstance(n.slice.op, (ast.Add, ast.Sub, ast.Mult)) \
                and self.atom(n.slice.left, bound, old) and self.atom(n.slice.right, bound, old):
            # one operation on two usize values: its result is the index, which the guard, checked
            # first, shows to be in range, so the operation in usize is exact
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.slice.op)]
            at, inb = "%s %s %s" % (self.atom(n.slice.left, bound, old), op, self.atom(n.slice.right, bound, old)), wide
        else:
            at, inb = "(%s as usize)" % e.text, wide
        got, wd = "%s[%s]" % (seq, at), both(e.wd, (inb,))
        if elem is None:
            return Term(got, "any", wd=wd, native=got, nty="?")
        if elem == "bool":
            return Term(got, "bool", wd=wd, native=got, nty="bool")
        lo, hi = ANY if self.loose else INTS[elem]
        return Term("(%s as i128)" % got, "int", lo, hi, wd, got, elem)

    def quantifier(self, var, lo, hi, body, every, bound, old):
        if var in bound or var in self.env or var in SPEC_WORDS or not re.fullmatch(r"[A-Za-z_]\w*", var):
            raise Untranslatable("the bound variable %s" % var)
        lo_t, hi_t = self.num(self.go(lo, bound, old)), self.num(self.go(hi, bound, old))
        if not self.loose and (lo_t.lo < 0 or hi_t.hi > USIZE[1] + 1):
            # the variable is declared usize: every integer of the written range must be a usize
            raise Untranslatable("a quantifier whose range may leave 0 .. 2^64")
        k = Term("(%s as i128)" % var, "int", USIZE[0], USIZE[1], native=var, nty="usize")
        parts = []
        if not (lo_t.val == 0 and lo_t.nty is None and lo_t.native):
            parts.append(self.compare("<=", lo_t, k).text)
        parts.append(self.compare("<", k, hi_t).text)
        rng = Term(parts[0] if len(parts) == 1 else "(%s && %s)" % tuple(parts), "bool", facts=parts)
        b = self.cond(self.go(body, bound + (var,), old))
        text = ("forall(|%s: usize| %s ==> %s)" if every else "exists(|%s: usize| %s && %s)") % (var, rng.text, b.text)
        wd = both(lo_t.wd, hi_t.wd, under(rng, b.wd, "forall(|" + var + ": usize| %s ==> %s)"))
        return Term(text, "bool", wd=wd)


# ------------------------------------------------------------------ the file

class Refused(Exception):
    """The file is outside the part of Rust for which a Prusti proof means what AnyProof reports."""


def _walk(node):
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(n.children)


def _field(n, name):
    return n.child_by_field_name(name)


def _parse(data):
    from .. import front_ts
    root = front_ts.parser("rust").parse(data).root_node
    front_ts.check_errors(root)
    return root


def _stripped(data, root, attributes=False):
    """The source bytes with comments and string and character literals (and, on request,
    attributes) replaced by spaces."""
    kinds = ("line_comment", "block_comment", "string_literal", "raw_string_literal", "char_literal") + (
        ("attribute_item",) if attributes else ())
    out = bytearray(data)
    for n in _walk(root):
        if n.type in kinds:
            for i in range(n.start_byte, n.end_byte):
                if out[i] != 10:
                    out[i] = 32
    return bytes(out)


def _functions(root):
    return [n for n in root.children if n.type == "function_item"]


def _fname(n):
    return _field(n, "name").text.decode()


def _type(node):
    """("int", name) | ("bool",) | ("slice", element, mutable) | None for a parameter or result type."""
    if node is None:
        return None
    t = node.type
    text = node.text.decode()
    if t == "primitive_type":
        return ("int", text) if text in INTS else ("bool",) if text == "bool" else None
    if t == "reference_type":
        inner = _field(node, "type")
        if inner is not None and inner.type == "array_type" and _field(inner, "length") is None:
            el = _type(_field(inner, "element"))
            if el is not None and el[0] in ("int", "bool"):
                return ("slice", el[1] if el[0] == "int" else "bool",
                        any(c.type == "mutable_specifier" for c in node.children))
    return None


def _signature(fn):
    """({parameter: type}, result type name or None). A parameter that a clause cannot mention has
    type None. Raises Refused for a parameter list this adapter does not read."""
    env = {}
    for p in _field(fn, "parameters").named_children:
        if p.type in ("line_comment", "block_comment", "attribute_item"):
            continue
        pat = _field(p, "pattern") if p.type == "parameter" else None
        if pat is None or pat.type != "identifier":
            raise Refused("a parameter that is not a plain name")
        name = pat.text.decode()
        if name in SPEC_WORDS:
            raise Refused("a parameter named %s" % name)
        env[name] = _type(_field(p, "type"))
    ret = _type(_field(fn, "return_type"))
    return env, (ret[1] if ret and ret[0] == "int" else "bool" if ret and ret[0] == "bool" else None)


def reduce(data, func):
    """The file with every top-level function the target cannot reach blanked out (line numbers are
    kept), and the names of the functions that stay."""
    root = _parse(data)
    fns = _functions(root)
    names = [_fname(n) for n in fns]
    if len(set(names)) != len(names) or func not in names:
        raise Refused("the function is not a unique top-level function")
    clean = _stripped(data, root)
    uses = {_fname(n): {w.decode() for w in re.findall(rb"[A-Za-z_]\w*", clean[n.start_byte:n.end_byte])} & set(names)
            for n in fns}
    keep, todo = {func}, [func]
    while todo:
        for other in uses[todo.pop()]:
            if other not in keep:
                keep.add(other)
                todo.append(other)
    out = bytearray(data)
    kids = root.children
    for i, n in enumerate(kids):
        if n.type != "function_item" or _fname(n) in keep:
            continue
        spans = [n]
        j = i - 1
        while j >= 0 and kids[j].type in ("attribute_item", "line_comment", "block_comment"):
            if kids[j].type == "attribute_item":
                spans.append(kids[j])
            j -= 1
        for s in spans:
            for b in range(s.start_byte, s.end_byte):
                if out[b] != 10:
                    out[b] = 32
    return bytes(out), [x for x in names if x in keep]


def vet(data, root):
    """Raise Refused unless a clean Prusti run on this file means: no panic, no overflow and the
    contracts, for the real code. See the module text for why each rule is there."""
    fns = _functions(root)
    names = {_fname(n) for n in fns}
    types = set()
    for n in root.children:
        if n.type not in TOP_ITEMS:
            raise Refused("a top-level %s" % n.type.replace("_", " "))
        if n.type in ("struct_item", "enum_item", "type_item"):
            types.add(_field(n, "name").text.decode())
    if names & SPEC_WORDS or types & SPEC_WORDS:
        raise Refused("an item named like a Prusti specification word")
    for n in _walk(root):
        t = n.type
        if t in REFUSED_NODES:
            raise Refused(t.replace("_", " "))
        if t == "function_item" and (n.parent is None or n.parent.type != "source_file"):
            raise Refused("a function inside a function")
        if t == "function_modifiers":
            raise Refused("a const, async, unsafe or extern function")
        if t == "attribute_item" and not ATTRIBUTE.match(re.sub(r"\s+", " ", n.text.decode()).strip()):
            raise Refused("the attribute %s" % n.text.decode()[:40])
        if t == "primitive_type" and n.text.decode() not in PRIMITIVES:
            raise Refused("the type %s" % n.text.decode())
        if t == "type_identifier" and n.text.decode() not in types:
            raise Refused("the type %s" % n.text.decode())
        if t == "scoped_identifier" and not re.fullmatch(r"(%s)\s*::\s*(MAX|MIN|BITS)" % "|".join(INTS), n.text.decode()):
            raise Refused("the path %s" % n.text.decode()[:40])
        if t == "macro_invocation" and _field(n, "macro").text.decode() not in MACROS:
            raise Refused("the macro %s!" % _field(n, "macro").text.decode()[:30])
        if t == "call_expression" and _field(n, "function").type not in ("identifier", "field_expression"):
            raise Refused("a call of something that is not a named function")
    # macro arguments are not parsed, so calls are also read from the text itself
    clean = _stripped(data, root, attributes=True).decode("utf-8", "replace")
    m = REFUSED_WORDS.search(clean) or re.search(r"\b(forall|exists|old|snap|body_invariant)\b", clean)
    if m:
        raise Refused("the file uses %s" % m.group(0))
    if "::<" in re.sub(r"\s+", "", clean) or re.search(r"[)\]]\s*\(", clean):
        raise Refused("a call this adapter cannot attribute to a function of the file")
    for m in re.finditer(r"\b([A-Za-z_]\w*)!", clean):
        if clean[m.end():m.end() + 1] != "=" and m.group(1) not in MACROS:
            raise Refused("the macro %s!" % m.group(1))
    for m in re.finditer(r"\b([A-Za-z_]\w*)\s*\(", clean):
        before = clean[:m.start()].rstrip()
        word = m.group(1)
        if before.endswith("::"):
            raise Refused("a call by path, %s" % word)
        if before.endswith("."):
            if word not in METHODS:
                raise Refused("the method %s, which Prusti would assume cannot panic" % word)
        elif word not in names and word not in types and word not in BEFORE_PAREN:
            raise Refused("a call of %s, which is not a function of this file" % word)


def _guard(data, loop):
    """The loop's condition as text, when it is an expression whose value Prusti can restate at the
    start of the body: the code has just evaluated it there, in the same state, without a panic."""
    cond = _field(loop, "condition")
    if cond is None or cond.type == "let_condition" or cond.type == "let_chain":
        return None
    text = data[cond.start_byte:cond.end_byte].decode("utf-8", "replace")
    if not GUARD.fullmatch(text) or "let" in re.findall(r"\w+", text):
        return None
    for m in re.finditer(r"([A-Za-z_]\w*)?\s*\(", text):
        if m.group(1) and not (m.group(1) == "len" and text[:m.start()].rstrip().endswith(".")):
            return None
    if any(c.type in ("call_expression", "macro_invocation", "assignment_expression", "compound_assignment_expr",
                      "block", "if_expression", "match_expression") and not (
            c.type == "call_expression" and c.text.decode().replace(" ", "").endswith(".len()"))
           for c in _walk(cond)):
        return None
    return " ".join(text.split())


class Plan:
    """The annotated file for one target function."""

    def __init__(self, text, func, spec, native=True, vacuity=False):
        from .. import project, universal
        self.native = native
        data, self.kept = reduce(text.encode("utf-8"), func)
        root = _parse(data)
        vet(data, root)
        fns = {_fname(n): n for n in _functions(root)}
        target = fns[func]
        specs = {}
        for name, s in project.source_specs(text, "rust").items():
            if name in fns and name != func:
                specs[name] = s
        edits, self.dropped = [], []
        self.requires, self.ensures, self.columns, self.loops = [], [], [], False
        for name, node in fns.items():
            env, ret = _signature(node)
            env = {k: v[:2] if v else ("other",) for k, v in env.items()}
            if name == func:
                # the claim itself: every clause exactly, or the tool does not apply
                s = spec or {}
                if set(s) - {"requires", "ensures"}:
                    raise Untranslatable("only requires and ensures clauses are stated for Prusti")
                self.requires = [Printer(env, ret, native=native).clause(universal.c_ops(c))
                                 for c in s.get("requires", [])]
                self.ensures = [Printer(env, ret, post=True, native=native).clause(universal.c_ops(c))
                                for c in s.get("ensures", [])]
                req, ens = self.requires, list(self.ensures) + (["false"] if vacuity else [])
            else:
                # a function the target calls: any contract is sound here, because Prusti proves it for
                # that function and checks it at each call. A clause that cannot be stated is left out.
                req, ens, s = [], [], specs.get(name) or {}
                for kind, into, post in (("requires", req, False), ("ensures", ens, True)):
                    for c in s.get(kind, []):
                        try:
                            into.append(Printer(env, ret, post=post, native=native).clause(universal.c_ops(c)))
                        except Untranslatable:
                            self.dropped.append("%s: %s of %s" % (kind, c, name))
            attrs, offsets = "", []
            for c in req:
                attrs += "#[requires(%s)] " % c
            for c in ens:
                offsets.append((len(attrs) + len("#[ensures("), len(attrs) + len("#[ensures(") + len(c)))
                attrs += "#[ensures(%s)] " % c
            if attrs:
                edits.append((node.start_byte, attrs.encode()))
            if name == func:
                start = data.rfind(b"\n", 0, node.start_byte) + 1
                base = len(data[start:node.start_byte].decode("utf-8", "replace"))
                self.line = node.start_point[0] + 1
                self.columns = [(base + a + 1, base + b + 1) for a, b in offsets]
            # Prusti takes the end of some loops to be unreachable for part of the inputs: with only the loop's own condition as
            # an invariant it proves `p > 20 ==> false` for a binary search. `ensures(false)` is still refused, by the other inputs.
            if any(x.type in ("while_expression", "loop_expression", "for_expression") for x in _walk(node)):
                self.loops = True
            # loops: the condition and the written invariants, restated at the start of the body
            written = universal.loop_invariants(text, {"line": node.start_point[0] + 1,
                                                       "end_line": node.end_point[0] + 1}, "rust")
            for loop in _walk(node):
                if loop.type not in ("while_expression", "loop_expression"):
                    continue
                body = _field(loop, "body")
                if body is None or data[body.start_byte:body.start_byte + 1] != b"{":
                    continue
                rows = []
                guard = _guard(data, loop) if loop.type == "while_expression" else None
                if guard:
                    rows.append(guard)
                # the comment sits above the line the loop starts on (a label may precede `while`)
                for c in written.get(loop.start_point[0] + 1, []):
                    try:
                        rows.append(Printer(env, ret, loose=True, native=native).clause(universal.c_ops(c)))
                    except Untranslatable:
                        self.dropped.append("invariant: %s in %s" % (c, name))
                if rows:
                    edits.append((body.start_byte + 1, "".join(" body_invariant!(%s);" % r for r in rows).encode()))
        out = bytearray(data)
        for at, what in sorted(edits, key=lambda e: -e[0]):
            out[at:at] = what
        self.source = bytes(out) + b"\nuse prusti_contracts::*;\n"
        self.spans = {name: (n.start_point[0] + 1, n.end_point[0] + 1) for name, n in fns.items()}


# ------------------------------------------------------------------ the tool

class Prusti(backends.Backend):
    name, langs, method, adapter = "prusti", ("rust",), backends.DEDUCTIVE, True
    trust = ("Prusti's encoding of Rust's MIR into Viper, Viper's verifier and Z3, with overflow, division, index "
             "and panic checks on; the contract as printed for Prusti by AnyProof (integers in i128, with interval "
             "bounds that exclude overflow, and every index guarded); the file is restricted to integers, bools, "
             "slices, arrays, tuples and its own structs and functions, because Prusti assumes that library calls "
             "cannot panic; termination is not proved")
    install = ("release from github.com/viperproject/prusti-dev unpacked under ~/.anyproof/tools/prusti, its pinned "
               "nightly toolchain (rustup toolchain install, see the release's rust-toolchain file) and Java")
    ERROR = re.compile(r"^error(?:\[E\d+\])?: (.*)\n\s*--> unit\.rs:(\d+):(\d+)", re.M)
    TIMEOUT = 120
    _setup = None
    _canary = {}

    # --- installation
    def setup(self):
        """(prusti-rustc, environment) or None."""
        if Prusti._setup is not None:
            return Prusti._setup or None
        Prusti._setup = False
        home = os.path.expanduser("~")
        dirs = [os.path.join(b, "prusti") for b in filter(None, [os.environ.get("ANYPROOF_TOOLS"),
                                                                 os.path.join(home, ".anyproof", "tools")])]
        exe = backends.find_tool("prusti-rustc", dirs)
        if not exe or struct.calcsize("P") != 8:
            return None
        where = os.path.dirname(os.path.realpath(exe))
        channel = None
        try:
            with open(os.path.join(where, "rust-toolchain"), encoding="utf-8") as fh:
                m = re.search(r'channel\s*=\s*"([^"]+)"', fh.read())
                channel = m and m.group(1)
        except OSError:
            pass
        lib = None
        if channel:
            base = os.environ.get("RUSTUP_HOME") or os.path.join(home, ".rustup")
            hits = sorted(glob.glob(os.path.join(base, "toolchains", channel + "-*", "lib")))
            lib = hits[0] if hits else None
            if lib is None:
                rustup = backends.find_tool("rustup", ["/opt/homebrew/bin", "/usr/local/bin"])
                try:
                    r = procs.call([rustup, "run", channel, "rustc", "--print", "sysroot"], capture_output=True,
                                       text=True, timeout=30) if rustup else None
                    if r and r.returncode == 0 and os.path.isdir(os.path.join(r.stdout.strip(), "lib")):
                        lib = os.path.join(r.stdout.strip(), "lib")
                except (OSError, subprocess.TimeoutExpired):
                    pass
        if lib is None:
            return None
        # nothing of the caller's Prusti configuration reaches the run
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRUSTI_")}
        for var in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
            env[var] = lib + (os.pathsep + env[var] if env.get(var) else "")
        env["PRUSTI_CHECK_OVERFLOWS"] = "true"
        java = self.java_home(env)
        if java:
            env["JAVA_HOME"] = java
        Prusti._setup = (exe, env)
        return Prusti._setup

    @staticmethod
    def java_home(env):
        """Prusti loads the JVM from JAVA_HOME, or from the `java` on PATH. When neither is there,
        the usual places are tried; None leaves the search to Prusti."""
        from shutil import which
        cur = env.get("JAVA_HOME")
        if cur and os.path.isdir(cur):
            return cur
        on_path = which("java", path=env.get("PATH"))
        if on_path and on_path != "/usr/bin/java":      # macOS has a stub there when no JDK is installed
            return None
        if sys.platform == "darwin" and os.path.exists("/usr/libexec/java_home"):
            try:
                r = procs.call(["/usr/libexec/java_home"], capture_output=True, text=True, timeout=10)
                if r.returncode == 0 and os.path.isdir(r.stdout.strip()):
                    return r.stdout.strip()
            except (OSError, subprocess.TimeoutExpired):
                pass
        for pat in ("/opt/homebrew/opt/openjdk*/libexec/openjdk.jdk/Contents/Home",
                    "/usr/local/opt/openjdk*/libexec/openjdk.jdk/Contents/Home", "/usr/lib/jvm/*"):
            hits = sorted(glob.glob(pat))
            if hits:
                return hits[-1]
        return None

    def detect(self):
        made = self.setup()
        if not made:
            return None
        try:        # this starts the JVM lookup too: without Java, Prusti stops here
            r = procs.call([made[0], "--version"], capture_output=True, text=True, timeout=30, env=made[1])
        except (OSError, subprocess.TimeoutExpired):
            return None
        m = re.search(r"Prusti version: [^\n]*", r.stdout + r.stderr)
        return m.group(0)[:80] if r.returncode == 0 and m else None

    # --- running
    def run(self, source, seconds):
        """(exit status or None on a timeout, output, seconds taken)."""
        exe, env = self.setup()
        began = time.time()
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.rs"), "wb") as fh:
                fh.write(source)
            p = procs.Popen([exe, "--edition=2021", "--crate-type=lib", "unit.rs"], cwd=d, env=env,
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

    def both(self, text, func, spec, plan, seconds):
        """The run that decides, and beside it the run that asks for `ensures(false)` (see check).
        Returns (exit status, output, seconds, (exit status, output) of the second run or None)."""
        from concurrent.futures import ThreadPoolExecutor
        probe = Plan(text, func, spec, native=plan.native, vacuity=True)
        began = time.time()
        with ThreadPoolExecutor(2) as pool:
            first, second = pool.submit(self.run, plan.source, seconds), pool.submit(self.run, probe.source, seconds)
            (code, out, _), (c2, o2, _) = first.result(), second.result()
        return code, out, time.time() - began, (c2, o2)

    def errors(self, out):
        return [(int(line), int(col), msg.strip()) for msg, line, col in self.ERROR.findall(out)]

    def clean(self, code, out, functions):
        """True only when Prusti says the whole file verified."""
        m = re.search(r"Verification of (\d+) items", out)
        return (code == 0 and m is not None and int(m.group(1)) >= functions and "[Prusti" not in out
                and not re.search(r"^error", out, re.M) and "panicked" not in out)

    def checks_active(self):
        """None when, in this installation and environment, Prusti reports each of the failures a
        proof is taken to exclude; otherwise what is wrong."""
        key = self.setup()[0]
        if key not in Prusti._canary:
            code, out, _ = self.run(CANARY.encode(), self.TIMEOUT)
            lines = {line for line, _, msg in self.errors(out) if msg.startswith("[Prusti: verification error]")}
            if code is None:
                Prusti._canary[key] = "its self-check timed out"
            elif "Failed to find JVM" in out:
                Prusti._canary[key] = "it found no Java (set JAVA_HOME)"
            elif lines != CANARY_FAIL or not re.search(r"Verification of 16 items", out):
                missed = sorted(CANARY_FAIL - lines)
                Prusti._canary[key] = ("its self-check failed: %s" % (
                    "functions that overflow, index out of range or break their contract were accepted (lines %s "
                    "of the self-check)" % ", ".join(map(str, missed)) if missed else "unexpected output"))
            else:
                Prusti._canary[key] = None
        return Prusti._canary[key]

    def check(self, text, lang, func, spec, options):
        if lang != "rust" or not self.setup():
            return None
        if spec and spec.get("raises"):
            return None
        try:
            plan = Plan(text, func, spec)
        except (Untranslatable, Refused, SyntaxError, ValueError, KeyError, AttributeError, RecursionError,
                UnicodeError):
            return None          # never check a different claim from the one written
        if plan.loops:
            return {"status": "unsupported", "reason": "a proof by Prusti is not taken for code with a loop: it was seen to take the end of a loop to be unreachable for some inputs, and so to prove a false contract"}
        seconds = options.get("prusti_timeout", self.TIMEOUT)
        off = self.checks_active()
        if off:
            return {"status": "inconclusive", "reason": "Prusti was not used: %s" % off}
        code, out, took, probed = self.both(text, func, spec, plan, seconds)
        if code is not None and re.search(r"^error\[E\d+\]", out, re.M):
            # a comparison printed in the operands' own type did not type-check: print it in i128
            plan = Plan(text, func, spec, native=False)
            code, out, more, probed = self.both(text, func, spec, plan, seconds)
            took += more
        contract = {"requires": plan.requires, "ensures": plan.ensures}
        base = {"translated_contract": contract, "seconds": round(took, 1), "functions_verified": plan.kept}
        if plan.dropped:
            base["notes"] = ["not passed to Prusti (cannot be stated for it): " + "; ".join(plan.dropped[:6])]
        if code is None:
            return dict(base, status="inconclusive", reason="Prusti timed out after %d seconds" % seconds)
        if self.clean(code, out, len(plan.kept)):
            # a contract no input meets, or a function that never returns, proves anything: ask for
            # `false` as well and expect Prusti to refuse exactly that. The refusal also shows that
            # Prusti did verify this function.
            c2, o2 = probed
            if c2 is None:
                return dict(base, status="inconclusive", reason=(
                    "Prusti verified the function, but the check that it refuses `ensures(false)` (some input "
                    "meets the requires clauses and the function returns) timed out after %d seconds" % seconds))
            if self.clean(c2, o2, len(plan.kept)) or not any(
                    line == plan.line and "postcondition" in msg for line, _, msg in self.errors(o2)):
                return dict(base, status="inconclusive", reason=(
                    "Prusti verified the function, but it did not refuse `ensures(false)` under the same "
                    "requires clauses: no input meets them, or the function never returns, so the proof "
                    "would say nothing"))
            others = [n for n in plan.kept if n != func]
            what = ("the contract" if plan.ensures else "the absence of failures") + (
                ", for every input that meets the requires clauses" if plan.requires else ", for every input")
            return dict(base, status="tool_proved",
                        claim="no panic, arithmetic overflow, division by zero or index out of range%s, %s; "
                              "termination is not claimed" % (" and every ensures clause" if plan.ensures else "", (
                                  "for every input that meets the requires clauses" if plan.requires else "for every input")),
                        reason="Prusti proved %s: no panic, overflow or index out of range on machine integers%s%s. "
                               "Termination is not claimed" % (
                                   what, ", and every ensures clause" if plan.ensures else "",
                                   "; the %d function%s it calls (%s) verified too" % (
                                       len(others), "" if len(others) == 1 else "s", ", ".join(others)) if others else ""))
        if "Failed to find JVM" in out:
            return dict(base, status="inconclusive", reason="Prusti found no Java (set JAVA_HOME)")
        found = self.errors(out)
        if not found:
            tail = [x.strip() for x in out.strip().split("\n") if "error" in x.lower() or "panicked" in x]
            return dict(base, status="inconclusive", reason="Prusti could not analyse this file (exit %s)%s" % (
                code, ": " + tail[0][:140] if tail else ""))
        rows = []
        for line, col, msg in found[:6]:
            where = next((n for n, (a, b) in plan.spans.items() if a <= line <= b), None)
            msg = re.sub(r"^\[Prusti: ([^\]]*)\] ", lambda m: "" if m.group(1) == "verification error" else m.group(1) + ": ", msg)
            clause = None
            if line == plan.line and "postcondition" in msg:
                k = next((i for i, (a, b) in enumerate(plan.columns) if a <= col <= b), None)
                if k is not None and spec and k < len(spec.get("ensures", [])):
                    clause = spec["ensures"][k]
            if clause is not None:
                rows.append("it could not prove 'ensures: %s'" % clause)
            else:
                rows.append("%s (line %d%s)" % (msg.rstrip(".")[:150], line, ", in %s" % where if where and where != func else ""))
        return dict(base, status="inconclusive", open_goals=rows,
                    reason="Prusti did not verify the file: %s. A failed proof is not a counterexample" % "; ".join(rows))


BACKEND = Prusti()
