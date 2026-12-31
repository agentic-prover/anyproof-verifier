"""Verus: deductive verification of one Rust function against its written contract.

Verus verifies code written inside its `verus! { ... }` macro. The plug-in writes a new file that
holds only the function asked about: its parameter list and its body are copied byte for byte, the
written requires and ensures clauses are stated in the signature, and each `// invariant:` comment
directly above a loop is stated as that loop's `invariant` clause (none is invented). Nothing else
of the user's file is carried over, so a function that needs another item of the file is not proved.

What a positive result says: Verus proved, for every input that meets the requires clauses, that
every ensures clause holds when the function returns, and that no arithmetic overflow, shift out
of range, division by zero or index out of range happens (Verus checks these in executable code by
default, and this Verus rejects `x + 1` without a bound on `x`). Loops get no `decreases` clause,
so termination is not claimed.

How a clause is stated. A clause is over mathematical integers; in a Verus specification every
integer term is written as `int`, which is unbounded: `(x as int) + (1int)` cannot wrap. Floor
division and modulus are taken for a positive literal divisor only, where Verus's Euclidean
`/` and `%` on `int` agree with them. `a[i]` in a clause is `a@[i]`, which Verus gives some value
for any index; so for every index a clause reads, one more ensures clause is added that says the
index is in range whenever the clause gets that far (its quantifier bounds, the left side of
`&&`, `||`, `==>`). If that cannot be proved the result is inconclusive.

The function is refused (None) unless its body stays inside a small subset that means the same in
and outside `verus!`: integer and bool arithmetic, comparisons, `as` casts between integer types,
`let`, assignment, `if`, `while`, `for` over a range, `return`, `break`, `continue`, indexing a
slice or Vec, `.len()`, and `i32::MAX`-style constants. No calls, macros, references, closures,
`unsafe`, attributes, generics, `mut` parameters; no name that Verus reads as a keyword (`assume`,
`admit`, `assert`, `proof`, ...). The run uses --no-cheating, which makes Verus itself reject
`assume`, `admit` and `external_body`.

A failed proof is not a counterexample: Verus gives no input, so it is reported as inconclusive
with Verus's message.
"""
import ast
import json
import os
import re
import shutil
import subprocess
import tempfile

from .. import procs, backends, langtest, rust_builds
from ..spec import _split_implies

SECONDS = 120
INTS = ("i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize")
INT_RE = "(?:%s)" % "|".join(INTS)
ELEM_RE = "(%s|bool)" % "|".join(INTS)
LITERAL = re.compile(r"^(0x[0-9a-fA-F_]+|0b[01_]+|0o[0-7_]+|[0-9][0-9_]*)%s?$" % INT_RE)

# names Verus (or its macro) gives a meaning of its own; a function that uses one is not taken
WORDS = set("""assume admit assert assert_by assert_forall_by proof spec exec ghost Ghost tracked Tracked verifier
external external_body requires ensures invariant invariant_except_break invariant_ensures decreases recommends
returns forall exists choose old final fin int nat real open closed broadcast global reveal reveal_with_fuel
hide by via when opens_invariants no_unwind is has matches implies calc verus vstd builtin trigger auto
arbitrary unreached unimplemented layout size_of axiom uninterp atomic default_ensures after_borrow
result main unsafe""".split())

BINARY = {"+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "&", "|", "^", "<<", ">>"}
COMPARE = {"==", "!=", "<", "<=", ">", ">="}
COMPOUND = {"+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}
LEAVES = {"integer_literal", "boolean_literal", "identifier", "primitive_type", "line_comment", "block_comment",
          "mutable_specifier", "scoped_identifier"}
INNER = {"block", "let_declaration", "expression_statement", "if_expression", "else_clause", "while_expression",
         "for_expression", "return_expression", "break_expression", "continue_expression", "assignment_expression",
         "compound_assignment_expr", "binary_expression", "unary_expression", "parenthesized_expression",
         "type_cast_expression", "index_expression", "call_expression", "range_expression"}


class No(Exception):
    """The function or its contract is outside what is stated exactly for Verus."""


def _tx(n):
    return n.text.decode()


def _kind_of_type(text):
    """int, bool, ("seq", element kind, written through &mut) or None, for a type as written."""
    t = re.sub(r"\s+", "", text)
    if t in INTS:
        return "int"
    if t == "bool":
        return "bool"
    m = re.fullmatch(r"(&mut|&)?(?:\[%s\]|Vec<%s>)" % (ELEM_RE, ELEM_RE), t)
    if not m or (m.group(2) and not m.group(1)):        # a bare [T] is not a parameter type
        return None
    elem = m.group(2) or m.group(3)
    return ("seq", "bool" if elem == "bool" else "int", t.startswith("&mut"))


def read_function(text, func):
    """What is needed of the function, or No. Byte offsets are into the UTF-8 source."""
    from .. import front_ts
    data = text.encode()
    root = front_ts.parser("rust").parse(data).root_node
    found = [n for n in root.children if n.type == "function_item" and n.child_by_field_name("name") is not None
             and _tx(n.child_by_field_name("name")) == func]
    if len(found) != 1:
        raise No("the function is not a single item at the top of the file")
    fn = found[0]
    if fn.has_error:
        raise No("the function could not be read")
    if func in WORDS or func.startswith("ap_"):
        raise No("the function's name")
    before = fn.prev_named_sibling
    while before is not None and before.type in ("line_comment", "block_comment"):
        before = before.prev_named_sibling
    if before is not None and before.type in ("attribute_item", "inner_attribute_item"):
        raise No("the function carries an attribute")
    params, ret, body = fn.child_by_field_name("parameters"), fn.child_by_field_name("return_type"), \
        fn.child_by_field_name("body")
    for c in fn.children:
        if c.is_named and c.type not in ("visibility_modifier", "identifier", "parameters", "block", "line_comment",
                                         "block_comment") and c != ret:
            raise No("the function has %s" % c.type.replace("_", " "))
    if params is None or body is None:
        raise No("the function could not be read")
    env, names = {}, []
    for p in params.children:
        if not p.is_named or p.type in ("line_comment", "block_comment"):
            continue
        pat, ty = p.child_by_field_name("pattern"), p.child_by_field_name("type")
        if p.type != "parameter" or pat is None or ty is None or pat.type != "identifier" or any(
                c.type == "mutable_specifier" for c in p.children):
            raise No("a parameter that is not a plain name with a type")
        name, kind = _tx(pat), _kind_of_type(_tx(ty))
        if kind is None:
            raise No("the type of parameter %s" % name)
        if name in WORDS or name.startswith("ap_") or name in env:
            raise No("the parameter name %s" % name)
        env[name] = kind
        names.append((name, re.sub(r"\s+", " ", _tx(ty)).strip(), kind))
    rkind = None
    if ret is not None:
        rkind = _kind_of_type(_tx(ret))
        if rkind is None or (rkind not in ("int", "bool") and not re.sub(r"\s+", "", _tx(ret)).startswith("Vec<")):
            raise No("the result type")
    loops, local = [], {}
    _walk(body, data, loops, local)
    return {"data": data, "fn": fn, "params": names, "env": env, "ret": _tx(ret) if ret is not None else None,
            "rkind": rkind, "body": body, "loops": loops, "locals": local,
            "param_text": data[params.start_byte:params.end_byte].decode()}


def _walk(n, data, loops, local, top=True):
    """Refuse (No) any construct outside the subset; collect the loops and the kinds of the locals."""
    t = n.type
    if n.is_missing or t == "ERROR":
        raise No("the function could not be read")
    if not n.is_named:
        return
    if t in LEAVES:
        text = _tx(n)
        if t == "identifier" and (text in WORDS or text.startswith("ap_")):
            raise No("the name %s, which Verus reads in its own way" % text)
        if t == "integer_literal" and not LITERAL.match(text):
            raise No("the literal %s" % text)
        if t == "primitive_type" and text not in INTS and text != "bool":
            raise No("the type %s" % text)
        if t == "scoped_identifier" and not re.fullmatch(r"%s::(MIN|MAX)" % INT_RE, text):
            raise No("the path %s" % text)
        return
    if t not in INNER:
        raise No("the body uses %s" % t.replace("_", " "))
    kids = [c for c in n.children if c.is_named and c.type not in ("line_comment", "block_comment")]
    if t == "let_declaration":
        pat, ty, alt = n.child_by_field_name("pattern"), n.child_by_field_name("type"), n.child_by_field_name("alternative")
        val = n.child_by_field_name("value")
        if pat is None or pat.type != "identifier" or alt is not None or (ty is not None and ty.type != "primitive_type"):
            raise No("a let that is not a plain name of an integer or bool type")
        kind = _kind_of_type(_tx(ty)) if ty is not None else (
            "bool" if val is not None and (val.type == "boolean_literal" or (val.type == "binary_expression" and _tx(
                val.child_by_field_name("operator")) in COMPARE | {"&&", "||"}) or (
                val.type == "unary_expression" and _tx(val).startswith("!"))) else "int")
        local.setdefault(_tx(pat), kind)
    elif t == "binary_expression":
        op = _tx(n.child_by_field_name("operator"))
        if op not in BINARY:
            raise No("the operator %s" % op)
        if op in COMPARE:
            for side in (n.child_by_field_name("left"), n.child_by_field_name("right")):
                if side.type == "binary_expression" and _tx(side.child_by_field_name("operator")) in COMPARE:
                    raise No("a chain of comparisons")
    elif t == "unary_expression":
        if n.children[0].type not in ("-", "!"):
            raise No("the operator %s" % n.children[0].type)
    elif t == "compound_assignment_expr":
        if _tx(n.child_by_field_name("operator")) not in COMPOUND:
            raise No("a compound assignment")
    elif t == "assignment_expression":
        if n.child_by_field_name("left").type not in ("identifier", "index_expression"):
            raise No("an assignment to something that is not a name or an element")
    elif t == "type_cast_expression":
        ty = n.child_by_field_name("type")
        if ty.type != "primitive_type" or _tx(ty) not in INTS:
            raise No("a cast to a type that is not an integer type")
    elif t == "call_expression":
        f, args = n.child_by_field_name("function"), n.child_by_field_name("arguments")
        if not (f is not None and f.type == "field_expression" and f.child_by_field_name("value").type == "identifier"
                and _tx(f.child_by_field_name("field")) == "len" and args is not None and not args.named_children):
            raise No("a call")
        _walk(f.child_by_field_name("value"), data, loops, local, False)
        return
    elif t == "if_expression":
        if n.child_by_field_name("condition").type in ("let_condition", "let_chain"):
            raise No("if let")
    elif t in ("while_expression", "for_expression"):
        if t == "while_expression" and n.child_by_field_name("condition").type in ("let_condition", "let_chain"):
            raise No("while let")
        if t == "for_expression":
            pat, val = n.child_by_field_name("pattern"), n.child_by_field_name("value")
            if pat is None or val is None or val.type != "range_expression" or _tx(pat) != "_" and pat.type != "identifier":
                raise No("a for loop that is not over a range of integers")
            ends = [c for c in val.children if c.is_named]
            if len(ends) != 2 or [c.type for c in val.children if not c.is_named] != [".."]:
                raise No("a for loop that is not over lo..hi")
            if pat.type == "identifier":
                local.setdefault(_tx(pat), "int")
            for e in ends:
                _walk(e, data, loops, local, False)
            _walk(n.child_by_field_name("body"), data, loops, local, False)
            loops.append(n)
            return
        loops.append(n)
    elif t == "range_expression":
        raise No("a range outside a for loop")
    elif t in ("break_expression", "continue_expression"):
        if kids:
            raise No("break or continue with a label or a value")
    for c in n.children:
        _walk(c, data, loops, local, False)


class Clause:
    """Prints a clause of the contract language as a Verus specification expression over `int`.
    mode: "requires" (entry state), "ensures" (state on return), "plain" (a proof function over the
    same parameters, borrowed immutably), "invariant" (inside the body)."""

    def __init__(self, env, rkind, mode, local=None):
        self.env, self.rkind, self.mode, self.local = env, rkind, mode, local or {}
        self.guards, self.bound, self.checks = [], [], []

    # --- top: `==>` binds weakest and to the right, as in ap/engine/spec.py
    def clause(self, text):
        t, k = self.top(text)
        if k != "bool":
            raise No("a clause that is not a condition")
        return t

    def top(self, text):
        sp = _split_implies(text)
        if sp:
            a, ka = self.top(sp[0])
            self.guards.append(a)
            try:
                b, kb = self.top(sp[1])
            finally:
                self.guards.pop()
            if ka != "bool" or kb != "bool":
                raise No("==> between things that are not conditions")
            return "(%s ==> %s)" % (a, b), "bool"
        try:
            tree = ast.parse(langtest.c_ops(text.strip()), mode="eval").body
        except (SyntaxError, ValueError):
            raise No("a clause that is not an expression of the clause language")
        return self.go(tree, False)

    def want(self, n, kind, old):
        t, k = self.go(n, old)
        if k != kind:
            raise No("a term of the wrong kind in a clause")
        return t

    def under(self, guard, n, old):
        self.guards.append(guard)
        try:
            return self.go(n, old)
        finally:
            self.guards.pop()

    def seq(self, n, old):
        """(text of a Seq, element kind) for a slice or Vec named in a clause."""
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1 \
                and not n.keywords:
            return self.seq(n.args[0], True)
        if not isinstance(n, ast.Name) or n.id in self.bound:
            raise No("a sequence that is not a parameter")
        if n.id == "result" and self.mode == "ensures" and isinstance(self.rkind, tuple) and "result" not in self.env:
            if old:
                raise No("old(result)")
            return "result@", self.rkind[1]
        kind = self.local.get(n.id) if self.mode == "invariant" and n.id in self.local else self.env.get(n.id)
        if not isinstance(kind, tuple):
            raise No("a sequence that is not a parameter")
        if not kind[2] or self.mode == "plain":
            return "%s@" % n.id, kind[1]
        if self.mode == "requires" or old:
            return "old(%s)@" % n.id, kind[1]
        return ("final(%s)@" if self.mode == "ensures" else "%s@") % n.id, kind[1]

    def name(self, ident, old):
        if ident in self.bound:
            return ident, "int"
        if ident == "result" and "result" not in self.env:
            if self.mode != "ensures" or self.rkind not in ("int", "bool") or old:
                raise No("result where there is none")
            return ("(result as int)", "int") if self.rkind == "int" else ("result", "bool")
        if self.mode == "invariant" and ident in self.local:
            if old:
                raise No("old() of a local variable")
            kind = self.local[ident]
        elif ident in self.env:
            kind = self.env[ident]
        else:
            raise No("the name %s in a clause" % ident)
        if kind == "int":
            return "(%s as int)" % ident, "int"
        if kind == "bool":
            return ident, "bool"
        raise No("a sequence used as a value")

    @staticmethod
    def literal(n):
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub) and isinstance(n.operand, ast.Constant) \
                and type(n.operand.value) is int:
            return -n.operand.value
        return n.value if isinstance(n, ast.Constant) and type(n.value) is int else None

    def quantified(self, var, lo, hi, body, every, old):
        if not isinstance(var, ast.Name) or var.id in WORDS or var.id.startswith("ap_") or not var.id.isidentifier():
            raise No("the bound variable of a quantifier")
        if var.id in self.env or var.id in self.local or var.id in self.bound or var.id == "result":
            raise No("a bound variable that hides another name")     # a guard written outside would be captured
        a, b = self.want(lo, "int", old), self.want(hi, "int", old)
        self.bound.append(var.id)
        rng = "(%s <= %s && %s < %s)" % (a, var.id, var.id, b)
        self.guards.append(rng)
        try:
            c = self.want(body, "bool", old)
        finally:
            self.guards.pop()
            self.bound.pop()
        if every:
            return "(forall|%s: int| %s ==> %s)" % (var.id, rng, c), "bool"
        return "(exists|%s: int| %s && %s)" % (var.id, rng, c), "bool"

    def go(self, n, old):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false"), "bool"
            if type(n.value) is int and n.value < 2 ** 127:
                return "(%dint)" % n.value, "int"
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            return self.name(n.id, old)
        if isinstance(n, ast.BinOp):
            a, b = self.want(n.left, "int", old), self.want(n.right, "int", old)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b), "int"
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                d = self.literal(n.right)
                if d is None or d <= 0:     # floor and Euclidean division agree for a positive divisor only
                    raise No("division by something that is not a positive literal")
                return "(%s %s %s)" % (a, "/" if isinstance(n.op, ast.FloorDiv) else "%", b), "int"
            raise No("an operator in a clause")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.want(n.operand, "bool", old), "bool"
            if isinstance(n.op, ast.USub):
                return "(-%s)" % self.want(n.operand, "int", old), "int"
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            conj, parts = isinstance(n.op, ast.And), []
            for v in n.values:      # a later operand is read only when the earlier ones let it be
                self.guards.append("(%s)" % " && ".join(parts if conj else ["(!%s)" % p for p in parts]) if parts else "true")
                try:
                    parts.append(self.want(v, "bool", old))
                finally:
                    self.guards.pop()
            return "(%s)" % (" && " if conj else " || ").join(parts), "bool"
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            sides = [n.left] + list(n.comparators)
            if len(sides) == 2 and type(n.ops[0]) in (ast.Eq, ast.NotEq):
                try:
                    (a, ea), (b, eb) = self.seq(sides[0], old), self.seq(sides[1], old)
                except No:
                    pass
                else:
                    if ea != eb:
                        raise No("sequences of different element kinds compared")
                    return "(%s(%s =~= %s))" % ("!" if isinstance(n.ops[0], ast.NotEq) else "", a, b), "bool"
            parts, done = [], []
            vals = []
            for i, s in enumerate(sides):      # a chain stops at its first false link
                self.guards.append("(%s)" % " && ".join(done) if done else "true")
                try:
                    vals.append(self.go(s, old))
                finally:
                    self.guards.pop()
                if i:
                    (a, ka), (b, kb), o = vals[i - 1], vals[i], n.ops[i - 1]
                    if type(o) not in ops or ka != kb or ka not in ("int", "bool") or (
                            ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                        raise No("a comparison in a clause")
                    parts.append("(%s %s %s)" % (a, ops[type(o)], b))
                    done = list(parts)
            return "(%s)" % " && ".join(parts), "bool"
        if isinstance(n, ast.IfExp):
            c = self.want(n.test, "bool", old)
            a, ka = self.under(c, n.body, old)
            b, kb = self.under("(!%s)" % c, n.orelse, old)
            if ka != kb or ka not in ("int", "bool"):
                raise No("branches of different kinds")
            return "(if %s { %s } else { %s })" % (c, a, b), ka
        if isinstance(n, ast.Subscript):
            if isinstance(n.slice, ast.Slice):
                raise No("a slice of a sequence")
            s, elem = self.seq(n.value, old)
            i = self.want(n.slice, "int", old)
            self.checks.append((list(self.bound), [g for g in self.guards if g != "true"],
                                "((0int) <= %s && %s < (%s.len() as int))" % (i, i, s)))
            return ("(%s[%s] as int)" % (s, i), "int") if elem == "int" else ("%s[%s]" % (s, i), "bool")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f in ("tdiv", "rem") and len(a) == 2:        # rounds toward zero: read on the absolute value
                d = self.literal(a[1])
                if d is None or d <= 0:
                    raise No("division by something that is not a positive literal")
                x, d, op = self.want(a[0], "int", old), self.want(a[1], "int", old), "/" if f == "tdiv" else "%"
                return "(if %s >= 0 { (%s %s %s) } else { (-((-%s) %s %s)) })" % (x, x, op, d, x, op, d), "int"
            if f == "len" and len(a) == 1:
                return "(%s.len() as int)" % self.seq(a[0], old)[0], "int"
            if f == "old" and len(a) == 1:
                if self.mode not in ("ensures", "invariant"):
                    raise No("old() outside an ensures clause")
                return self.go(a[0], True)
            if f == "implies" and len(a) == 2:
                x = self.want(a[0], "bool", old)
                y, k = self.under(x, a[1], old)
                if k != "bool":
                    raise No("implies of something that is not a condition")
                return "(%s ==> %s)" % (x, y), "bool"
            if f in ("forall", "exists") and len(a) == 4:
                return self.quantified(a[0], a[1], a[2], a[3], f == "forall", old)
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(a[0].generators) == 1:
                g = a[0].generators[0]
                it = g.iter
                if not g.ifs and not g.is_async and isinstance(it, ast.Call) and isinstance(it.func, ast.Name) \
                        and it.func.id == "range" and len(it.args) in (1, 2) and not it.keywords:
                    lo = it.args[0] if len(it.args) == 2 else ast.Constant(0)
                    return self.quantified(g.target, lo, it.args[-1], a[0].elt, f == "all", old)
            if f in ("min", "max") and len(a) == 2:
                x, y = self.want(a[0], "int", old), self.want(a[1], "int", old)
                return "(if %s %s %s { %s } else { %s })" % (x, "<=" if f == "min" else ">=", y, x, y), "int"
            if f == "abs" and len(a) == 1:
                x = self.want(a[0], "int", old)
                return "(if %s < (0int) { (-%s) } else { %s })" % (x, x, x), "int"
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])


def _check_text(bound, guards, cond):
    """An index-in-range obligation as one ensures clause."""
    body = "(%s ==> %s)" % (" && ".join(guards), cond) if guards else cond
    if not bound:
        return body
    names = []
    for b in bound:
        if b not in names:
            names.append(b)
    return "(forall|%s| #![trigger %s] (%s) ==> %s)" % (
        ", ".join("%s: int" % b for b in names), ", ".join("ap_t(%s)" % b for b in names),
        " && ".join("ap_t(%s)" % b for b in names), body)


def generate(text, func, spec):
    """The Verus file, and what is needed to read Verus's answer; or No."""
    spec = spec or {}
    if set(spec) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    info = read_function(text, func)
    data, body, env, rkind = info["data"], info["body"], info["env"], info["rkind"]
    req_text, ens_text = list(spec.get("requires") or []), list(spec.get("ensures") or [])
    requires, plain, ensures, checks = [], [], [], []       # checks: (clause text, obligation)
    for c in req_text:
        requires.append(Clause(env, rkind, "requires").clause(c))
        plain.append(Clause(env, rkind, "plain").clause(c))
        # its index obligations go among the ensures clauses: a requires clause names entry values
        # only (`old(a)` for what is passed by &mut), which read the same in the state on return
        w = Clause(env, rkind, "requires")
        w.clause(c)
        checks += [("requires: " + c, _check_text(*x)) for x in w.checks]
    for c in ens_text:
        w = Clause(env, rkind, "ensures")
        ensures.append(w.clause(c))
        checks += [("ensures: " + c, _check_text(*x)) for x in w.checks]
    # the loops' invariants, from the comments directly above each loop
    src_lines = text.split("\n")
    inserts = []        # (byte offset in the source, [invariant texts], [printed])
    for loop in info["loops"]:
        row, found = loop.start_point[0], []
        k = row - 1
        while k >= 0 and re.match(r"\s*//\s*invariant\s*:", src_lines[k]):
            found.insert(0, src_lines[k].split(":", 1)[1].strip())
            k -= 1
        if not found:
            continue
        printed = [Clause(env, rkind, "invariant", info["locals"]).clause(c) for c in found]
        inserts.append((loop.child_by_field_name("body").start_byte, found, printed))
    inserts.sort()
    # --- the file, row by row; `where` says what each generated row is, for reading Verus's errors
    rows, where = [], {}

    def put(row, what=None):
        rows.append(row)
        if what is not None:
            where[len(rows)] = what
    put("use vstd::prelude::*;")
    put("verus! {")
    extra = 0
    if any("ap_t(" in o for _, o in checks):
        put("spec fn ap_t(ap_k: int) -> bool { true }")      # Verus does not count it as a verified item
    if info["loops"]:
        put("#[verifier::exec_allows_no_decreases_clause]")     # termination is not claimed
        put("#[verifier::loop_isolation(false)]")               # a loop body sees the requires clauses
    put("fn %s%s%s" % (func, info["param_text"], " -> (result: %s)" % info["ret"].strip() if info["ret"] is not None else ""),
        ("signature", None))
    if requires:
        put("    requires")
        for c, t in zip(req_text, requires):
            put("        %s," % t, ("requires", c))
    if ensures or checks:
        put("    ensures")
        for c, t in zip(ens_text, ensures):
            put("        %s," % t, ("ensures", c))
        for c, t in checks:
            put("        %s," % t, ("index", c))
    # the body: the user's bytes, with the invariant clauses put between a loop's head and its block
    first_line = body.start_point[0] + 1
    pieces, at, kept = [], body.start_byte, []
    for off, found, printed in inserts:
        pieces.append(("user", data[at:off].decode()))
        pieces.append(("inv", list(zip(found, printed))))
        at = off
    pieces.append(("user", data[at:body.end_byte].decode()))
    cur, line = "", first_line
    for kind, piece in pieces:
        if kind == "user":
            kept.append(piece)
            parts = piece.split("\n")
            for j, part in enumerate(parts):
                cur += part
                if j < len(parts) - 1:
                    put(cur, ("body", line))
                    cur, line = "", line + 1
        else:
            put(cur, ("body", line))
            put("        invariant")
            for c, t in piece:
                put("            %s," % t, ("invariant", c))
            cur = "    "
    put(cur, ("body", line))
    if "".join(kept).encode() != data[body.start_byte:body.end_byte]:
        raise No("the body could not be carried over unchanged")       # cannot happen; checked all the same
    reach = None
    if plain:
        params = ", ".join("%s: %s" % (n, re.sub(r"^&\s*mut\s+", "&", t)) for n, t, _ in info["params"])
        put("proof fn ap_reach(%s)" % params, ("reach", None))
        put("    requires", ("reach", None))
        for t in plain:
            put("        %s," % t, ("reach", None))
        put("    ensures", ("reach", None))
        put("        false,", ("reach", None))
        reach = len(rows)
        put("{", ("reach", None))
        put("}", ("reach", None))
        extra += 1
    put("fn main() {}")
    put("}")
    return {"program": "\n".join(rows) + "\n", "where": where, "reach": reach, "items": 2 + extra,
            "requires": requires, "ensures": ensures, "checks": [t for _, t in checks],
            "invariants": sum(len(f) for _, f, _ in inserts), "loops": len(info["loops"]),
            "usize": bool(re.search(r"\b[ui]size\b", data[info["fn"].start_byte:info["fn"].end_byte].decode()))}


class Verus(backends.Backend):
    name, langs, method, adapter = "verus", ("rust",), backends.DEDUCTIVE, True
    own_list = ('rust',)          # a full list of constructs of its own, see fence.py
    trust = ("Verus's translation of Rust inside its verus! macro to verification conditions, its vstd "
             "specifications of slices and Vec, and the Z3 solver, accepted without a proof certificate; the "
             "contract as translated to a Verus specification over mathematical integers by AnyProof; the "
             "function is verified alone, with its parameter list and body copied unchanged into a generated "
             "file; termination is not proved")
    install = ("release from github.com/verus-lang/verus, unpacked under $ANYPROOF_TOOLS/verus and linked into "
               "$ANYPROOF_TOOLS/bin, plus the Rust toolchain it names (rustup toolchain install)")

    def tool(self):
        exe = backends.find_tool("verus")
        return os.path.realpath(exe) if exe else None

    def environment(self):
        """Verus starts its Rust toolchain through rustup. A toolchain installed beside the tool
        (<tool folder>/rustup and /cargo) is used when it is there."""
        env = dict(os.environ)
        exe = self.tool()
        dirs = [os.path.dirname(exe)] if exe else []
        rustup = shutil.which("rustup") or os.path.join(os.path.expanduser("~"), ".cargo", "bin", "rustup")
        if os.path.isfile(rustup):
            dirs.append(os.path.dirname(rustup))
        env["PATH"] = os.pathsep.join(dirs + [env.get("PATH", "")])
        if exe:
            base = os.path.dirname(os.path.dirname(exe))
            if os.path.isdir(os.path.join(base, "rustup", "toolchains")):
                env["RUSTUP_HOME"], env["CARGO_HOME"] = os.path.join(base, "rustup"), os.path.join(base, "cargo")
        env.pop("RUSTUP_TOOLCHAIN", None)
        env.pop("RUSTFLAGS", None)
        return env

    def detect(self):
        exe = self.tool()
        if not exe:
            return None
        try:
            r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=30, env=self.environment())
        except (OSError, subprocess.TimeoutExpired):
            return None
        m = re.search(r"Version:\s*(\S+)", r.stdout)
        return "Verus %s" % m.group(1) if r.returncode == 0 and m else None     # fails without its toolchain

    def command(self, exe):
        return [exe, "unit.rs", "--no-cheating", "--output-json", "--error-format=json", "--num-threads", "2",
                "--multiple-errors", "4"]

    @rust_builds.with_own_copies
    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except (No, KeyError, ValueError, AttributeError, TypeError, RecursionError, UnicodeError):
            return None          # never check a different claim from the one written
        exe = self.tool()
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.rs"), "w", encoding="utf-8") as fh:
                fh.write(made["program"])
            try:
                r = procs.call(self.command(exe), capture_output=True, text=True, cwd=d, env=self.environment(),
                                   timeout=options.get("timeout", SECONDS), stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "Verus timed out"}
            except (OSError, TypeError) as e:
                return {"status": "inconclusive", "reason": "Verus could not run: %s" % e}
        return self.judge(made, r, spec or {})

    def judge(self, made, r, spec):
        try:
            got = json.loads(r.stdout[r.stdout.index("{"):])["verification-results"]
        except (ValueError, KeyError, TypeError):
            return {"status": "inconclusive", "reason": "Verus's output was not understood (exit %d)" % r.returncode}
        errors = []
        for row in r.stderr.split("\n"):
            if not row.startswith("{"):
                continue
            try:
                m = json.loads(row)
            except ValueError:
                continue
            if m.get("level") != "error" or str(m.get("message", "")).startswith("aborting due to"):
                continue
            spans = m.get("spans") or []
            lines = [s.get("line_start") for s in spans if s.get("is_primary")] + [s.get("line_start") for s in spans]
            errors.append((str(m.get("message", "")), [x for x in lines if x]))
        translated = {"requires": made["requires"], "ensures": made["ensures"], "index_in_range": made["checks"]}
        if "verified" not in got or got.get("encountered-vir-error"):
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Verus did not accept the function as written for it: %s" % (
                        errors[0][0][:200] if errors else "no message")}
        said, reach, refuted = [], made["reach"] is not None, False
        for message, lines in errors:
            kinds = [made["where"].get(x) for x in lines if made["where"].get(x)]
            if any(k[0] == "reach" for k in kinds):
                refuted = True      # as it should be: `false` does not follow from the requires clauses
                continue
            k = kinds[0] if kinds else ("", None)
            if k[0] == "ensures":
                said.append("the ensures clause '%s' was not proved" % k[1])
            elif k[0] == "index":
                said.append("an index read by '%s' was not shown to be in range" % k[1])
            elif k[0] == "invariant":
                said.append("the invariant '%s': %s" % (k[1], message))
            elif k[0] == "body":
                said.append("line %d: %s" % (k[1], message))
            else:
                said.append(message)
        seen = []
        for s in said:
            if s not in seen:
                seen.append(s)
        verified, failed, items = got.get("verified"), got.get("errors"), made["items"]
        if seen:
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": ("Verus did not prove the function (%s). A failed proof is not a counterexample: "
                               "the function may be correct%s" % ("; ".join(seen)[:400], (
                                   " and need an '// invariant:' comment above its loop" if made["loops"] else "")))}
        if reach and not refuted and (verified, failed) == (items, 0):
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Verus proved that no input meets the requires clauses together, so the contract "
                              "says nothing"}
        expected = items - (1 if reach else 0)
        if (verified, failed) != (expected, 1 if reach else 0) or (reach and not refuted) or (
                not reach and (r.returncode != 0 or got.get("success") is not True)):
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Verus's summary was not the expected one (%s verified, %s errors; %d items expected)"
                              % (verified, failed, expected)}
        wrote = spec.get("requires") or spec.get("ensures")
        claim = ("%sno arithmetic overflow, shift out of range, division by zero or index out of range, for every "
                 "input%s" % ("every ensures clause holds on return, and " if spec.get("ensures") else "",
                              " that meets the requires clauses" if spec.get("requires") else ""))
        notes = []
        if made["loops"]:
            notes.append("termination of the loops is not claimed" + (
                "; the %d written invariant clauses were proved, not assumed" % made["invariants"]
                if made["invariants"] else ""))
        if made["checks"]:
            notes.append("every index a clause reads was proved to be in range")
        if made["usize"]:
            notes.append("usize and isize are taken as 32 or 64 bits wide, both covered")
        return {"status": "tool_proved", "translated_contract": translated, "claim": claim,
                "reason": "Verus verified the function, copied unchanged, %s (%d items verified, no errors): %s%s"
                          % ("against the contract as translated to a Verus specification over mathematical "
                             "integers" if wrote else "without a contract", expected, claim,
                             ". " + "; ".join(notes).capitalize() if notes else "")}


BACKEND = Verus()
