"""GNATprove: deductive verification of one SPARK function against its written contract.

The plug-in writes a package for GNATprove in a new folder. The user's file is its body, with every
line at its number and three kinds of change:

* a subprogram that the function does not need, directly or through others, is blanked out;
* the contract is added to the declaration of the function as aspects, before `is`:
      function Clamp (X, Lo, Hi : Integer) return Integer with Pre => ..., Post => ... is
  and so is the contract written above a subprogram it calls, unless that one has Ada contract
  aspects of its own or its contract cannot be stated; its `Pre` is then checked at every call and
  its `Post` is proved in the same run, not assumed;
* a file that is not a package body is made one as the Ada plug-in does (see `langplugins/ada.py`).
The statements of the subprograms are never changed. The specification written for the package is
empty: the user's own is in a file AnyProof is not given. `pragma SPARK_Mode (On)` holds for all.

Semantics of the clauses: mathematical integers. Every integer term carries its exact range. A term
whose range and whose operands' ranges fit in 64 bits is written in Long_Long_Integer; any other is
written with Ada.Numerics.Big_Numbers.Big_Integers, which GNATprove maps to the unbounded integers of
its logic. GNATprove checks the Long_Long_Integer arithmetic of a contract for overflow, conversions
for range, divisors for zero and indices for bounds, so a clause without a value, or a mistake in
the ranges, is a check that is not proved and never a proof. (The other official way, `-gnato13`,
where assertions are evaluated in overflow mode ELIMINATED, is not used: it covers signed types only,
and `x + y` on a modular type would still wrap in a clause.) `xs[k]` is Xs (Xs'First + k), for every
lower bound the array may have.

Semantics of the code: Ada's. Overflow of a signed type is a check (-gnato11, strict), a modular
type wraps. Proved is, for every input that meets the requires clauses: every run-time check of the
language, every assertion, that no exception is raised, that variables are initialised, that the
subprogram terminates (functions carry the aspect Always_Terminates implicitly, a procedure is given
it), and the ensures clauses. Not covered: exhaustion of the stack or the heap.

"tool_proved" is returned only when all of this holds in GNATprove's own files, not by its exit code
(which is 0 when checks are open):
* `<unit>.spark` (JSON): the proof phase ended; every entity is analysed completely; no subprogram
  is skipped; no `pragma Assume`; every item of flow analysis and proof has the severity "info" and is
  not suppressed; a proved postcondition and a proved termination are listed for the function;
* `gnatprove.out`: "flow analyzed (0 errors, 0 checks, ...) and proved" for the function and for every
  subprogram it needs.

Refused (None): `pragma Assume`, `pragma Annotate` (justifications, skipped proofs), any SPARK_Mode
that is not On, 'Valid, type predicates and invariants, an Ada contract on the function itself (it
would be assumed beside `requires`), a needed subprogram whose body is elsewhere or generic, operators
declared by the file, library units with contracts of their own that would be trusted, and parameters
of types other than integers, Boolean, String and unconstrained arrays of integers or Booleans.
"""
import ast
import json
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import ada
from ..spec import _split_implies

SECONDS = 180           # the whole run
VC_SECONDS = 5          # each prover on each formula
LONG = (-(2 ** 63), 2 ** 63 - 1)
WITHS = {"interfaces", "ada", "ada.numerics"}
FORBIDDEN = {"assume", "annotate", "overflow_mode", "assertion_policy", "check", "check_policy", "debug_policy", "valid",
             "valid_scalars", "potentially_invalid", "predicate", "static_predicate", "dynamic_predicate", "ghost_predicate",
             "predicate_failure", "type_invariant", "invariant", "default_initial_condition", "initial_condition",
             "abstract_state", "refined_state", "refined_post", "refined_global", "refined_depends", "part_of", "initializes",
             "relaxed_initialization", "exceptional_cases", "program_exit", "exit_cases", "no_return", "always_terminates",
             "unchecked_union", "extensions_allowed", "profile", "eliminate", "no_caching", "side_effects", "spark",
             "volatile_function", "async_readers", "async_writers", "effective_reads", "effective_writes", "class", "tagged"}
OWN = {"global", "depends", "inline", "spark_mode", "subprogram_variant"}      # aspects the function itself may have
CONTRACT = {"pre", "post", "contract_cases", "precondition", "postcondition", "test_case"}
UNIT = """project Unit is
   for Source_Dirs use (".");
   for Object_Dir use "obj";
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnato11");
      for Local_Configuration_Pragmas use "spark.adc";
   end Compiler;
end Unit;
"""
SUPPORT = {"unit.gpr": UNIT, "spark.adc": "pragma SPARK_Mode (On);\n",
           "ap_big.ads": "with Ada.Numerics.Big_Numbers.Big_Integers;\n"
                         "package Ap_Big renames Ada.Numerics.Big_Numbers.Big_Integers;\n",
           "ap_conv.ads": "with Ap_Big, Interfaces;\npackage Ap_Conv is\n   subtype L is Long_Long_Integer;\n"
                          "   subtype M is Interfaces.Unsigned_64;\n   package S is new Ap_Big.Signed_Conversions (Long_Long_Integer);\n"
                          "   package U is new Ap_Big.Unsigned_Conversions (Interfaces.Unsigned_64);\nend Ap_Conv;\n"}


class No(Exception):
    """The function or its contract is outside what is stated exactly for GNATprove."""


# ------------------------------------------------------------------ the clauses

def _fits(lo, hi):
    return lo is not None and hi is not None and LONG[0] <= lo and hi <= LONG[1]


def _add(a, b):
    return None if a is None or b is None else a + b


def _neg(a):
    return None if a is None else -a


class Int:
    """An integer term: its range (None: unbounded), its text in Long_Long_Integer (None when the term or
    a part of it may leave 64 bits) and its text as a Big_Integer. The range only chooses between the
    two texts: GNATprove checks the first for overflow."""

    def __init__(self, lo, hi, long, big):
        self.lo, self.hi, self.big = lo, hi, big
        self.long = long if long is not None and _fits(lo, hi) else None


class Seq:
    def __init__(self, text, info, type_text, old=""):
        self.text, self.info, self.type = text + old, info, re.sub(r"\s", "", type_text).lower()


def _const(v):
    return Int(v, v, "Ap_Conv.L'(%d)" % v, "%d" % v)


def _of_long(text, lo, hi):
    return Int(lo, hi, text, "Ap_Conv.S.To_Big_Integer (%s)" % text)


def _big(op, *args):
    return 'Ap_Big."%s" (%s)' % (op, ", ".join(args))


def _value(text, info):
    """The term for an Ada expression of a type of the file."""
    if info["kind"] == "bool":
        return text
    if info["kind"] != "int":
        raise No("a value that is not an integer or a Boolean in a clause")
    if info["hi"] <= LONG[1]:
        return _of_long("Ap_Conv.L (%s)" % text, info["lo"], info["hi"])
    return Int(info["lo"], info["hi"], None, "Ap_Conv.U.To_Big_Integer (Ap_Conv.M (%s))" % text)


class Clause:
    """Prints a clause of the contract language as an Ada condition that is exact over the integers."""

    def __init__(self, params, ret, name, post):
        self.params, self.ret, self.func, self.post = params, ret, name, post      # {name: (type text, info, mode)}
        self.fresh = 0

    def clause(self, text):
        t = self.top(text)
        if not isinstance(t, str):
            raise No("a clause that is not a condition")
        return t

    def top(self, text):
        sp = _split_implies(text)
        if sp:
            a, b = self.top(sp[0]), self.top(sp[1])
            if not isinstance(a, str) or not isinstance(b, str):
                raise No("==> between things that are not conditions")
            return "(not %s or else %s)" % (a, b)
        try:
            tree = ada.rename(langtest.clause_tree(text), list(self.params))
        except (langtest.Unreadable, ValueError, RecursionError):
            raise No("a clause that is not an expression of the clause language")
        return self.go(tree, {}, False)

    def cond(self, n, bound, old):
        t = self.go(n, bound, old)
        if not isinstance(t, str):
            raise No("a number or a list where a condition is needed")
        return t

    def num(self, n, bound, old):
        t = self.go(n, bound, old)
        if not isinstance(t, Int):
            raise No("something else where a number is needed")
        return t

    def seq(self, n, bound, old):
        t = self.go(n, bound, old)
        if not isinstance(t, Seq):
            raise No("something else where a list is needed")
        return t

    def name(self, ident, bound, old):
        if ident in bound:
            return bound[ident]
        if ident == "result":
            if not self.post or self.ret is None:
                raise No("result where there is none")
            text, info, tail, ty = "%s'Result" % self.func, self.ret.info, "", str(self.ret)
        elif ident in self.params:
            ty, info, mode = self.params[ident]
            text, tail = ident, "'Old" if old and self.post and mode == "in out" else ""
        else:
            raise No("the name %s in a clause" % ident)
        if info is None or info["kind"] == "float":
            raise No("a value of the type %s in a clause" % ty)
        return Seq(text, info, ty, tail) if info["kind"] in ("list", "str") else _value(text + tail, info)

    @staticmethod
    def compare(a, op, b):
        if a.long is not None and b.long is not None:
            return "(%s %s %s)" % (a.long, op, b.long)
        return "(not %s)" % _big("=", a.big, b.big) if op == "/=" else _big(op, a.big, b.big)

    @staticmethod
    def choice(c, a, b):
        return Int(None if None in (a.lo, b.lo) else min(a.lo, b.lo), None if None in (a.hi, b.hi) else max(a.hi, b.hi),
                   "(if %s then %s else %s)" % (c, a.long, b.long) if a.long and b.long else None,
                   "(if %s then %s else %s)" % (c, a.big, b.big))

    @staticmethod
    def plus(a, b, minus=False):
        lo, hi = (_add(a.lo, _neg(b.hi)), _add(a.hi, _neg(b.lo))) if minus else (_add(a.lo, b.lo), _add(a.hi, b.hi))
        op = "-" if minus else "+"
        return Int(lo, hi, "(%s %s %s)" % (a.long, op, b.long) if a.long and b.long else None, _big(op, a.big, b.big))

    def divide(self, f, a, b):
        """fdiv, fmod, tdiv, rem. Big_Integers has Ada's operators: "/" rounds toward zero, "mod" has the sign of
        the divisor, as % has here; each has a check that the divisor is not zero."""
        d = b.lo if b.lo == b.hi and b.lo is not None and b.lo > 0 else None
        if f == "fmod":
            return Int(0 if d else None, d - 1 if d else None, "(%s mod %s)" % (a.long, b.long) if d and a.long else None,
                       _big("mod", a.big, b.big))
        if f == "rem":
            return Int(1 - d if d else None, d - 1 if d else None, "(%s rem %s)" % (a.long, b.long) if d and a.long else None,
                       _big("rem", a.big, b.big))
        known = d is not None and a.lo is not None and a.hi is not None
        if f == "tdiv":
            cut = lambda v: v // d if v >= 0 else -(-v // d)
            return Int(cut(a.lo) if known else None, cut(a.hi) if known else None,
                       "(%s / %s)" % (a.long, b.long) if known and a.long else None, _big("/", a.big, b.big))
        whole = known and a.long and _fits(a.lo - (d - 1), a.hi)
        return Int(a.lo // d if known else None, a.hi // d if known else None,
                   "((%s - %s mod %s) / %s)" % (a.long, a.long, b.long, b.long) if whole else None,
                   _big("/", _big("-", a.big, _big("mod", a.big, b.big)), b.big))

    def quantified(self, var, lo, hi, body, bound, old, every):
        self.fresh += 1
        q = "Ap_Q%d" % self.fresh
        last = self.plus(hi, _const(1), minus=True)
        as_long = lambda t: t.long or "Ap_Conv.S.From_Big_Integer (%s)" % t.big        # the conversion is checked
        inner = dict(bound)
        inner[var] = _of_long(q, LONG[0] if lo.lo is None else max(lo.lo, LONG[0]), LONG[1] if last.hi is None else min(last.hi, LONG[1]))
        return "(for %s %s in Ap_Conv.L range %s .. %s => %s)" % (
            "all" if every else "some", q, as_long(lo), as_long(last), self.cond(body, inner, old))

    def length(self, s):
        return _of_long("Ap_Conv.L'(%s'Length)" % s.text, 0, max(0, s.info["ihi"] - s.info["ilo"] + 1))

    def item(self, s, i):
        if s.info["kind"] != "list":
            raise No("a character in a clause")
        first = _of_long("Ap_Conv.L (%s'First)" % s.text, s.info["ilo"], s.info["ihi"])
        at = self.plus(first, i)
        place = at.long or "Ap_Conv.S.From_Big_Integer (%s)" % at.big
        return _value("%s (%s (%s))" % (s.text, s.info["index"], place), s.info["elem"])

    def go(self, n, bound, old):
        again = lambda x: self.go(x, bound, old)
        cond, num = lambda x: self.cond(x, bound, old), lambda x: self.num(x, bound, old)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "Standard.True" if n.value else "Standard.False"
            if type(n.value) is int and n.value >= 0:
                return _const(n.value)
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            return self.name(n.id, bound, old)
        if isinstance(n, ast.BinOp):
            a, b = num(n.left), num(n.right)
            if isinstance(n.op, (ast.Add, ast.Sub)):
                return self.plus(a, b, isinstance(n.op, ast.Sub))
            if isinstance(n.op, ast.Mult):
                ends = [a.lo, a.hi, b.lo, b.hi]
                all_ = [] if None in ends else [x * y for x in ends[:2] for y in ends[2:]]
                return Int(min(all_) if all_ else None, max(all_) if all_ else None,
                           "(%s * %s)" % (a.long, b.long) if a.long and b.long else None, _big("*", a.big, b.big))
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return self.divide("fdiv" if isinstance(n.op, ast.FloorDiv) else "fmod", a, b)
            raise No("an operator in a clause")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(not %s)" % cond(n.operand)
            if isinstance(n.op, ast.USub):
                a = num(n.operand)
                return Int(_neg(a.hi), _neg(a.lo), "(-%s)" % a.long if a.long else None, _big("-", a.big))
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" and then " if isinstance(n.op, ast.And) else " or else ").join(cond(v) for v in n.values)
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "=", ast.NotEq: "/=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            terms = [again(x) for x in [n.left] + list(n.comparators)]
            parts = []
            for o, a, b in zip(n.ops, terms, terms[1:]):
                if type(o) not in ops or type(a) is not type(b):
                    raise No("a comparison in a clause")
                if isinstance(a, Int):
                    parts.append(self.compare(a, ops[type(o)], b))
                elif type(o) not in (ast.Eq, ast.NotEq) or isinstance(a, Seq) and a.type != b.type:
                    raise No("a comparison in a clause")
                else:       # Ada compares arrays by length and elements, whatever their bounds
                    parts.append("(%s %s %s)" % (a if isinstance(a, str) else a.text, ops[type(o)], b if isinstance(b, str) else b.text))
            return "(%s)" % " and then ".join(parts)
        if isinstance(n, ast.IfExp):
            c, a, b = cond(n.test), again(n.body), again(n.orelse)
            if isinstance(a, str) and isinstance(b, str):
                return "(if %s then %s else %s)" % (c, a, b)
            if isinstance(a, Int) and isinstance(b, Int):
                return self.choice(c, a, b)
            raise No("branches that are not two numbers or two conditions")
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            return self.item(self.seq(n.value, bound, old), num(n.slice))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1:
                return self.go(a[0], bound, True)
            if f == "len" and len(a) == 1:
                return self.length(self.seq(a[0], bound, old))
            if f == "implies" and len(a) == 2:
                return "(not %s or else %s)" % (cond(a[0]), cond(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return self.quantified(a[0].id, num(a[1]), num(a[2]), a[3], bound, old, f == "forall")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(a[0].generators) == 1:
                g = a[0].generators[0]
                r = g.iter
                if not g.ifs and isinstance(g.target, ast.Name) and isinstance(r, ast.Call) and isinstance(
                        r.func, ast.Name) and r.func.id == "range" and len(r.args) in (1, 2) and not r.keywords:
                    lo = num(r.args[0]) if len(r.args) == 2 else _const(0)
                    return self.quantified(g.target.id, lo, num(r.args[-1]), a[0].elt, bound, old, f == "all")
            if f in ("min", "max") and len(a) == 2:
                x, y = num(a[0]), num(a[1])
                return self.choice(self.compare(x, "<=" if f == "min" else ">=", y), x, y)
            if f == "abs" and len(a) == 1:
                x = num(a[0])
                top = None if None in (x.lo, x.hi) else max(abs(x.lo), abs(x.hi))
                return Int(0, top, "(abs %s)" % x.long if x.long else None, _big("abs", x.big))
            if f in ("tdiv", "rem") and len(a) == 2:
                return self.divide(f, num(a[0]), num(a[1]))
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])


def aspects(spec, sub, types):
    """The aspects that state a contract for a subprogram, and the same clause by clause; or No."""
    spec = spec or {}
    if set(spec) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    params = {p: (t, types.get(t), mode) for p, mode, t in sub.params}
    if len({p.lower() for p in params} - {"result", "old", "len"}) != len(sub.params):
        raise No("a parameter name")
    ret = None
    if sub.ret:
        ret = ada.Ty(sub.ret)
        ret.info = types.get(sub.ret)
    pre = [Clause(params, ret, sub.name, False).clause(c) for c in spec.get("requires") or []]
    post = [Clause(params, ret, sub.name, True).clause(c) for c in spec.get("ensures") or []]
    out = []
    if pre:
        out.append("Pre => %s" % " and then ".join(pre))
    if post:
        out.append("Post => %s" % " and then ".join(post))
    return out, pre, post


# ------------------------------------------------------------------ the source

def aspect_names(f, sub):
    """The names of the aspects a declaration has."""
    if not sub.aspects:
        return []
    _, i, e = sub.aspects
    out, depth, first = [], 0, True
    for x in f.t[i + 1:e]:
        if first and x.kind == "id":
            out.append(x.low)
        first = False
        depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(x.text, 0) if x.kind == "sym" else 0
        if depth == 0 and x.text == ",":
            first = True
    return out


def forbid(f):
    """Raises No for text that would let GNATprove assume something, or skip something."""
    if ada.outside(f):
        raise No("a file the Ada plug-in does not run: %s" % ada.outside(f))
    for i, x in enumerate(f.t):
        if x.kind == "id" and (x.low in FORBIDDEN or x.low.startswith("ap_")):
            raise No("the file uses %s" % x.text)
        if x.low == "pragma" and f.tok(i + 1).low in CONTRACT | {"pre_class", "post_class"}:
            raise No("a contract written as a pragma")
        if x.kind == "id" and x.low == "spark_mode":
            after = [y.low for y in f.t[i + 1:i + 3]]
            if after[:1] not in ([","], ["is"], [";"]) and after not in (["=>", "on"], ["(", "on"]):
                raise No("a SPARK_Mode that is not On")


def generate(text, func, spec):
    """The files for GNATprove and what is needed to read its answer; or No."""
    from .. import project
    try:
        f = ada.File(text)
    except ada.No as e:
        raise No(str(e))
    if set(f.withs) - WITHS:
        raise No("a library unit whose contracts would be trusted")
    if any(s.name.startswith('"') for s in f.subs):
        raise No("an operator declared by the file")
    level = 0 if f.shape == "subprograms" else 1
    subs = {}
    for s in f.subs:
        if len(s.inside) == level:
            subs.setdefault(s.name.lower(), []).append(s)
    if func.lower() not in subs:
        raise No("the function was not found")
    top = [s for ss in subs.values() for s in ss]
    words = lambda a, b: {x.low for x in f.t if x.kind == "id" and a <= x.at < b}
    rest = {x.low for x in f.t if x.kind == "id" and x.at >= f.start and not any(s.start <= x.at < s.end for s in top)}
    taken, todo = [], [func.lower()] + sorted(rest & set(subs))
    while todo:
        name = todo.pop(0)
        if name in taken:
            continue
        taken.append(name)
        code = [s for s in subs[name] if s.form in ("body", "expr")]
        decls = [s for s in subs[name] if s.form == "decl"]
        if any(s.generic for s in subs[name]) or len(code) != 1 or len(decls) > 1 or len(code) + len(decls) != len(subs[name]):
            raise No("%s has no body here, or is overloaded or generic" % subs[name][0].name)
        for s in subs[name]:
            todo += sorted(words(s.start, s.end) & set(subs))
    types = ada.Types(f)
    entry = next((e for e in ada.LANGUAGE.functions(text) if e["name"].lower() == func.lower()), None)
    if entry is None or entry["why"] or any(t is None for _, t in entry["params"]):
        raise No("the Ada plug-in does not call this function")
    if any(ada.shape(t.info) not in ("int", "bool", "str", "list:int", "list:bool") for _, t in entry["params"]):
        raise No("a parameter of another type")
    written, edits, with_contract, silent = project.source_specs(text, "ada"), [], [], []
    pre = post = func_at = None
    for name in taken:
        code = next(s for s in subs[name] if s.form in ("body", "expr"))
        head = next((s for s in subs[name] if s.form == "decl"), code)
        names = [a for s in subs[name] for a in aspect_names(f, s)]
        extra = []
        if name == func.lower():
            func_at = (head.start, head.end)
            if set(names) - OWN:
                raise No("the function has the aspect %s" % sorted(set(names) - OWN)[0])
            extra, pre, post = aspects(spec, head, types)
            if head.word == "procedure":
                extra.append("Always_Terminates")
        else:
            if set(names) - OWN - CONTRACT:
                raise No("%s has the aspect %s" % (code.name, sorted(set(names) - OWN - CONTRACT)[0]))
            own = written.get(code.name)
            if own and not set(names) & CONTRACT:
                try:
                    extra = aspects(own, head, types)[0]
                    with_contract.append(code.name)
                except No:
                    silent.append(code.name)        # it is then checked for every input, and promises nothing
        if extra:
            if head.aspects:
                edits.append((f.t[head.aspects[2]].at, f.t[head.aspects[2]].at, ", " + ", ".join(extra) + " "))
            else:
                edits.append((head.header, head.header, " with " + ", ".join(extra) + " "))
    blank = [(s.start, s.end, re.sub(r"[^\n]", " ", text[s.start:s.end])) for name, ss in subs.items() if name not in taken for s in ss]
    kept = text
    for a, b, new in blank:         # of equal length
        kept = kept[:a] + new + kept[b:]
    try:
        forbid(ada.File(kept))
    except ada.No as e:
        raise No(str(e))
    edits += blank
    for a, b, new in sorted(edits, reverse=True):
        text = text[:a] + new + text[b:]
    try:
        unit, head, tail = ada.as_body(ada.File(text))
    except ada.No as e:
        raise No(str(e))
    files, place = dict(SUPPORT), None
    files[unit.lower() + ".ads"] = "package %s with SPARK_Mode => On is\n   pragma Elaborate_Body;\nend %s;\n" % (unit, unit)
    files[unit.lower() + ".adb"] = "with Ap_Big, Ap_Conv; " + head + tail
    mine = next((new for a, b, new in edits if a == b and (func_at[0] <= a <= func_at[1])), None)
    if mine:            # where the contract stands: a check there is about a clause and not about the code
        whole = files[unit.lower() + ".adb"]
        at = whole.index(mine)
        col = at - (whole.rfind("\n", 0, at) + 1)
        place = (whole.count("\n", 0, at) + 1, col, col + len(mine))
    return {"files": files, "place": place, "unit": unit, "func": entry["name"], "word": next(s.word for s in subs[func.lower()]),
            "functions": [subs[n][0].name for n in taken], "requires": pre, "ensures": post,
            "params": [(p, t.info) for p, t in entry["params"]], "with_contract": with_contract, "silent": silent,
            "changed": "in out" in entry["modes"]}


# ------------------------------------------------------------------ the answer

def scalar(text, info):
    """The value of a scalar as GNATprove prints it, or None."""
    t = str(text).strip()
    if info["kind"] == "bool":
        return {"true": True, "false": False}.get(t.lower())
    try:
        v = int(t)
    except ValueError:
        return None
    return v if info["lo"] <= v <= info["hi"] else None


def model(item, params):
    """The parameter values of a counterexample, or None when one of them is not told exactly."""
    given = item.get("cntexmp_value")
    if not isinstance(given, dict) or not isinstance(given.get("inputs"), list):
        return None
    seen = {str(x.get("name", "")).lower(): x.get("value") for x in given["inputs"] if isinstance(x, dict)}
    inputs = {}
    for p, info in params:
        if p.lower() not in seen or info["kind"] not in ("int", "bool"):
            return None
        v = scalar(seen[p.lower()], info)
        if v is None:
            return None
        inputs[p] = v
    return inputs


def execute(argv, seconds, **more):
    """subprocess.run in a process group of its own, so that a time limit also ends the provers."""
    p = procs.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True,
                         errors="replace", start_new_session=True, **more)
    try:
        out, _ = p.communicate(timeout=seconds)
        return p.returncode, out
    except BaseException:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except OSError:
            pass
        p.communicate()
        raise


class GnatProve(backends.Backend):
    name, langs, method, adapter = "gnatprove", ("ada",), backends.DEDUCTIVE, True
    trust = ("GNATprove's reading of Ada (the GNAT front end), its flow analysis and translation to Why3 and the provers "
             "cvc5, Z3 and Alt-Ergo, accepted without a proof certificate; the contracts of the library unit "
             "Ada.Numerics.Big_Numbers.Big_Integers; the contract as translated by AnyProof to Pre and Post aspects over "
             "mathematical integers; the function and the subprograms of the file it calls are verified in a generated "
             "package, their statements unchanged; exhaustion of stack or heap is not considered")
    install = ("gnatprove-<platform>-<version>.tar.gz from github.com/alire-project/GNAT-FSF-builds releases, unpacked under "
               "$ANYPROOF_TOOLS/gnat with `gnatprove` linked into $ANYPROOF_TOOLS/bin; it brings its own provers")

    def tool(self):
        exe = backends.find_tool("gnatprove")
        return os.path.realpath(exe) if exe else None

    def environment(self, work=None):
        env = {k: v for k, v in os.environ.items() if k not in (
            "ADA_INCLUDE_PATH", "ADA_OBJECTS_PATH", "ADA_PROJECT_PATH", "GPR_PROJECT_PATH", "GCC_EXEC_PREFIX", "GNATPROVE")}
        if work:
            env.update({"HOME": work, "TMPDIR": work})
        return env

    def detect(self):
        exe = self.tool()
        if not exe:
            return None
        try:
            r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=30, env=self.environment(),
                               stdin=subprocess.DEVNULL)
        except (OSError, subprocess.TimeoutExpired):
            return None
        first = (r.stdout.strip().split("\n") or [""])[0].strip()
        return "GNATprove %s" % first if r.returncode == 0 and re.search(r"\d", first) else None

    def command(self, exe, unit):
        return [exe, "-P", "unit.gpr", "-u", unit.lower() + ".adb", "-f", "-k", "-j4", "--mode=all", "--level=2", "--timeout=%d" % VC_SECONDS,
                "--prover=cvc5,z3,altergo", "--no-inlining", "--counterexamples=on", "--report=all", "--output=oneline"]

    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except (No, KeyError, ValueError, AttributeError, TypeError, IndexError, RecursionError, StopIteration):
            return None          # never check a different claim from the one written
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
            d = os.path.realpath(d)
            for name, content in made["files"].items():
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(content)
            try:
                code, out = execute(self.command(self.tool(), made["unit"]), options.get("timeout", SECONDS), cwd=d, env=self.environment(d))
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "GNATprove timed out"}
            except (OSError, TypeError) as e:
                return {"status": "inconclusive", "reason": "GNATprove could not run: %s" % e}
            answer = summary = None
            try:
                with open(os.path.join(d, "obj", "gnatprove", made["unit"].lower() + ".spark"), encoding="utf-8") as fh:
                    answer = json.load(fh)
                with open(os.path.join(d, "obj", "gnatprove", "gnatprove.out"), encoding="utf-8") as fh:
                    summary = fh.read()
            except (OSError, ValueError):
                pass
        return self.judge(made, code, out, answer, summary, spec or {})

    def judge(self, made, code, out, answer, summary, spec):
        translated = {"requires": made["requires"], "ensures": made["ensures"]}
        say = lambda why: {"status": "inconclusive", "translated_contract": translated, "reason": why[:600]}
        errors = [re.sub(r"^\S+?:(\d+):\d+: ", r"line \1: ", x) for x in out.split("\n") if re.search(r"(?:^|\s)error:", x)]
        if code != 0 or errors or answer is None or summary is None:
            return say("GNATprove did not accept the function as written for it: %s" % (
                "; ".join(errors[:3]) or "no result (exit %s)" % code))
        try:
            names = {int(k): v["name"] for k, v in answer["entities"].items()}
            status = {names[int(k)].lower(): v for k, v in answer["spark"].items()}
            items = [dict(x, owner=names[int(x["entity"])], flow=kind == "flow") for kind in ("flow", "proof") for x in answer[kind]]
            ended = answer["progress"] == "PROGRESS_PROOF" and answer["stop_reason"] == "STOP_REASON_NONE"
            skipped = answer["skip_proof"] or answer["skip_flow_proof"]
            assumed = answer["pragma_assume"]
            for x in items:
                x["severity"], x["rule"], x["message"]["text"], x["line"]
            notes = [x["message"]["text"] for x in answer["warn_error"]]
        except (KeyError, TypeError, ValueError, AttributeError):
            return say("GNATprove's result file is not of the form this version of AnyProof reads")
        unit, own = made["unit"], "%s.%s" % (made["unit"], made["func"])
        if not ended or skipped or assumed:
            return say("GNATprove did not analyse everything (%s)" % (
                "the proof phase did not end" if not ended else "a subprogram was skipped" if skipped else "pragma Assume"))
        for name in made["functions"]:
            if status.get(("%s.%s" % (unit, name)).lower()) != "all":
                return say("GNATprove did not analyse the body of %s" % name)
        if any(v != "all" for v in status.values()):
            return say("GNATprove did not analyse %s" % next(k for k, v in status.items() if v != "all"))
        open_, failures = [], []
        for x in items:
            if x["severity"] == "info" and not x.get("suppressed") and not re.search(r"justified", x["message"]["text"]):
                continue
            if x["severity"] == "warning" and x["flow"] and not re.search(r"assum", x["message"]["text"]):
                continue        # unused variables and the like: no check
            if x.get("suppressed") or x["severity"] in ("info", "warning"):
                open_.append("%s at line %s is justified or assumed, not proved" % (x["rule"], x["line"]))
                continue
            text = re.sub(r", cannot prove .*Ap_.*$", "", x["message"]["text"], flags=re.S)
            what = "%s (%s, line %s)" % (text, x["owner"], x["line"])
            place = made["place"]
            if place and x["rule"] != "VC_POSTCONDITION" and x["line"] == place[0] and place[1] < x.get("col", 0) <= place[2] and (
                    x["owner"].lower() == own.lower() and not x["flow"]):
                open_.append("a clause of the contract may have no value for some input: %s" % text)
                continue
            inputs = model(x, made["params"]) if x["owner"].lower() == own.lower() else None
            if inputs is None:
                open_.append(what)
            elif all(inputs != g["inputs"] for g in failures):
                failures.append({"status": "potential_counterexample", "what": text, "line": x["line"], "inputs": inputs,
                                 "reason": "proposed by GNATprove for line %s; not replayed by AnyProof" % x["line"]})
        if failures:
            return {"status": "potential_counterexample", "translated_contract": translated, "failures": failures[:6], "reason": ""}
        if open_:
            return say("GNATprove did not prove the function: %s. This is not a counterexample: the function may be correct" % (
                "; ".join(dict.fromkeys(open_))[:450]))
        strange = [t for t in notes if re.search(r"assum", t) and t != "function Is_Valid is assumed to return True"]
        if strange:
            return say("GNATprove states an assumption: %s" % strange[0])
        mine = [x for x in items if x["owner"].lower() == own.lower() and x["severity"] == "info"]
        if made["ensures"] and not any(x["rule"] == "VC_POSTCONDITION" for x in mine):
            return say("GNATprove listed no postcondition among the proved checks of the function")
        if not any(x["rule"] == "SUBPROGRAM_TERMINATION" for x in mine):
            return say("GNATprove listed no proof that the function terminates")
        total = 0
        for name in made["functions"]:
            m = re.search(r"^\s*%s at \S+ flow analyzed \(0 errors, 0 checks, \d+ warnings and 0 pragma Assume statements\) and "
                          r"proved \((\d+) checks\)\s*$" % re.escape("%s.%s" % (unit, name)), summary, re.M | re.I)
            if not m:
                return say("GNATprove's summary does not say that %s is proved" % name)
            total += int(m.group(1))
        claim = ("for every input%s the %s returns%s, with no failed run-time check (overflow, range, index, division by zero), "
                 "failed assertion or exception" % (" that meets the requires clauses" if made["requires"] else "", made["word"],
                                                    " and every ensures clause holds" if made["ensures"] else ""))
        if made["changed"] and len(made["params"]) > 1:
            claim += ", when the arguments that are changed are separate objects"
        others = [n for n in made["functions"] if n.lower() != made["func"].lower()]
        note = ""
        if others:
            note = ". The subprograms of the file it needs (%s) were verified in the same run%s%s" % (
                ", ".join(others), ", %s with the contract written above it" % ", ".join(made["with_contract"]) if made["with_contract"] else "",
                "; the contract written above %s could not be stated and was not used" % ", ".join(made["silent"]) if made["silent"] else "")
        return {"status": "tool_proved", "terminates": True, "translated_contract": translated, "claim": claim,
                "reason": "GNATprove verified the %s, its statements unchanged, %s (all %d checks proved, termination included, "
                          "exhaustion of the stack not considered): %s%s" % (
                              made["word"], "against the contract as translated to Pre and Post aspects over mathematical integers"
                              if made["requires"] or made["ensures"] else "without a contract", total, claim, note)}


BACKEND = GnatProve()
