"""Creusot: deductive verification of one Rust function (github.com/creusot-rs/creusot, on Why3).

The plug-in writes a new file that holds only the function asked about: its parameter list, result
type and body copied byte for byte, the written clauses above it as `#[requires(..)]` and
`#[ensures(..)]` in Pearlite, Creusot's specification language, and each `// invariant:` comment
directly above a loop as that loop's `#[invariant(..)]` (none is invented; Creusot proves it).
Nothing else of the user's file is carried over, so a function that needs another item of the file
is not proved, and none of the user's `#[trusted]`, `#[logic]`, `#[axiom]` or `extern_spec!` can
reach Creusot (a function under any attribute is not taken). creusot-rustc translates the file to
Why3's Coma, one file per function; why3find then asks Alt-Ergo, Z3, CVC5, CVC4 and Colibri2.

What a positive result says: the file for that very function exists, why3find proved all of it
(exit status 0 and "Proved (that file)", nothing unproved), and a second function with the same
requires clauses and `#[ensures(false)]` was not proved, so the requires clauses do not contradict
each other as far as the provers can tell. Creusot makes overflow of + - * and unary minus, a shift
by too many bits, division by zero, MIN / -1, an index out of range and a reachable panic proof
obligations; it has no option to switch these off, and tests/test_tool_creusot.py asks it for each.
It does not claim termination: `while true { }` meets every ensures clause.

How a clause is stated. A clause is over mathematical integers: `x@` is the unbounded Int a machine
integer stands for, and integer literals in Pearlite are Int. `/` and `%` on Int round toward zero
in Creusot, unlike `//` and `%` of the clause language, so these are printed as `div_euclid` and
`rem_euclid`, which are floor division and modulus for a positive divisor; a divisor that is not a
positive literal is not stated. `a[i]` is `a@[i]`, some unspecified value when i is out of range; so
for every index a clause reads, one more ensures clause says the index is in range whenever the
clause gets that far. For `a: &mut T`, `*a` is the value on entry and `^a` the value on return.
In the invariant of `for i in lo..hi`, `i` stands for the next index, `lo + produced.len()`.

The function is refused (None) unless its body stays inside the subset of the Verus plug-in (integer
and bool arithmetic, comparisons, casts, let, assignment, if, while, `for` over lo..hi, return, break,
continue, indexing, `.len()`): no calls, macros, references, closures, `unsafe` or attributes.

A failed proof is not a counterexample: it is inconclusive, with the goal that was not proved.
"""
import ast
import glob
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile

from .. import procs, backends, langtest, rust_builds
from ..spec import _split_implies
from . import verus
from .verus import No

SECONDS = 120
# names with a meaning of their own in Pearlite or in the prelude of creusot_std
WORDS = verus.WORDS | set("""produced inv resolve dead such_that pearlite snapshot ghost proof_assert logic law trusted
maintains variant check terminates bitwise_proof model view self creusot_std Int Seq Snapshot Ghost""".split())


def same_types(text):
    """No, unless i32, bool, Vec and the like can only have their usual meaning in this file. A file may
    say `type i32 = i64;`, and the function is copied into a file that does not."""
    from .. import front_ts
    names = set(verus.INTS) | {"bool", "Vec"}
    todo, globs, mods = [front_ts.parser("rust").parse(text.encode()).root_node], [], set()
    while todo:
        n = todo.pop()
        todo += n.children
        if n.type in ("type_item", "struct_item", "enum_item", "union_item", "trait_item", "mod_item", "macro_definition"):
            name = n.child_by_field_name("name")
            if name is not None and verus._tx(name).replace("r#", "") in names:
                raise No("the file gives a built-in type name a meaning of its own")
            if n.type == "mod_item" and name is not None and n.child_by_field_name("body") is not None:
                mods.add(verus._tx(name))
            if n.type == "macro_definition" and re.search(r"\b(?:type|struct|enum|union|trait|mod|use)\b", verus._tx(n)):
                raise No("a macro that defines items")
        elif n.type == "use_as_clause" and verus._tx(n.child_by_field_name("alias")).replace("r#", "") in names:
            raise No("the file gives a built-in type name a meaning of its own")
        elif n.type == "use_declaration" and re.search(r"\bVec\b", verus._tx(n)) and not re.search(
                r"\b(?:std|alloc)::vec\b", verus._tx(n)):
            raise No("a Vec that is not the standard one")
        elif n.type == "use_wildcard":
            globs.append(re.split(r"\W+", verus._tx(n).lstrip(":"))[0])
    if any(g not in mods and g not in ("std", "core", "alloc", "super") for g in globs):
        raise No("names imported from another file with `*`")


class Clause:
    """Prints a clause of the contract language as a Pearlite expression over Int.
    mode: "requires" (state on entry), "ensures" (state on return) or "invariant" (inside the body).
    `index` maps the variable of an enclosing `for` whose invariant this is to its Pearlite term."""

    def __init__(self, env, rkind, mode, local=None, index=None):
        self.env, self.rkind, self.mode, self.local, self.index = env, rkind, mode, local or {}, index or {}
        self.guards, self.bound, self.checks = [], [], []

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
                and not n.keywords and self.mode == "ensures":
            return self.seq(n.args[0], True)
        if not isinstance(n, ast.Name) or n.id in self.bound:
            raise No("a sequence that is not a parameter")
        if n.id == "result" and self.mode == "ensures" and isinstance(self.rkind, tuple) and "result" not in self.env:
            if old:
                raise No("old(result)")
            return "result@", self.rkind[1]
        kind = None if n.id in self.local and self.mode == "invariant" else self.env.get(n.id)
        if not isinstance(kind, tuple):
            raise No("a sequence that is not a parameter")
        if not kind[2]:
            return "(*%s)@" % n.id, kind[1]
        return ("(^%s)@" if self.mode == "ensures" and not old else "(*%s)@") % n.id, kind[1]

    def name(self, ident, old):
        if ident in self.bound:
            return ident, "int"
        if ident == "result" and "result" not in self.env:
            if self.mode != "ensures" or self.rkind not in ("int", "bool") or old:
                raise No("result where there is none")
            return ("result@", "int") if self.rkind == "int" else ("result", "bool")
        if ident in self.index:
            if self.index[ident] is None:
                raise No("the index of a for loop whose start is not a literal or a parameter")
            return self.index[ident], "int"
        kind = self.local.get(ident) if self.mode == "invariant" and ident in self.local else self.env.get(ident)
        if kind == "int":
            return "%s@" % ident, "int"
        if kind == "bool":
            return ident, "bool"
        raise No("the name %s in a clause" % ident)

    def quantified(self, var, lo, hi, body, every, old):
        if not isinstance(var, ast.Name) or var.id in WORDS or var.id.startswith("ap_"):
            raise No("the bound variable of a quantifier")
        if var.id in self.env or var.id in self.local or var.id in self.bound:
            raise No("a bound variable that hides another name")     # a guard written outside would be captured
        a, b = self.want(lo, "int", old), self.want(hi, "int", old)
        rng = "(%s <= %s && %s < %s)" % (a, var.id, var.id, b)
        self.bound.append(var.id)
        self.guards.append(rng)
        try:
            c = self.want(body, "bool", old)
        finally:
            self.guards.pop()
            self.bound.pop()
        return ("(forall<%s: Int> %s ==> %s)" if every else "(exists<%s: Int> %s && %s)") % (var.id, rng, c), "bool"

    def go(self, n, old):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false"), "bool"
            if type(n.value) is int and n.value < 2 ** 128:
                return "%d" % n.value, "int"
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            return self.name(n.id, old)
        if isinstance(n, ast.BinOp):
            a, b = self.want(n.left, "int", old), self.want(n.right, "int", old)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b), "int"
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                d = verus.Clause.literal(n.right)
                if d is None or d <= 0:     # floor and Euclidean division agree for a positive divisor only
                    raise No("division by something that is not a positive literal")
                return "(%s).%s(%s)" % (a, "div_euclid" if isinstance(n.op, ast.FloorDiv) else "rem_euclid", b), "int"
            raise No("an operator in a clause")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.want(n.operand, "bool", old), "bool"
            if isinstance(n.op, ast.USub):
                return "(0 - %s)" % self.want(n.operand, "int", old), "int"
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
                    return "(%s %s %s)" % (a, ops[type(n.ops[0])], b), "bool"    # Seq<i32> and Seq<u8>: a type error
            vals, parts = [], []
            for i, s in enumerate(sides):      # a chain stops at its first false link
                self.guards.append("(%s)" % " && ".join(parts) if parts else "true")
                try:
                    vals.append(self.go(s, old))
                finally:
                    self.guards.pop()
                if i:
                    (a, ka), (b, kb), o = vals[i - 1], vals[i], n.ops[i - 1]
                    if type(o) not in ops or ka != kb or (ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                        raise No("a comparison in a clause")
                    parts.append("(%s %s %s)" % (a, ops[type(o)], b))
            return parts[0] if len(parts) == 1 else "(%s)" % " && ".join(parts), "bool"
        if isinstance(n, ast.IfExp):
            c = self.want(n.test, "bool", old)
            a, ka = self.under(c, n.body, old)
            b, kb = self.under("(!%s)" % c, n.orelse, old)
            if ka != kb:
                raise No("branches of different kinds")
            return "(if %s { %s } else { %s })" % (c, a, b), ka
        if isinstance(n, ast.Subscript):
            if isinstance(n.slice, ast.Slice):
                raise No("a slice of a sequence")
            s, elem = self.seq(n.value, old)
            i = self.want(n.slice, "int", old)
            self.checks.append((list(self.bound), [g for g in self.guards if g != "true"],
                                "(0 <= %s && %s < %s.len())" % (i, i, s)))
            return ("%s[%s]@" % (s, i), "int") if elem == "int" else ("%s[%s]" % (s, i), "bool")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f in ("tdiv", "rem") and len(a) == 2:        # rounds toward zero: read on the absolute value
                d = verus.Clause.literal(a[1])
                if d is None or d <= 0:
                    raise No("division by something that is not a positive literal")
                x, d, op = self.want(a[0], "int", old), self.want(a[1], "int", old), "div_euclid" if f == "tdiv" else "rem_euclid"
                return "(if %s >= 0 { (%s).%s(%s) } else { (0 - (0 - %s).%s(%s)) })" % (x, x, op, d, x, op, d), "int"
            if f == "len" and len(a) == 1:
                return "%s.len()" % self.seq(a[0], old)[0], "int"
            if f == "old" and len(a) == 1 and self.mode == "ensures":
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
                return "(if %s < 0 { (0 - %s) } else { %s })" % (x, x, x), "int"
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])


def _check_text(bound, guards, cond):
    """An index-in-range obligation as one ensures clause."""
    body = "(%s ==> %s)" % (" && ".join(guards), cond) if guards else cond
    for b in reversed(list(dict.fromkeys(bound))):
        body = "(forall<%s: Int> %s)" % (b, body)
    return body


def _next_index(loop, env, local):
    """{variable: Pearlite term} for the invariant of `for i in lo..hi`."""
    if loop.type != "for_expression" or loop.child_by_field_name("pattern").type != "identifier":
        return {}
    lo = [c for c in loop.child_by_field_name("value").children if c.is_named][0]
    text = verus._tx(lo)
    if lo.type == "integer_literal" and text.isdigit():
        term = text
    elif lo.type == "identifier" and text not in local and env.get(text) == "int":
        term = "%s@" % text
    else:
        return {verus._tx(loop.child_by_field_name("pattern")): None}
    return {verus._tx(loop.child_by_field_name("pattern")): "(%s + produced.len())" % term}


def generate(text, func, spec):
    """The Rust file for Creusot and what is needed to read its answer; or No."""
    spec = spec or {}
    if set(spec) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    same_types(text)
    info = verus.read_function(text, func)
    data, env, rkind, local = info["data"], info["env"], info["rkind"], info["locals"]
    for name in [func, *env, *local]:
        if name in WORDS or name.startswith("ap_"):
            raise No("the name %s" % name)
    req_text, ens_text = list(spec.get("requires") or []), list(spec.get("ensures") or [])
    requires, ensures, checks = [], [], []
    for c in req_text:
        w = Clause(env, rkind, "requires")
        requires.append(w.clause(c))
        checks += [_check_text(*x) for x in w.checks]       # it names entry values only, which ensures can too
    for c in ens_text:
        w = Clause(env, rkind, "ensures")
        ensures.append(w.clause(c))
        checks += [_check_text(*x) for x in w.checks]
    lines, inserts, written = text.split("\n"), [], 0
    for loop in info["loops"]:
        k, found = loop.start_point[0] - 1, []
        while k >= 0 and re.match(r"\s*//\s*invariant\s*:", lines[k]):
            found.insert(0, lines[k].split(":", 1)[1].strip())
            k -= 1
        if found:
            index = _next_index(loop, env, local)
            inner = {n: t for n, t in local.items() if n not in index}
            inserts.append((loop.start_byte, "".join(
                "#[invariant(%s)] " % Clause(env, rkind, "invariant", inner, index).clause(c) for c in found)))
            written += len(found)
    head = ["#![allow(warnings)]", '#![recursion_limit = "4096"]', "extern crate creusot_std;", "use creusot_std::prelude::*;"]
    pre = ["#[requires(%s)]" % t for t in requires]
    head += pre + ["#[ensures(%s)]" % t for t in ensures + checks]
    fn = info["fn"]
    at, pieces, kept = fn.child_by_field_name("parameters").start_byte, [], []
    for off, attr in sorted(inserts):
        kept.append(data[at:off].decode())
        pieces += [kept[-1], attr]
        at = off
    kept.append(data[at:fn.end_byte].decode())
    pieces.append(kept[-1])
    first = fn.child_by_field_name("parameters").start_point[0] + 1
    rows = head + ("pub fn %s%s" % (func, "".join(pieces))).split("\n")
    shift = first - (len(head) + 1)         # row of the generated file + shift = line of the user's file
    if requires:
        rows += pre + ["#[ensures(false)]",
                       "pub fn ap_reach%s { }" % re.sub(r"\s+", " ", re.sub(r"//[^\n]*", " ", info["param_text"]))]
    source = "".join(kept)
    return {"program": "\n".join(rows) + "\n", "requires": requires, "ensures": ensures, "checks": checks,
            "reach": bool(requires), "loops": len(info["loops"]), "invariants": written, "source": source,
            "shift": shift, "head": len(head), "size": bool(re.search(r"\b[ui]size\b", source)) or ".len()" in source}


class Creusot(backends.Backend):
    name, langs, method, adapter = "creusot", ("rust",), backends.DEDUCTIVE, True
    own_list = ('rust',)          # a full list of constructs of its own, see fence.py
    trust = ("Creusot's translation of Rust to Why3's Coma, its specifications of slices, Vec, integers and ranges in "
             "creusot-std, Why3's verification conditions, and the provers Alt-Ergo, Z3, CVC5, CVC4 and Colibri2 (one "
             "of them is enough for a goal), accepted without a proof certificate; the contract as translated to "
             "Pearlite over mathematical integers by AnyProof; the function is verified alone, with its parameter list "
             "and body copied unchanged into a generated file; a 64-bit target; termination is not proved")
    install = ("source build of a release of github.com/creusot-rs/creusot (its ./INSTALL, with opam and rustup) under "
               "$ANYPROOF_TOOLS/creusot: CREUSOT_DATA_HOME=data, RUSTUP_HOME=rustup, CARGO_HOME=cargo, and the compiled "
               "creusot-std (libcreusot_std-*.rmeta, .cmeta and libcreusot_std_proc-*.so) copied to std/; "
               "cargo/bin/cargo-creusot linked into $ANYPROOF_TOOLS/bin")
    effort = ()         # further arguments of `why3find prove`; none: its own limits (about 15 s to give up on a goal)
    _version = None

    def layout(self):
        """The parts of the installation, or None when one is missing."""
        exe = backends.find_tool("cargo-creusot")
        if not exe:
            return None
        base = os.path.dirname(os.path.dirname(os.path.dirname(os.path.realpath(exe))))
        rustc = sorted(glob.glob(os.path.join(base, "data", "toolchains", "*", "bin", "creusot-rustc")))
        std = sorted(glob.glob(os.path.join(base, "std", "libcreusot_std-*.rmeta")))
        if len(rustc) != 1 or len(std) != 1:
            return None
        channel = os.path.basename(os.path.dirname(os.path.dirname(rustc[0])))
        chain = sorted(glob.glob(os.path.join(base, "rustup", "toolchains", channel + "*")))
        got = {"exe": os.path.realpath(exe), "base": base, "rustc": rustc[0], "std": std[0], "chain": chain[0] if chain else "",
               "find": os.path.join(base, "data", "bin", "why3find"), "conf": os.path.join(base, "data", "creusot_why3.conf"),
               "json": os.path.join(base, "data", "why3find.json")}
        return got if chain and all(os.path.isfile(got[k]) for k in ("find", "conf", "json")) else None

    @staticmethod
    def environment(at, home):
        """The caller's variables for Creusot, Why3 and Rust are dropped: some change what is checked."""
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("CREUSOT", "WHY3", "DUNE", "OCAML", "OPAM", "RUST", "CARGO", "XDG_"))}
        for k in ("OUTPUT_FILE", "OUTPUT_DIR"):
            env.pop(k, None)
        env["HOME"] = home
        env["PATH"] = os.path.join(at["base"], "data", "bin") + os.pathsep + env.get("PATH", "")
        lib = "DYLD_LIBRARY_PATH" if os.uname().sysname == "Darwin" else "LD_LIBRARY_PATH"
        env[lib] = os.path.join(at["chain"], "lib")
        env["CREUSOT_DATA_HOME"] = os.path.join(at["base"], "data")
        env["DUNE_DIR_LOCATIONS"] = "why3find:lib:" + os.path.join(at["base"], "data", "share", "why3find")
        env["WHY3CONFIG"] = at["conf"]
        return env

    def detect(self):
        at = self.layout()
        if not at:
            return None
        if self._version is None or self._version[0] != at["exe"]:
            got = None
            try:
                with tempfile.TemporaryDirectory() as d:
                    env = self.environment(at, d)
                    a = procs.call([at["exe"], "creusot", "version"], capture_output=True, text=True, timeout=60, env=env,
                                       cwd=d)
                    b = procs.call([os.path.join(at["base"], "data", "bin", "why3"), "--version"], capture_output=True,
                                       text=True, timeout=60, env=env, cwd=d)
                m, w = re.search(r"cargo-creusot (\S+)", a.stdout), re.search(r"version (\S+)", b.stdout)
                got = "Creusot %s (Why3 %s)" % (m.group(1), w.group(1)) if m and w else None
            except (OSError, subprocess.TimeoutExpired):
                pass
            self._version = (at["exe"], got)
        return self._version[1]

    @staticmethod
    def call(cmd, d, env, seconds):
        """Run in a process group of its own, so that the provers stop with it. Raises TimeoutExpired."""
        p = procs.Popen(cmd, cwd=d, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, start_new_session=True)
        try:
            out, _ = p.communicate(timeout=seconds)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                p.kill()
            p.communicate()
            raise
        return p.returncode, re.sub(r"\x1b\[[0-9;]*m", "", out or "")

    def translate(self, at, d, env, program, seconds):
        """({function: its Coma file}, exit status, error messages) from creusot-rustc."""
        with open(os.path.join(d, "unit.rs"), "w", encoding="utf-8") as fh:
            fh.write(program)
        os.makedirs(os.path.join(d, "out"))
        shutil.copy(at["json"], os.path.join(d, "why3find.json"))
        code, out = self.call([at["rustc"], "--sysroot", at["chain"], "--crate-name", "unit", "--edition=2021", "unit.rs",
                               "--crate-type", "lib", "--emit=metadata", "--out-dir", "out", "--error-format=json", "-L",
                               "dependency=" + os.path.dirname(at["std"]), "--extern", "creusot_std=" + at["std"], "--",
                               "--output-dir", "coma", "--span-mode=off"], d, env, seconds)
        errors = []
        for row in out.split("\n"):
            try:
                m = json.loads(row) if row.startswith("{") else {}
            except ValueError:
                continue
            if str(m.get("level", "")).startswith("error") and not str(m.get("message", "")).startswith("aborting due"):
                errors.append((str(m["message"]), [s.get("line_start") for s in m.get("spans") or [] if s.get("is_primary")]))
        files = {}
        for path in glob.glob(os.path.join(d, "coma", "**", "*.coma"), recursive=True):
            files.setdefault(os.path.basename(path)[:-5], []).append(os.path.relpath(path, d))
        return files, code, errors

    def prove(self, at, d, env, path, seconds):
        """(True only if why3find proved every goal of this file, its output)"""
        code, out = self.call([at["find"], "prove", "-j", "4", "--no-cache", "--no-autodetect", "--no-autoload", "-X",
                               *self.effort, path], d, env, seconds)
        whole = re.findall(r"^Proved \((.*)\)", out, re.M) == [path]
        return code == 0 and whole and not re.search(r"\u2718|^Error|proof failed|nproved", out, re.M), out

    @rust_builds.with_own_copies
    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except (No, KeyError, ValueError, AttributeError, TypeError, IndexError, RecursionError, UnicodeError):
            return None          # never check a different claim from the one written
        at, seconds = self.layout(), options.get("timeout", SECONDS)
        translated = {"requires": made["requires"], "ensures": made["ensures"], "index_in_range": made["checks"]}

        def left(reason):
            return {"status": "inconclusive", "translated_contract": translated, "reason": reason}
        if at is None:
            return left("Creusot's installation is not complete")
        try:
            with tempfile.TemporaryDirectory() as d:
                env = self.environment(at, d)
                files, code, errors = self.translate(at, d, env, made["program"], seconds)
                if code != 0 or errors:
                    said = []
                    for message, rows in errors[:3]:
                        row = rows[0] if rows and rows[0] else 0
                        said.append(("line %d: " % (row + made["shift"]) if row > made["head"] else "") + message)
                    return left("Creusot did not accept the function as written for it: %s" % (
                        "; ".join(said)[:300] or "no message (exit %d)" % code))
                expected = [func] + (["ap_reach"] if made["reach"] else [])
                if sorted(files) != sorted(expected) or any(len(p) != 1 for p in files.values()):
                    return left("Creusot did not translate exactly the function asked about (%s)" % (
                        ", ".join(sorted(files)) or "no file"))
                done, out = self.prove(at, d, env, files[func][0], seconds)
                if not done:
                    goals = re.findall(r"^goal \w+ :\s*((?:.|\n)*?)\n\s*(?:\n|-----)", out, re.M)
                    return left("Creusot did not prove the function%s. A failed proof is not a counterexample: the function "
                                "may be correct%s" % (
                                    " (not proved: %s)" % "; ".join(re.sub(r"\s+", " ", g) for g in goals)[:300] if goals
                                    else "", " and need an '// invariant:' comment above its loop" if made["loops"] else ""))
                if made["reach"]:
                    absurd, out = self.prove(at, d, env, files["ap_reach"][0], seconds)
                    if absurd:
                        return left("Creusot proved that no input meets the requires clauses together, so the contract "
                                    "says nothing")
                    if "proof failed" not in out:
                        return left("whether some input meets the requires clauses was not established")
        except subprocess.TimeoutExpired:
            return left("Creusot timed out")
        except (OSError, TypeError) as e:
            return left("Creusot could not run: %s" % e)
        claim = ("%sno arithmetic overflow, shift out of range, division by zero or index out of range, for every "
                 "input%s" % ("every ensures clause holds on return, and " if made["ensures"] else "",
                              " that meets the requires clauses" if made["requires"] else ""))
        notes = []
        if made["loops"]:
            notes.append("termination of the loops is not claimed" + (
                "; the %d written invariant clauses were proved, not assumed" % made["invariants"]
                if made["invariants"] else ""))
        if made["checks"]:
            notes.append("every index a clause reads was proved to be in range")
        if made["size"]:
            notes.append("usize and isize are taken as 64 bits wide")
        return {"status": "tool_proved", "translated_contract": translated, "claim": claim,
                "reason": "Creusot verified the function, copied unchanged, %s (every goal of its file proved by why3find): "
                          "%s%s" % ("against the contract as translated to Pearlite over mathematical integers"
                                    if made["requires"] or made["ensures"] else "without a contract", claim,
                                    ". " + "; ".join(notes).capitalize() if notes else "")}


BACKEND = Creusot()
