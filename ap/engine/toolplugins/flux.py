"""Flux: refinement types for Rust (github.com/flux-rs/flux), asked about one function.

The plug-in writes a new file that holds only the function asked about, its parameter list and its
body copied byte for byte, under a `#[flux::sig(..)]` attribute printed from the written contract.
Nothing else of the user's file is carried over, so a function that needs another item of the file
is not proved, and no `#[flux::trusted]`, `ignore`, `should_fail`, `opts` or `assume` of the user's
can reach Flux (a function under any attribute is not taken).

Which contracts Flux's refinement types can state. A value of type `i32[n]` is the integer n, a
`bool[b]` the truth value b and a `[T][n]` a slice of length n; a refinement is a formula over such
indices. So a clause is stated when it speaks only about integer and bool parameters, an integer or
bool `result`, and `len(a)` of a slice or `&Vec` parameter, with + - *, comparisons, and/or/not,
`==>`, `if`/`else`, min, max, abs, and `//` and `%` by a positive literal (Flux's `/` and `%` in a
refinement are the solver's, which round down for a positive divisor). It is not stated, and Flux is
not asked (None), when a clause reads an element `a[i]`, uses forall or exists, compares sequences,
or divides by anything else: the contents of a slice have no index in Flux's types.
Refinements are over mathematical integers, as the clauses are: `x + 1 > x` is true for i64::MAX.

Overflow. By default Flux does NOT check overflow (`check-overflow`, default `none`, treats i32 as an
unbounded integer except for unsigned subtraction). The run passes `-Fcheck-overflow=strict`: in
that mode + - * and unary minus must be shown to stay in the type (crates/flux-refineck/src/
primops.rs), and the type's own range is known for every value. Because the whole claim rests on the
option, a file of functions that must each be rejected (overflow of each operator, MIN / -1, division
by zero, index out of range, a false ensures clause, an unbounded loop counter) is checked first in
each process; if one is accepted, nothing is proved.

What Flux accepts without a word, found by experiment, and is therefore refused here (None): a shift
by more bits than the type has (`x << y` panics in a debug build; Flux checks nothing), `panic!`,
a failing `assert!`, `unwrap` on None and any other call. The body must stay inside the subset of
the Verus plug-in (integer and bool arithmetic, comparisons, casts, let, assignment, if, while,
`for` over lo..hi, return, break, continue, indexing, `.len()`), without shifts.

Loops. Flux infers loop invariants itself, from a set of formula templates. A `// invariant:` comment
above a loop is offered as further templates ("qualifiers"): Flux uses one only where it can prove
it, so a wrong comment proves nothing. Parts it cannot state are left out; they are not part of
the contract. Termination is not claimed.

A rejected function is not a counterexample: Flux gives no input, so it is inconclusive.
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
from . import verus
from .creusot import same_types
from .verus import No

SECONDS = 60
SHIFTS = {"<<", ">>", "<<=", ">>="}
SUMMARY = re.compile(r"(\d+) functions processed: (\d+) checked; (\d+) trusted; (\d+) ignored")
ARGS = ["--crate-type=lib", "--crate-name=unit", "--edition=2021", "--error-format=json", "-Fcheck-overflow=strict",
        "-Fpointer-width=64", "-Fsummary=true"]

# every function here must be rejected, on its own row; otherwise the options do not do what is relied on
MUST_FAIL = """#![allow(unused)]
extern crate flux_core;
extern crate flux_alloc;
fn add(x: i32, y: i32) -> i32 { x + y }
fn addu(x: u8, y: u8) -> u8 { x + y }
fn sub(x: i64, y: i64) -> i64 { x - y }
fn subu(x: usize, y: usize) -> usize { x - y }
fn mul(x: u64, y: u64) -> u64 { x * y }
fn neg(x: i16) -> i16 { -x }
#[flux::sig(fn(ap_x: i32, ap_y: i32) -> i32 requires ap_y != 0)] fn div(x: i32, y: i32) -> i32 { x / y }
fn divz(x: u32, y: u32) -> u32 { x / y }
fn rem(x: u32, y: u32) -> u32 { x % y }
fn idx(a: &[u8], i: usize) -> u8 { a[i] }
fn vec(a: &Vec<u8>, i: usize) -> u8 { a[i] }
fn count(a: &[u8]) -> u8 { let mut c: u8 = 0; let mut i: usize = 0; while i < a.len() { c += 1; i += 1; } c }
#[flux::sig(fn(ap_x: i32) -> i32{ap_result: ap_result > ap_x})] fn post(x: i32) -> i32 { x }
#[flux::sig(fn(ap_x: i32) ensures ap_x > 0)] fn unit(x: i32) { }
#[flux::sig(fn(ap_x: i64) -> i32{ap_result: ap_result == ap_x})] fn cast(x: i64) -> i32 { x as i32 }
#[flux::sig(fn(ap_x: i32) -> i32{ap_result: ap_result == ap_x / 2})] fn half(x: i32) -> i32 { x / 2 }
#[flux::sig(fn(ap_x: i64) -> bool{ap_result: ap_x + 1 <= 9223372036854775807})] fn wrap(x: i64) -> bool { true }
"""
FIRST_ROW = 4


class Clause:
    """Prints a clause of the contract language as a Flux refinement. `env` gives the kind of each
    name; every name of the user's is printed with the prefix ap_, which no name of theirs has."""

    def __init__(self, env, rkind, ensures):
        self.env, self.rkind, self.ensures, self.used = env, rkind, ensures, {}

    def clause(self, text):
        t, k = self.top(text)
        if k != "bool":
            raise No("a clause that is not a condition")
        return t

    def top(self, text):
        sp = _split_implies(text)
        if sp:
            (a, ka), (b, kb) = self.top(sp[0]), self.top(sp[1])
            if ka != "bool" or kb != "bool":
                raise No("==> between things that are not conditions")
            return "(%s => %s)" % (a, b), "bool"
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

    def name(self, ident, old):
        if ident == "result" and "result" not in self.env:
            if not self.ensures or old or self.rkind not in ("int", "bool"):
                raise No("result where there is none")
            return "ap_result", self.rkind
        kind = self.env.get(ident)
        if kind not in ("int", "bool"):
            raise No("the name %s in a clause" % ident)
        self.used[ident] = kind
        return "ap_" + ident, kind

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
                if d is None or d <= 0:     # the solver's division is floor division for a positive divisor only
                    raise No("division by something that is not a positive literal")
                return "(%s %s %s)" % (a, "/" if isinstance(n.op, ast.FloorDiv) else "%", b), "int"
            raise No("an operator in a clause")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.want(n.operand, "bool", old), "bool"
            if isinstance(n.op, ast.USub):
                return "(0 - %s)" % self.want(n.operand, "int", old), "int"
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(
                self.want(v, "bool", old) for v in n.values), "bool"
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            vals, parts = [self.go(s, old) for s in [n.left] + list(n.comparators)], []
            for (a, ka), o, (b, kb) in zip(vals, n.ops, vals[1:]):
                if type(o) not in ops or ka != kb or (ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                    raise No("a comparison in a clause")
                parts.append("(%s %s %s)" % (a, ops[type(o)], b))
            return parts[0] if len(parts) == 1 else "(%s)" % " && ".join(parts), "bool"
        if isinstance(n, ast.IfExp):
            c, (a, ka), (b, kb) = self.want(n.test, "bool", old), self.go(n.body, old), self.go(n.orelse, old)
            if ka != kb:
                raise No("branches of different kinds")
            return "(if %s { %s } else { %s })" % (c, a, b), ka
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f in ("tdiv", "rem") and len(a) == 2:        # rounds toward zero: read on the absolute value
                d = verus.Clause.literal(a[1])
                if d is None or d <= 0:
                    raise No("division by something that is not a positive literal")
                x, d, op = self.want(a[0], "int", old), self.want(a[1], "int", old), "/" if f == "tdiv" else "%"
                return "(if %s >= 0 { (%s %s %s) } else { (0 - ((0 - %s) %s %s)) })" % (x, x, op, d, x, op, d), "int"
            if f == "len" and len(a) == 1:
                s = a[0]
                if isinstance(s, ast.Call) and isinstance(s.func, ast.Name) and s.func.id == "old" and len(s.args) == 1 \
                        and self.ensures:
                    s = s.args[0]       # nothing the subset allows changes the length of a parameter
                if not isinstance(s, ast.Name) or not isinstance(self.env.get(s.id), tuple):
                    raise No("the length of something that is not a sequence parameter")
                self.used[s.id] = "int"
                return "ap_" + s.id, "int"
            if f == "old" and len(a) == 1 and self.ensures:
                return self.go(a[0], True)      # no parameter is `mut`, so a scalar keeps its entry value
            if f == "implies" and len(a) == 2:
                return "(%s => %s)" % (self.want(a[0], "bool", old), self.want(a[1], "bool", old)), "bool"
            if f in ("min", "max") and len(a) == 2:
                x, y = self.want(a[0], "int", old), self.want(a[1], "int", old)
                return "(if %s %s %s { %s } else { %s })" % (x, "<=" if f == "min" else ">=", y, x, y), "int"
            if f == "abs" and len(a) == 1:
                x = self.want(a[0], "int", old)
                return "(if %s < 0 { (0 - %s) } else { %s })" % (x, x, x), "int"
        raise No("a form Flux's refinements cannot state: %s" % ast.unparse(n)[:50])


def _no_shift(n):
    if n.type in ("binary_expression", "compound_assignment_expr") and \
            verus._tx(n.child_by_field_name("operator")) in SHIFTS:
        raise No("a shift, whose range Flux does not check")
    for c in n.children:
        _no_shift(c)


def _hints(info, lines):
    """The loops' `// invariant:` comments as qualifiers, one for each conjunct that can be stated."""
    env = dict(info["env"])
    env.update(info["locals"])
    out, written = [], 0
    for loop in info["loops"]:
        k = loop.start_point[0] - 1
        while k >= 0 and re.match(r"\s*//\s*invariant\s*:", lines[k]):
            text, k = lines[k].split(":", 1)[1].strip(), k - 1
            written += 1
            parts = [text]
            if not _split_implies(text):
                try:
                    tree = ast.parse(langtest.c_ops(text), mode="eval").body
                except (SyntaxError, ValueError):
                    continue
                if isinstance(tree, ast.BoolOp) and isinstance(tree.op, ast.And):
                    parts = [ast.unparse(v) for v in tree.values]
            for p in parts:
                w = Clause(env, None, False)
                try:
                    t = w.clause(p)
                except No:
                    continue
                if 1 <= len(w.used) <= 5:
                    row = "(%s) { %s }" % (", ".join("ap_%s: %s" % x for x in w.used.items()), t)
                    if row not in out:
                        out.append(row)
    return out, written


def generate(text, func, spec):
    """The file for Flux and what is needed to read its answer; or No."""
    spec = spec or {}
    if set(spec) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    same_types(text)
    info = verus.read_function(text, func)
    _no_shift(info["body"])
    env, rkind, data = info["env"], info["rkind"], info["data"]
    if isinstance(rkind, tuple):
        raise No("a sequence as the result")
    params = []
    for name, ty, kind in info["params"]:
        flat = re.sub(r"\s+", "", ty)
        if not isinstance(kind, tuple):
            params.append("ap_%s: %s" % (name, flat))
        elif flat.startswith("&mutVec<"):
            raise No("a &mut Vec parameter")
        else:
            params.append("%s[@ap_%s]" % (re.sub(r"^&\s*mut\s*", "&mut ", ty), name))
    req_text, ens_text = list(spec.get("requires") or []), list(spec.get("ensures") or [])
    requires = [Clause(env, rkind, False).clause(c) for c in req_text]
    ensures = [Clause(env, rkind, True).clause(c) for c in ens_text]
    hints, written = _hints(info, text.split("\n"))
    head = ["#![allow(unused)]"]
    if hints:
        head.append("#![flux::defs{ %s }]" % " ".join("qualifier ApInv%d%s" % x for x in enumerate(hints)))
    head += ["extern crate flux_core;", "extern crate flux_alloc;"]
    rows, where = list(head), {}

    def put(row, what):
        rows.append(row)
        where[len(rows)] = what
    put("#[flux::sig(fn(%s)" % ", ".join(params), ("signature", None))
    if info["ret"] is not None:
        put("    -> %s{ap_result: true" % re.sub(r"\s+", "", info["ret"]), ("signature", None))
        for c, t in zip(ens_text, ensures):
            put("        && %s" % t, ("ensures", c))
        put("    }", ("signature", None))
    if requires:
        put("    requires true", ("signature", None))
        for c, t in zip(req_text, requires):
            put("        && %s" % t, ("requires", c))
    if info["ret"] is None and ensures:
        put("    ensures true", ("signature", None))
        for c, t in zip(ens_text, ensures):
            put("        && %s" % t, ("ensures", c))
    put(")]", ("signature", None))
    fn = info["fn"]
    start = fn.child_by_field_name("parameters").start_byte
    kept = data[start:fn.end_byte].decode()     # parameter list, result type and body: the user's bytes
    line = fn.child_by_field_name("parameters").start_point[0] + 1
    for k, row in enumerate(("fn %s%s" % (func, kept)).split("\n")):
        put(row, ("body", line + k))
    reach = None
    if requires:
        reach = "\n".join(head[:1] + head[-2:] + [
            "#[flux::sig(fn(%s) -> bool[true] requires %s)]" % (", ".join(params), " && ".join(requires)),
            "fn ap_reach%s -> bool { false }" % re.sub(r"\s+", " ", re.sub(r"//[^\n]*", " ", info["param_text"]))]) + "\n"
    return {"program": "\n".join(rows) + "\n", "where": where, "reach": reach, "requires": requires, "ensures": ensures,
            "loops": len(info["loops"]), "written": written, "hints": hints, "source": kept,
            "size": bool(re.search(r"\b[ui]size\b", kept)) or ".len()" in kept}


class Flux(backends.Backend):
    name, langs, method, adapter = "flux", ("rust",), backends.DEDUCTIVE, True
    own_list = ('rust',)          # a full list of constructs of its own, see fence.py
    trust = ("Flux's refinement type checker for Rust's MIR with strict overflow checking, its own specifications of "
             "`len`, of indexing a Vec and of integer ranges (flux_core, flux_alloc), liquid-fixpoint and the Z3 solver, "
             "accepted without a proof certificate; the contract as translated to refinements over mathematical "
             "integers by AnyProof; the function is checked alone, with its parameter list and body copied unchanged "
             "into a generated file; a 64-bit target; termination is not proved")
    install = ("release from github.com/flux-rs/flux/releases, unpacked under $ANYPROOF_TOOLS/flux (sysroot/), its "
               "sysroot/bin/flux linked into $ANYPROOF_TOOLS/bin, plus the Rust nightly named in sysroot/sysroot.toml "
               "(rustup toolchain install)")
    _version, _sound = None, None

    def tool(self):
        exe = backends.find_tool("flux")
        exe = os.path.realpath(exe) if exe else None
        # another program is also called flux: this one lives in a sysroot with its driver
        return exe if exe and os.path.isfile(os.path.join(os.path.dirname(exe), "flux-driver")) else None

    def environment(self, home):
        """Flux's own variables are set here and the caller's dropped: some change what is checked."""
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FLUX", "CARGO", "RUST"))}
        exe = self.tool()
        sysroot = os.path.dirname(os.path.dirname(exe))
        base = os.path.dirname(sysroot)
        rustup = shutil.which("rustup") or os.path.join(os.path.expanduser("~"), ".cargo", "bin", "rustup")
        env["PATH"] = os.pathsep.join([os.path.dirname(exe), os.path.dirname(rustup), env.get("PATH", "")])
        if os.path.isdir(os.path.join(base, "rustup", "toolchains")):
            env["RUSTUP_HOME"], env["CARGO_HOME"] = os.path.join(base, "rustup"), os.path.join(base, "cargo")
        else:
            env.update({k: os.environ[k] for k in ("RUSTUP_HOME", "CARGO_HOME") if k in os.environ})
        env["FLUX_SYSROOT"], env["FLUX_HOME"] = sysroot, home
        return env

    def detect(self):
        exe = self.tool()
        if not exe:
            return None
        if self._version is None or self._version[0] != exe:
            got = None
            try:
                with tempfile.TemporaryDirectory() as d:
                    r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=30, cwd=d,
                                       env=self.environment(d))
                    m = re.search(r"flux (\S+ \([\d-]+\))", r.stdout)
                    ok = self.run("fn ap_ok(x: u8) -> u8 { x }\n", 60)       # fails without its toolchain
                    if m and ok[0] == 0 and ok[1] == (1, 1, 0, 0):
                        got = "Flux %s" % m.group(1)
            except (OSError, subprocess.TimeoutExpired):
                pass
            self._version = (exe, got)
        return self._version[1]

    def run(self, program, seconds):
        """(exit status, (processed, checked, trusted, ignored) or None, [(message, [rows])])"""
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.rs"), "w", encoding="utf-8") as fh:
                fh.write(program)
            r = procs.call([self.tool()] + ARGS + ["-Ffixpoint-timeout=%d" % max(1, int(seconds)), "unit.rs"],
                               capture_output=True, text=True, cwd=d, env=self.environment(d), timeout=seconds + 5,
                               stdin=subprocess.DEVNULL)
        out = re.sub(r"\x1b\[[0-9;]*m", "", r.stdout + "\n" + r.stderr)
        found = SUMMARY.findall(out)
        counts = tuple(int(x) for x in found[0]) if len(found) == 1 else None
        errors = []
        for row in out.split("\n"):
            if not row.startswith("{"):
                continue
            try:
                m = json.loads(row)
            except ValueError:
                continue
            if not str(m.get("level", "")).startswith("error") or str(m.get("message", "")).startswith("aborting due to"):
                continue
            spans = [s for s in m.get("spans") or [] if s.get("is_primary")]
            for c in m.get("children") or []:
                spans += [s for s in c.get("spans") or []]
            errors.append((str(m.get("message", "")), [s.get("line_start") for s in spans if s.get("line_start")]))
        return r.returncode, counts, errors

    def sound(self):
        """Whether this Flux, run this way, rejects every function of MUST_FAIL. Asked once per process."""
        key = self.tool()
        if self._sound is None or self._sound[0] != key:
            try:
                code, _, errors = self.run(MUST_FAIL, SECONDS)
            except (OSError, subprocess.TimeoutExpired):
                return False
            rows = MUST_FAIL.rstrip("\n").split("\n")
            hit = {at[0] for _, at in errors if at}
            self._sound = (key, code != 0 and all(k in hit for k in range(FIRST_ROW, len(rows) + 1)))
        return self._sound[1]

    @rust_builds.with_own_copies
    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except (No, KeyError, ValueError, AttributeError, TypeError, RecursionError, UnicodeError):
            return None          # never check a different claim from the one written
        seconds = options.get("timeout", SECONDS)
        translated = {"requires": made["requires"], "ensures": made["ensures"]}

        def left(reason):
            return {"status": "inconclusive", "translated_contract": translated, "reason": reason}
        try:
            if not self.sound():
                return left("this Flux accepted a function it must reject (overflow, division by zero, index out of "
                            "range or a false clause), so its answers are not used")
            code, counts, errors = self.run(made["program"], seconds)
            if code == 0 and not errors and counts == (1, 1, 0, 0) and made["reach"]:
                rcode, _, rerrors = self.run(made["reach"], seconds)
                if rcode == 0:
                    return left("Flux proved that no input meets the requires clauses together, so the contract says "
                                "nothing")
                if [m for m, _ in rerrors] != ["refinement type error"]:
                    return left("whether some input meets the requires clauses was not established: %s" % (
                        rerrors[0][0][:200] if rerrors else "no message from Flux"))
        except subprocess.TimeoutExpired:
            return left("Flux timed out")
        except (OSError, TypeError) as e:
            return left("Flux could not run: %s" % e)
        if errors:
            said = []
            for message, at in errors:
                kinds = [made["where"][x] for x in at if x in made["where"]]
                clause = next((k[1] for k in kinds if k[0] == "ensures"), None)
                line = next((k[1] for k in kinds if k[0] == "body"), None)
                s = "the ensures clause '%s' was not proved" % clause if clause else (
                    "line %d: %s" % (line, message) if line else message)
                if s not in said:
                    said.append(s)
            return left("Flux did not accept the function (%s). This is not a counterexample: the function may be "
                        "correct%s" % ("; ".join(said)[:400], " and Flux may need an '// invariant:' comment above its "
                                       "loop" if made["loops"] else ""))
        if code != 0 or counts != (1, 1, 0, 0):
            return left("Flux did not report the function as checked (exit %d, summary %s)" % (code, counts))
        claim = ("%sno arithmetic overflow, division by zero or index out of range, for every input%s" % (
            "every ensures clause holds on return, and " if ens(spec) else "",
            " that meets the requires clauses" if made["requires"] else ""))
        notes = []
        if made["loops"]:
            notes.append("termination of the loops is not claimed")
        if made["written"]:
            notes.append("the loop invariants are the ones Flux inferred and proved; the written ones were only hints")
        if made["size"]:
            notes.append("usize and isize are taken as 64 bits wide")
        return {"status": "tool_proved", "translated_contract": translated, "claim": claim,
                "reason": "Flux checked the function, copied unchanged, %s (1 function checked, none trusted or ignored, "
                          "strict overflow checking): %s%s" % (
                              "against the contract as refinement types over mathematical integers"
                              if translated["requires"] or translated["ensures"] else "without a contract", claim,
                              ". " + "; ".join(notes).capitalize() if notes else "")}


def ens(spec):
    return bool((spec or {}).get("ensures"))


BACKEND = Flux()
