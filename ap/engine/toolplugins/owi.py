"""Owi: symbolic execution of an exported WebAssembly function on all its inputs, reported as bounded.

The user's module is kept as it is; a driver is added to it. The driver makes one symbol per
parameter (i32 or i64), assumes the requires clauses, calls the real function and asserts each
ensures clause. Three runs of Owi:

    reach      asserts false after the function returned; it must fail, otherwise nothing was checked
    defined    asserts that every ensures clause has a value (no division by zero in the clause)
    contract   asserts the ensures clauses; every trap of the function counts as a failure too

The clauses are printed as i64 arithmetic in which every integer is signed. The range of each
subexpression is computed from the types; a clause that could leave 64 bits, or has a form with no
exact translation (quantifiers, lists, floats), is not sent: the tool then does not apply.

A pass needs from both checking runs exit status 0 and "All OK!", which Owi prints only when every
path was explored, with no timeout, no crash and no unknown answer of the solver. It is still
`bounded_no_violation`, never a proof.

Only modules made of the instructions in ALLOWED are sent: integer arithmetic, locals, globals,
control flow, direct calls, integer loads and stores. These were compared with wasmtime, one by
one, on symbolic arguments. Left out on purpose: memory.grow (Owi's never fails, a real one may), bulk
memory, tables and indirect calls, floats, references and GC objects, SIMD, exceptions.
"""
import ast
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import wasm

SECONDS = 20        # Owi's own limit for one run
WORKERS = 4
I64 = (-(2 ** 63), 2 ** 63 - 1)
ARITHMETIC = ["add", "sub", "mul", "div_s", "div_u", "rem_s", "rem_u", "and", "or", "xor", "shl", "shr_s", "shr_u", "rotl", "rotr",
              "eq", "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u", "ge_s", "ge_u"]
UNARY = ["eqz", "clz", "ctz", "popcnt", "extend8_s", "extend16_s"]
CONTROL = {"nop", "unreachable", "block", "loop", "if", "then", "else", "end", "br", "br_if", "br_table", "return", "call", "drop",
           "select", "local.get", "local.set", "local.tee", "global.get", "global.set", "memory.size"}
SHAPE = {"module", "func", "export", "param", "result", "local", "global", "mut", "memory", "data", "offset", "i32", "i64"}
ALLOWED = (SHAPE | CONTROL | {"%s.%s" % (t, op) for t in ("i32", "i64") for op in ARITHMETIC + UNARY + [
    "const", "load", "store", "load8_s", "load8_u", "load16_s", "load16_u", "store8", "store16"]}
    | {"i64.extend32_s", "i64.load32_s", "i64.load32_u", "i64.store32", "i32.wrap_i64", "i64.extend_i32_s", "i64.extend_i32_u"})
INDEXED = {"call", "func", "start"}        # words before a function index

IMPORTS = """
  (import "owi" "i32_symbol" (func $ap_i32 (result i32)))
  (import "owi" "i64_symbol" (func $ap_i64 (result i64)))
  (import "owi" "assume" (func $ap_assume (param i32)))
  (import "owi" "assert" (func $ap_assert (param i32)))
"""

# exact integer operations of the clause language; a division by zero makes the clause have no value
HELPERS = """
  (global $ap_undefined (mut i32) (i32.const 0))
  (func $ap_nonzero (param $b i64) (result i32)
    (if (result i32) (i64.eqz (local.get $b)) (then (global.set $ap_undefined (i32.const 1)) (i32.const 0)) (else (i32.const 1))))
  (func $ap_tdiv (param $a i64) (param $b i64) (result i64)
    (if (result i64) (call $ap_nonzero (local.get $b)) (then (i64.div_s (local.get $a) (local.get $b))) (else (i64.const 0))))
  (func $ap_rem (param $a i64) (param $b i64) (result i64)
    (if (result i64) (call $ap_nonzero (local.get $b)) (then (i64.rem_s (local.get $a) (local.get $b))) (else (i64.const 0))))
  (func $ap_off (param $a i64) (param $b i64) (result i32)
    (i32.and (i64.ne (call $ap_rem (local.get $a) (local.get $b)) (i64.const 0))
             (i64.lt_s (i64.xor (call $ap_rem (local.get $a) (local.get $b)) (local.get $b)) (i64.const 0))))
  (func $ap_fdiv (param $a i64) (param $b i64) (result i64)
    (i64.sub (call $ap_tdiv (local.get $a) (local.get $b)) (i64.extend_i32_u (call $ap_off (local.get $a) (local.get $b)))))
  (func $ap_fmod (param $a i64) (param $b i64) (result i64)
    (i64.add (call $ap_rem (local.get $a) (local.get $b))
             (select (local.get $b) (i64.const 0) (call $ap_off (local.get $a) (local.get $b)))))
  (func $ap_min (param $a i64) (param $b i64) (result i64)
    (select (local.get $a) (local.get $b) (i64.lt_s (local.get $a) (local.get $b))))
  (func $ap_max (param $a i64) (param $b i64) (result i64)
    (select (local.get $a) (local.get $b) (i64.gt_s (local.get $a) (local.get $b))))
"""


class Untranslatable(Exception):
    pass


class Clause:
    """Prints a clause as WebAssembly: ("bool", text) as i32, or ("int", text, low, high) as i64."""

    def __init__(self, ranges):
        self.ranges = ranges        # name -> (text that reads it as i64, low, high)

    def number(self, n):
        got = self.go(n)
        if got[0] != "int":
            raise Untranslatable("a truth value used as a number")
        return got[1:]

    def truth(self, n):
        got = self.go(n)
        if got[0] != "bool":
            raise Untranslatable("a number used as a truth value")
        return got[1]

    @staticmethod
    def int(text, lo, hi):
        if lo < I64[0] or hi > I64[1]:
            raise Untranslatable("a value that may need more than 64 bits")
        return "int", text, lo, hi

    def binary(self, op, a, b):
        (x, al, ah), (y, bl, bh) = a, b
        if op in ("add", "sub", "mul"):
            ends = ([al + bl, ah + bh] if op == "add" else [al - bh, ah - bl] if op == "sub" else [p * q for p in (al, ah) for q in (bl, bh)])
            return self.int("(i64.%s %s %s)" % (op, x, y), min(ends), max(ends))
        if op in ("min", "max"):
            pick = min if op == "min" else max
            return self.int("(call $ap_%s %s %s)" % (op, x, y), pick(al, bl), pick(ah, bh))
        if op in ("tdiv", "fdiv"):
            if al == I64[0] and bl <= -1 <= bh:
                raise Untranslatable("a quotient that may need more than 64 bits")
            m = max(abs(al), abs(ah))
        else:
            m = max(abs(bl), abs(bh))
        return self.int("(call $ap_%s %s %s)" % (op, x, y), max(-m, I64[0]), min(m, I64[1]))

    def go(self, n):
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool):
                return "bool", "(i32.const %d)" % n.value
            if type(n.value) is int:
                return self.int("(i64.const %d)" % n.value, n.value, n.value)
        elif isinstance(n, ast.Name) and n.id in self.ranges:
            return ("int",) + self.ranges[n.id]
        elif isinstance(n, ast.BoolOp):         # the second operand is evaluated only when it is needed
            parts = [self.truth(v) for v in n.values]
            text = parts[-1]
            for p in reversed(parts[:-1]):
                text = ("(if (result i32) %s (then %s) (else (i32.const 0)))" if isinstance(n.op, ast.And) else
                        "(if (result i32) %s (then (i32.const 1)) (else %s))") % (p, text)
            return "bool", text
        elif isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return "bool", "(i32.eqz %s)" % self.truth(n.operand)
        elif isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            if isinstance(n.operand, ast.Constant) and type(n.operand.value) is int:
                return self.int("(i64.const %d)" % -n.operand.value, -n.operand.value, -n.operand.value)
            return self.binary("sub", ("(i64.const 0)", 0, 0), self.number(n.operand))
        elif isinstance(n, ast.BinOp):
            op = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}.get(type(n.op))
            if op:
                return self.binary(op, self.number(n.left), self.number(n.right))
        elif isinstance(n, ast.Compare):
            if len(n.ops) > 1:
                items = [n.left] + n.comparators
                return self.go(ast.BoolOp(ast.And(), [ast.Compare(items[i], [op], [items[i + 1]]) for i, op in enumerate(n.ops)]))
            op = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt_s", ast.LtE: "le_s", ast.Gt: "gt_s", ast.GtE: "ge_s"}.get(type(n.ops[0]))
            a, b = self.go(n.left), self.go(n.comparators[0])
            if op and a[0] == b[0] == "int":
                return "bool", "(i64.%s %s %s)" % (op, a[1], b[1])
            if op in ("eq", "ne") and a[0] == b[0] == "bool":
                return "bool", "(i32.%s %s %s)" % (op, a[1], b[1])
        elif isinstance(n, ast.IfExp):
            c, a, b = self.truth(n.test), self.go(n.body), self.go(n.orelse)
            if a[0] == b[0]:
                text = "(if (result %s) %s (then %s) (else %s))" % ("i32" if a[0] == "bool" else "i64", c, a[1], b[1])
                return ("bool", text) if a[0] == "bool" else self.int(text, min(a[2], b[2]), max(a[3], b[3]))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1 and "result" not in {x.id for x in ast.walk(a[0]) if isinstance(x, ast.Name)}:
                return self.go(a[0])            # numbers are passed by value: the entry value is the value
            if f == "implies" and len(a) == 2:
                return "bool", "(if (result i32) %s (then %s) (else (i32.const 1)))" % (self.truth(a[0]), self.truth(a[1]))
            if f == "abs" and len(a) == 1:
                x, lo, hi = self.number(a[0])
                return self.binary("max", (x, lo, hi), self.binary("sub", ("(i64.const 0)", 0, 0), (x, lo, hi))[1:])
            if f in ("min", "max", "tdiv", "rem") and len(a) == 2:
                return self.binary(f, self.number(a[0]), self.number(a[1]))
        raise Untranslatable("a form with no exact translation")


def fits(text):
    """None, or why the module is not one Owi is asked about."""
    before = ""
    for node in wasm.walk(wasm.read(text)):
        if node.head == "memory" and any(isinstance(x, wasm.Atom) and x.text in ("i64", "shared") for x in node[1:]):
            return "a 64-bit or shared memory"
        for x in node:
            if not isinstance(x, wasm.Atom) or x.text.startswith('"'):
                before = ""
                continue
            w = x.text
            if w.startswith("$ap_"):
                return "the name %s" % w
            if before in INDEXED and re.match(r"^[+\d]", w):
                return "a function named by its number"     # the driver's imports would shift it
            if re.match(r"^[a-z]", w) and w not in ALLOWED and not re.match(r"^(?:offset|align)=\w+$", w):
                return w
            before = w
    return None


class Owi(backends.Backend):
    name, langs, method, adapter = "owi", ("wasm",), backends.BOUNDED, True
    trust = ("Owi's symbolic semantics of WebAssembly and its SMT solver (Z3), whose answers are accepted without a certificate; "
             "the contract as translated to 64-bit WebAssembly arithmetic by AnyProof, with every i32 and i64 read as a signed "
             "number; memory and globals start as the module declares them; the depth of calls is not limited in Owi, as it is "
             "in a real runtime")
    install = ("the static Linux x86-64 binary from github.com/OCamlPro/owi/releases/tag/nightly, or opam install owi z3; "
               "no macOS build is published")

    def detect(self):
        exe = backends.find_tool("owi")
        return exe and backends._version([exe, "--version"])

    def plan(self, text, func, spec):
        """What the driver needs, or Untranslatable."""
        fn = next((f for f in langtest.LANGUAGES["wasm"].functions(text) if f["name"] == func), None)
        if fn is None or spec.get("raises") or len(fn["results"]) > 1:
            raise Untranslatable("not a function with one result and a plain contract")
        if any(t not in wasm.LIMITS for _, t in fn["params"]) or any(t not in wasm.LIMITS for t in fn["results"]):
            raise Untranslatable("a parameter or result that is not an integer")
        why = fits(text)
        if why:
            raise Untranslatable(why)
        items = wasm.function_list(text)
        at = next(k for k, f in enumerate(items) if func in f["exports"])
        wide = lambda get, t: "(i64.extend_i32_s %s)" % get if t == "i32" else get
        ranges = {p: (wide("(local.get $ap_p%d)" % k, t),) + wasm.LIMITS[t] for k, (p, t) in enumerate(fn["params"])}
        after = dict(ranges)
        if fn["results"]:
            after["result"] = (wide("(local.get $ap_r)", fn["results"][0]),) + wasm.LIMITS[fn["results"][0]]
        read = lambda t, names: Clause(names).truth(langtest.clause_tree(t))
        return {"text": text, "id": items[at]["id"], "node": items[at]["node"], "params": fn["params"], "results": fn["results"],
                "requires": [read(t, ranges) for t in spec.get("requires", [])],
                "ensures": [read(t, after) for t in spec.get("ensures", [])]}

    @staticmethod
    def program(plan, what, only=None):
        """The module with the driver in it. what: reach, defined or contract."""
        text, call = plan["text"], plan["id"]
        forms = wasm.read(text)
        mod = next((f for f in forms if isinstance(f, wasm.Node) and f.head == "module"), None)
        end = mod.end - 1 if mod else len(text)
        first = next(iter(wasm.fields(text))).start
        name = plan["node"][0].end
        rows = ["  (func $ap_main (export \"ap_main\")"]
        rows += ["    (local $ap_p%d %s)" % (k, t) for k, (_, t) in enumerate(plan["params"])]
        rows += ["    (local $ap_r %s)" % t for t in plan["results"]] + ["    (local $ap_c i32)"]
        rows += ["    (local.set $ap_p%d (call $ap_%s))" % (k, t) for k, (_, t) in enumerate(plan["params"])]
        for c in plan["requires"]:          # an input on which a requires clause has no value is not an input of the contract
            rows += ["    (local.set $ap_c %s)" % c, "    (call $ap_assume (i32.eqz (global.get $ap_undefined)))",
                     "    (call $ap_assume (local.get $ap_c))"]
        run = "(call %s%s)" % (call or "$ap_target", "".join(" (local.get $ap_p%d)" % k for k in range(len(plan["params"]))))
        rows.append("    (local.set $ap_r %s)" % run if plan["results"] else "    " + run)
        if what == "reach":
            rows.append("    (call $ap_assert (i32.const 0))")
        for k, c in enumerate(plan["ensures"]) if what != "reach" else ():
            if only is None or only == k:
                rows += ["    (local.set $ap_c %s)" % c, "    (call $ap_assert (%s))" % (
                    "i32.eqz (global.get $ap_undefined)" if what == "defined" else "local.get $ap_c")]
        rows.append("  )")
        driver = HELPERS + "\n".join(rows) + "\n"
        return (text[:first] + IMPORTS + text[first:name] + ("" if call else " $ap_target") + text[name:end] + "\n" + driver + text[end:])

    def launch(self, program, *flags):
        """(answer, inputs by position, what Owi said): answer is ok, assert, trap or a reason why it is open."""
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.wat")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(program)
            try:
                r = procs.call([backends.find_tool("owi"), "wasm", "sym", "--entry-point=ap_main", "--model-format=json", "--color=never",
                                    "--no-worker-isolation", "--timeout=%d" % SECONDS, "-w", str(WORKERS),
                                    "--workspace=" + os.path.join(d, "out")] + list(flags) + [path],
                                   capture_output=True, text=True, errors="replace", timeout=SECONDS + 20, cwd=d, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return "it did not end in %d seconds" % (SECONDS + 20), None
            except OSError as e:
                return "it could not run: %s" % e, None
        said = r.stdout + "\n" + r.stderr
        if r.returncode == 0:
            clean = "All OK!" in said and not re.search(r"ERROR|WARN|incomplete|unknown", said)
            return ("ok" if clean else "its answer was not understood: %s" % said.strip()[:120]), None
        if r.returncode == 13 and "Reached problem!" in said:
            m = re.search(r"^\{.*?^\}", said, re.M | re.S)
            values = {}
            try:
                for x in json.loads(m.group(0))["model"]:
                    values[x["symbol"]] = int(x["value"])
            except (AttributeError, ValueError, KeyError, TypeError):
                values = None
            trap = re.search(r"Trap: (.*)", said)
            return ("trap: " + trap.group(1).strip() if trap else "assert"), values
        if r.returncode == 33:
            return "its time limit of %d seconds was reached" % SECONDS, None
        told = re.search(r"\[ERROR\] (.*)", said)
        return "it ended with status %d: %s" % (r.returncode, told.group(1)[:160] if told else said.strip()[-160:]), None

    @staticmethod
    def inputs(values, plan):
        """A parameter the model leaves out may have any value: 0."""
        if values is None:
            return None
        out = {}
        for k, (p, t) in enumerate(plan["params"]):
            lo, hi = wasm.LIMITS[t]
            out[p] = (values.get("symbol_%d" % k, 0) - lo) % (hi - lo + 1) + lo
        return out

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        try:
            plan = self.plan(text, func, spec)
        except (Untranslatable, langtest.Unreadable, SyntaxError, RecursionError, StopIteration):
            return None         # never check a different claim from the one written
        no = lambda why: {"status": "inconclusive", "reason": "Owi: " + why}
        scope = "inputs that meet the requires clauses" if plan["requires"] else "all inputs"
        found = lambda what, values: {"status": "potential_counterexample", "failures": [{
            "status": "potential_counterexample", "what": what, "line": None, "inputs": self.inputs(values, plan),
            "reason": "reported by Owi for %s; not replayed by AnyProof" % scope}]}
        said, values = self.launch(self.program(plan, "contract"))
        if said.startswith("trap: "):
            return found("the function traps: %s" % said[6:], values)
        if said == "assert":
            for k, clause in enumerate(spec["ensures"]):
                one, values = self.launch(self.program(plan, "contract", k), "--fail-on-assertion-only")
                if one == "assert":
                    # a clause without a value on this input is not a false one
                    sure, _ = self.launch(self.program(plan, "defined", k), "--fail-on-assertion-only")
                    if sure == "ok":
                        return found("ensures clause violated: " + clause, values)
                    return no("the ensures clause '%s' has no value on some input, or that was not decided" % clause)
            return no("a failed clause was not found again")
        if said != "ok":
            return no("%s, so not every path was explored" % said)
        said, _ = self.launch(self.program(plan, "defined"), "--fail-on-assertion-only") if plan["ensures"] else ("ok", None)
        if said != "ok":
            return no("an ensures clause has no value on some input" if said == "assert" else said)
        said, _ = self.launch(self.program(plan, "reach"), "--fail-on-assertion-only")
        if said != "assert":
            return no("no input meets the requires clauses and lets the function return" if said == "ok" else said)
        return {"status": "bounded_no_violation", "bound": "every path, for %s, found within %d seconds" % (scope, SECONDS),
                "within": "every path, with memory and globals as the module declares them",
                "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
                "reason": "Owi explored every path of the function for %s, with no timeout and no unknown answer, and found no trap%s. "
                          "Memory and globals start as the module declares them; every i32 and i64 is read as signed; exhaustion of "
                          "the call stack is not modelled; the answers of its solver are not checked, so this is not a proof" % (
                              scope, " and no violated ensures clause" if plan["ensures"] else "")}


BACKEND = Owi()
