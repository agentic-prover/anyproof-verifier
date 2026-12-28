"""WebAssembly text files (.wat), tested against their contracts (no proof method here).

    ;; requires: b != 0
    ;; ensures: result == tdiv(a, b)
    (func $div (export "div") (param $a i32) (param $b i32) (result i32)
      (i32.div_s (local.get $a) (local.get $b)))

Integers have no sign in WebAssembly. A clause reads every i32 and i64, parameter or result, as a
SIGNED two's-complement number. The unsigned reading of an i32 `x` can be written `x % 4294967296`
(`%` in a clause is the remainder that is never negative for a positive divisor).

Names. An exported function is reported under its export name (the first one), written in the
`(func` itself or in a separate `(export "name" (func $f))`. A function that is not exported cannot
be called from outside: it is reported, as `$name`, with that reason. A parameter is called by its
identifier without the `$`; parameters without an identifier are p0, p1, ... by position. An
identifier a clause could not name, or would read as something else (`$a-b`, `$result`), makes the
function unsupported. A function with several results has the list of them as `result`.

A run. The module is compiled once by wasmtime and gets a new store and a new instance for EACH
call, so memory, globals and tables are as the module declares them every time. Python reads the
arguments and the result back and evaluates the clauses with exact integers and fractions (the
evaluator of lua.py, the bookkeeping of fsharp.py), so wraparound of i32.add and the like shows as a
violated `result == a + b`. No WebAssembly instruction takes part in evaluating a clause.

- Every trap is a failure of the function: unreachable, division by zero, overflow of a division
  or a conversion, an access outside memory or a table, a wrong indirect call, exhausted stack.
  The stack limit is wasmtime's (512 KiB); the WebAssembly standard leaves it open.
- A call that uses more than FUEL instructions ends the run as not tested, and is not a failure.
- A module with imports is refused: the function would depend on code that is not in the file.
  Shared memory, threads and relaxed SIMD are refused or switched off. A memory may grow to 256 MiB;
  beyond that `memory.grow` answers -1, which the standard allows at any size.
- Contents of memory and globals after the call are not visible to a clause.
- A quarter of the generated inputs have a limit of its type (or a neighbour) as one argument, i64
  included; the others are the small and 32-bit values the core generates.
"""
import json
import keyword
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

from ..langtest import Language, Unreadable
from .fsharp import WANTED, admitted, as_json, read_rows, settle, step
from .lua import check
from .. import procs

SECONDS = 40            # for one process with all calls of one function
FUEL = 50_000_000       # instructions of one call
TYPES = {"i32": "int", "i64": "int", "f32": "float", "f64": "float"}
LIMITS = {"i32": (-(2 ** 31), 2 ** 31 - 1), "i64": (-(2 ** 63), 2 ** 63 - 1)}
RESERVED = {"result", "true", "false", "old", "len", "forall", "exists", "implies"}
TRUST = ("wasmtime's compiler and runtime; every i32 and i64 is read as a signed number in the clauses; "
         "each call runs in a new instance of the module")


# ------------------------------------------------------------------ reading the text format

class Node(list):
    """A parenthesised form: its items are Atoms and Nodes. start and end are text positions."""
    start = end = 0

    @property
    def head(self):
        return self[0].text if self and isinstance(self[0], Atom) else ""


class Atom:
    def __init__(self, text, start):
        self.text, self.start, self.end = text, start, start + len(text)


TOKEN = re.compile(r'\s+|;;[^\n]*|"(?:[^"\\]|\\.)*"|[()]|[^\s()";]+')


def read(text):
    """The top-level forms of a .wat file. SyntaxError when it is not well formed."""
    root = Node()
    stack, at = [root], 0
    while at < len(text):
        if text.startswith("(;", at):       # block comments nest
            depth, i = 1, at + 2
            while depth and i < len(text):
                two = text[i:i + 2]
                depth += {"(;": 1, ";)": -1}.get(two, 0)
                i += 2 if two in ("(;", ";)") else 1
            if depth:
                raise SyntaxError("a block comment is not closed")
            at = i
            continue
        m = TOKEN.match(text, at)
        if not m:
            raise SyntaxError("unexpected character at line %d" % (text.count("\n", 0, at) + 1))
        t = m.group(0)
        if t == "(":
            node = Node()
            node.start = at
            stack[-1].append(node)
            stack.append(node)
        elif t == ")":
            if len(stack) == 1:
                raise SyntaxError("an unmatched ) at line %d" % (text.count("\n", 0, at) + 1))
            stack.pop().end = m.end()
        elif not t.isspace() and not t.startswith(";;"):
            stack[-1].append(Atom(t, at))
        at = m.end()
    if len(stack) != 1:
        raise SyntaxError("a ( is not closed")
    return root


def fields(text):
    """The module's fields (Nodes), for a file with one text module, with or without `(module`."""
    forms = read(text)
    mods = [f for f in forms if isinstance(f, Node) and f.head == "module"]
    if not mods:
        out = list(forms)
    elif len(forms) == 1:
        out = mods[0][1:]
        if out and isinstance(out[0], Atom) and out[0].text.startswith("$"):
            out = out[1:]
    else:
        raise SyntaxError("more than one module in the file")
    if any(not isinstance(f, Node) for f in out):
        raise SyntaxError("not a module in the text format")
    return out


def walk(node):
    yield node
    for x in node:
        if isinstance(x, Node):
            yield from walk(x)


def string(atom):
    """The text of a string token, or None when it has escapes."""
    t = atom.text if isinstance(atom, Atom) else ""
    return t[1:-1] if len(t) >= 2 and t[0] == '"' and "\\" not in t else None


def function_list(text):
    """Every function of the module as {"id", "exports", "line", "params": [(name or None, type)],
    "results", "why": None or why it is not called, "node", "body": index of the first instruction}."""
    items, out = fields(text), []
    for f in items:
        if f.head != "func":
            continue
        rest, ident = list(f[1:]), None
        if rest and isinstance(rest[0], Atom) and rest[0].text.startswith("$"):
            ident = rest.pop(0).text
        fn = {"id": ident, "exports": [], "params": [], "results": [], "why": None, "node": f,
              "line": text.count("\n", 0, f.start) + 1}
        if not re.match(r"^\s*(\(\s*module(\s+\$\S+)?)?\s*$", text[text.rfind("\n", 0, f.start) + 1:f.start]):
            fn["why"] = "the function (it starts on a line with other code, so its contract cannot be told)"
        while rest and isinstance(rest[0], Node) and rest[0].head in ("export", "import", "type", "param", "result"):
            n = rest.pop(0)
            if n.head == "export":
                fn["exports"].append(string(n[1]) if len(n) > 1 else None)
            elif n.head == "import":
                fn["why"] = "the function (it is imported)"
            elif n.head == "type":
                fn["why"] = "the function (write its parameters and results in the function itself, not by a type use)"
            else:
                words = [x.text if isinstance(x, Atom) else None for x in n[1:]]
                if n.head == "param" and words and words[0] and words[0].startswith("$"):
                    fn["params"].append((words[0][1:], words[1] if len(words) == 2 else None))
                else:
                    (fn["params"].extend((None, w) for w in words) if n.head == "param" else fn["results"].extend(words))
        out.append(fn)
    for f in items:
        if f.head == "export" and len(f) == 3 and isinstance(f[2], Node) and f[2].head == "func" and len(f[2]) == 2 \
                and isinstance(f[2][1], Atom):
            ref = f[2][1].text
            hit = [x for x in out if x["id"] == ref] if ref.startswith("$") else (
                out[int(ref):int(ref) + 1] if ref.isdigit() else [])
            for x in hit:
                x["exports"].append(string(f[1]))
    return out


# ------------------------------------------------------------------ the program that calls the function

PROGRAM = r'''
import json, struct, sys
import wasmtime
def bits(v): return {"d": str(struct.unpack(">q", struct.pack(">d", v))[0])}
def shown(v): return bits(v) if isinstance(v, float) else v
def stop(why):
    sys.stderr.write("not tested: %s\n" % " ".join(str(why).split())[:280])
    sys.exit(3)
with open(sys.argv[1], encoding="utf-8") as fh:
    job = json.load(fh)
only = sys.argv[3] if len(sys.argv) > 3 else None
config = wasmtime.Config()
config.consume_fuel = True
config.wasm_threads = False
config.wasm_relaxed_simd = False
config.cranelift_nan_canonicalization = True
engine = wasmtime.Engine(config)
try:
    module = wasmtime.Module(engine, job["unit"])
except wasmtime.WasmtimeError as e:
    stop("the module is not valid: %s" % e)
if list(module.imports):
    stop("not run on generated inputs: the module has imports")
kinds = {"i32": wasmtime.Val.i32, "i64": wasmtime.Val.i64, "f32": wasmtime.Val.f32, "f64": wasmtime.Val.f64}
ty = next((e.type for e in module.exports if e.name == job["name"]), None)
if not isinstance(ty, wasmtime.FuncType) or [str(t) for t in ty.params] != job["types"] or [str(t) for t in ty.results] != job["results"]:
    stop("the exported function does not have the type that was read from the text")
with open(sys.argv[2], "w", encoding="utf-8") as log:
    def row(**r):
        log.write(json.dumps(r) + "\n")
        log.flush()
    done = 0
    for i, case in job["cases"].items():
        if only is not None and i != only:
            continue
        store = wasmtime.Store(engine)          # a new store and instance: memory and globals are fresh
        store.set_fuel(job["fuel"])
        store.set_limits(memory_size=256 << 20)
        try:
            instance = wasmtime.Instance(store, module, [])
        except (wasmtime.Trap, wasmtime.WasmtimeError) as e:
            stop("the module could not be instantiated: %s" % str(e).split("\n")[-1])
        args = [kinds[t](struct.unpack(">d", struct.pack(">q", int(v["d"])))[0] if isinstance(v, dict) else v)
                for t, v in zip(job["types"], case)]
        given = [shown(a.value) for a in args]
        row(i=int(i), **{"in": given})
        try:
            got = instance.exports(store)[job["name"]](store, *args)
        except wasmtime.Trap as e:
            code = e.trap_code.name if e.trap_code is not None else "UNKNOWN"
            if code in ("OUT_OF_FUEL", "INTERRUPT"):
                row(i=int(i), st="stop", msg="a call did not finish within %d instructions" % job["fuel"])
            else:
                row(i=int(i), st="err", msg="traps: %s" % code.lower().replace("_", " "))
            break
        except wasmtime.WasmtimeError as e:
            row(i=int(i), st="err" if "exception" in str(e).lower() else "stop", msg="ends with an error: %s" % str(e)[:200])
            break
        n = len(job["results"])
        value = None if n == 0 else [shown(x) for x in got] if n > 1 else shown(got)
        row(i=int(i), st="ok", r=value, out=given)
        done += 1
        if done >= job["wanted"]:
            break
'''


def run(path, python):
    """The step that `command` starts: calls the function on all cases, judges, prints the JSON line."""
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)

    def execute(only):
        with tempfile.TemporaryDirectory(dir=os.path.dirname(path)) as d:
            log = os.path.join(d, "log")
            try:
                r = procs.call([python, "-I", "-c", PROGRAM, path, log] + ([str(only)] if only is not None else []),
                                   capture_output=True, text=True, timeout=SECONDS, stdin=subprocess.DEVNULL, cwd=d)
            except subprocess.TimeoutExpired:
                return None, "the calls did not finish in %d seconds" % SECONDS
            told = [x for x in r.stderr.split("\n") if x.startswith("not tested:")]
            if told:
                return None, told[-1][len("not tested:"):].strip()
            rows = read_rows(log)
            if r.returncode != 0 or len(rows) % 2:
                return None, "wasmtime ended with status %d: %s" % (r.returncode, (r.stderr.strip().split("\n") or [""])[-1])
            return rows, None
    return settle(meta, execute)


# ------------------------------------------------------------------ the plug-in

def spread(cases, limits, seed=20261227):
    """Changes GENERATED cases in place (a list of a thousand or more; given cases are left alone):
    every number is brought into the range of its declared type, and every fourth case gets a value
    at or next to a limit of its type, or zero, for one of its integers. `limits` has (low, high)
    for an integer parameter or a list of integers and None for any other."""
    if len(cases) < 1000:
        return
    rng = random.Random(seed)
    places = [k for k, lim in enumerate(limits) if lim]

    def fold(v, lo, hi):
        if isinstance(v, list):
            return [fold(x, lo, hi) for x in v]
        return v if lo <= v <= hi else -v if lo <= -v <= hi else lo + (v - lo) % (hi - lo + 1)
    for i, case in enumerate(cases):
        for k in places:
            case[k] = fold(case[k], *limits[k])
        if i % 4 == 3 and places:
            k = rng.choice(places)
            lo, hi = limits[k]
            v = rng.choice((lo, lo + 1, hi - 1, hi, hi // 2 + 1, 0))
            if not isinstance(case[k], list):
                case[k] = v
            elif case[k]:
                case[k][rng.randrange(len(case[k]))] = v


class Wasm(Language):
    name = "wasm"
    suffixes = (".wat",)
    needs = ("wasmtime-python",)
    trust = TRUST
    reading = "every i32 and i64 is read as a signed number"
    # words, also in a comment: a module that imports, shares memory or waits is not run
    refuse = (r"\(\s*import\b", r"\bshared\b", r"\batomic\.\w+", r"\(\s*component\b",
              r"\(\s*module\s+(?:\$\S+\s+)?(?:binary|quote|definition|instance)\b")

    def functions(self, text):
        out, seen = [], {}
        for f in function_list(text):
            name = next((e for e in f["exports"] if e), None)
            why = f["why"]
            if name is None:
                name = f["id"] or "function at line %d" % f["line"]
                why = why or ("the function (its export name has escapes)" if f["exports"] else
                              "the function (it is not exported)")
            params = []
            used = {p for p, _ in f["params"] if p}
            for k, (p, t) in enumerate(f["params"]):
                shown = p if p is not None else "p%d" % k
                if p is None and shown in used:
                    why = why or "parameter %d (it has no name)" % (k + 1)
                if not re.match(r"^[A-Za-z_]\w*$", shown) or keyword.iskeyword(shown) or shown in RESERVED:
                    params.append(("%s (a clause cannot use this name)" % shown, None))
                else:
                    params.append((shown, t if t in TYPES else None))
            if any(t not in TYPES for t in f["results"]):
                why = why or "the result (it is not i32, i64, f32 or f64)"
            if why:
                params = [(why, None)] + params
            entry = {"name": name, "line": f["line"], "params": params,
                     "ret": " ".join(t or "?" for t in f["results"]) or None, "results": f["results"]}
            if name in seen:            # an export name can be used once; the module is not valid
                seen[name]["params"] = entry["params"] = [("the function (its name is used twice)", None)]
            seen[name] = entry
            out.append(entry)
        return out

    def kind(self, t):
        return TYPES.get(t)

    def expr(self, n, params, bound=(), old=False):
        """A clause is checked to be one the evaluator knows and handed on as text."""
        import ast
        check(n, params, tuple(bound))
        return ast.unparse(n)

    def harness(self, source, fn, cases, kinds, requires, ensures):
        if not fn["results"] and any(re.search(r"\bresult\b", c) for c in ensures):
            raise Unreadable("a clause speaks of the result of a function that has none")
        params, types = [p for p, _ in fn["params"]], [t for _, t in fn["params"]]
        limits = [LIMITS.get(t) for t in types]
        spread(cases, limits)
        kept = admitted(params, cases, kinds, limits, requires)
        for i in list(kept):        # an f32 argument is a number an f32 holds exactly
            for v, t in zip(kept[i], types):
                try:
                    exact = t != "f32" or struct.unpack(">f", struct.pack(">f", v))[0] == v
                except OverflowError:
                    exact = False
                if not exact:
                    kept.pop(i, None)
        return json.dumps({"params": params, "types": types, "results": fn["results"], "name": fn["name"], "unit": source,
                           "ensures": list(ensures), "fuel": FUEL, "wanted": WANTED,
                           "cases": {str(i): as_json(c) for i, c in kept.items()}})

    def command(self, path, work):
        from ..backends import find_tool
        return [(step("wasm", path, find_tool("wasmtime-python") or ""), 2 * SECONDS + 20)]


LANGUAGE = Wasm()
