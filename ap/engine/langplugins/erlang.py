"""Erlang/OTP, tested against its contract (no proof method here). Also the shared part of Elixir.

Tested are exported functions with a type specification. The contract stands directly above the
`-spec` (or between it and the function); a clause names a parameter as the function heads do:

    % requires: N >= 0
    % ensures: result >= 1
    -spec fact(non_neg_integer()) -> pos_integer().
    fact(0) -> 1;
    fact(N) -> N * fact(N - 1).

Parameter names. The variable that the clauses of the function use at that position (`N` above,
`Xs` for `[_|_] = Xs`). Where they use none, or different ones, the name in the specification
(`-spec f(N :: integer())`), else `arg1`, `arg2`, ... Functions with the same name and another
number of parameters are other functions: if two of them are exported, each is reported as `name/2`.

Kinds. `integer()`, `non_neg_integer()`, `pos_integer()`, `neg_integer()`, `byte()`, `char()`, `1..9`
-> int; generated values outside a declared range are moved into it. `boolean()`; `float()`,
`number()` (floats are generated); `binary()` -> a string, passed as UTF-8; `[T]`, `list(T)`,
`nonempty_list(T)`. `string()` is a list of code points in Erlang; in a clause it is a string:
`len(S)` counts code points, `S[k] == "a"` compares characters, and a comparison of text with a
number or a list has no value. Without a specification, or with one that has several clauses, a
type variable or any other type, the function is reported as unsupported, with the reason.

How a run is made, and who evaluates what
-----------------------------------------
1. `harness` (in the engine's process) evaluates `requires` with Python's integers and keeps the
   cases that satisfy it. The "program" is a JSON description of the run, holding the source text.
2. `run` (this file started as a script) writes the unchanged source and the module `ap_run`
   (RUNNER below), and starts one Erlang machine. That compiles both, examines the compiled code,
   and calls the real function once per case, each in a new process, so nothing is kept between calls.
3. `run` evaluates every `ensures` clause on what came back: integers are unbounded on both
   sides, floats are compared as exact fractions. A clause without a value on an input (index
   out of range, division by zero, values of different types) is neither held nor failed there.
   Values never change, so `old(x)` is `x`.

What is not run. The regular expressions in `refuse` catch the plain cases. The decision is made
on the compiled code: every call, and every `fun M:F/A`, must be to the file itself or to a
function on a list of modules and built-ins known to stay inside (`allowed` in RUNNER); a call to
a module known only when it runs, `receive` and `!` are refused. `io:format` is allowed and
writes nothing. Files with macros (`-define`) or includes are not run either.

Failures and declining
----------------------
- `throw`, `exit`, and `error(...)` written in the file are the function declining the input. A
  runtime error (`function_clause`, `badarith`, `badmatch`, `case_clause`, `badarg` from a
  built-in or library function, ...) is a failure, clause -1. They are told apart by the top
  frame of the stack trace: a frame of a built-in or library function is a failure; so is a frame of
  the file with a reason the runtime itself raises there, unless that source line has a written
  `error(R)` whose R can be that reason. Then it counts as declining (in doubt, no failure).
- A result that is not of the declared type (`0` for `float()`, `-1` for `non_neg_integer()`) is
  a failure, when the declared type is one of the kinds above; other result types are not judged.
- More than 256 MB in one call (endless recursion; there is no stack overflow on this machine),
  more than 5 seconds, or a `system_limit` error ends the run as not tested.
"""
import ast
import json
import math
import os
import re
import struct
import subprocess
import sys
from fractions import Fraction

WANTED = 200
LIMIT = 40          # seconds for the Erlang machine
DIGITS = 1 << 12000


# ------------------------------------------------------------------ exact clause evaluation
# (as in lua.py, with atoms, and with no answer for text against numbers)

class NoValue(Exception):
    """The clause has no value on this input: it is neither held nor failed."""


class Opaque:
    """A value a clause cannot talk about: a tuple, a map, a fun, bytes that are not text, or (`big`)
    a value too large to be handed over, of which not even the type is judged."""

    def __init__(self, what, big=False):
        self.what, self.big = what, big


class Atom(str):
    """An atom other than true and false (and nil in Elixir). It equals only itself."""


def number(v, finite=True):
    if type(v) is int or isinstance(v, Fraction):
        return v
    if type(v) is float:
        if math.isnan(v) or math.isinf(v):
            if finite:
                raise NoValue("arithmetic on %r" % v)
            return v
        return Fraction(v)
    raise NoValue("%s is not a number" % show(v))


def truth(v):
    if v is True or v is False:
        return v
    raise NoValue("a condition that is not true or false")


def same(a, b):
    """Equality of two values of the clause language."""
    for x in (a, b):
        if isinstance(x, Opaque):
            raise NoValue(x.what)
    if isinstance(a, Atom) or isinstance(b, Atom):
        return isinstance(a, Atom) and isinstance(b, Atom) and str(a) == str(b)
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) or isinstance(b, bool):
        if isinstance(a, bool) and isinstance(b, bool):
            return a == b
        if isinstance(a, (int, float, Fraction)) and isinstance(b, (int, float, Fraction)):
            raise NoValue("a boolean compared with a number")
        return False
    if isinstance(a, (int, float, Fraction)) and isinstance(b, (int, float, Fraction)):
        return number(a, False) == number(b, False)     # exact; NaN equals nothing
    if isinstance(a, str) and isinstance(b, str):
        return a == b
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all([same(x, y) for x, y in zip(a, b)])
    # text against a number or a list: in Erlang "a" is [97], so neither answer would be right
    raise NoValue("text, a number and a list are not compared with each other")


def ordered(op, a, b):
    if isinstance(a, Atom) or isinstance(b, Atom):
        raise NoValue("an ordering of atoms")
    if isinstance(a, str) and isinstance(b, str):
        pass
    elif isinstance(a, bool) or isinstance(b, bool):
        raise NoValue("an ordering of booleans")
    else:
        a, b = number(a, False), number(b, False)
    return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b}[op]


def sequence(v):
    if isinstance(v, (list, str)) and not isinstance(v, Atom):
        return v
    raise NoValue("%s has no length" % show(v))


def integer(v):
    if type(v) is int:
        return v
    v = number(v)
    if v.denominator == 1:
        return int(v)
    raise NoValue("not an integer")


def evaluate(n, env, bound=None, old=False):
    """The value of a clause tree. env: {"now": {param: value}, "old": {...}, "result": value}."""
    bound = bound or {}
    go = lambda x, b=bound, o=old: evaluate(x, env, b, o)
    if isinstance(n, ast.Constant):
        return n.value
    if isinstance(n, ast.Name):
        if n.id in bound:
            return bound[n.id]
        if n.id == "result":
            if "result" not in env:
                raise NoValue("result before the call")
            v = env["result"]
        else:
            v = env["old" if old else "now"][n.id]
        if isinstance(v, Opaque):
            raise NoValue(v.what)
        return v
    if isinstance(n, ast.BoolOp):
        if isinstance(n.op, ast.And):
            return all(truth(go(v)) for v in n.values)
        return any(truth(go(v)) for v in n.values)
    if isinstance(n, ast.UnaryOp):
        if isinstance(n.op, ast.Not):
            return not truth(go(n.operand))
        v = go(n.operand)
        if isinstance(v, bool):
            raise NoValue("arithmetic on a boolean")
        return -number(v)
    if isinstance(n, ast.BinOp):
        a, b = go(n.left), go(n.right)
        if isinstance(n.op, ast.Add) and not isinstance(a, Atom) and not isinstance(b, Atom) and (isinstance(a, str) and isinstance(b, str) or isinstance(a, list) and isinstance(b, list)):
            return a + b
        if isinstance(a, bool) or isinstance(b, bool):
            raise NoValue("arithmetic on a boolean")
        a, b = number(a), number(b)
        if isinstance(n.op, ast.Add):
            return a + b
        if isinstance(n.op, ast.Sub):
            return a - b
        if isinstance(n.op, ast.Mult):
            return a * b
        if b == 0:
            raise NoValue("division by zero")
        return a // b if isinstance(n.op, ast.FloorDiv) else a % b
    if isinstance(n, ast.Compare):
        left = go(n.left)
        for op, right in zip(n.ops, n.comparators):
            right = go(right)
            if isinstance(op, (ast.Eq, ast.NotEq)):
                ok = same(left, right) != isinstance(op, ast.NotEq)
            else:
                ok = ordered(type(op), left, right)
            if not ok:
                return False
            left = right
        return True
    if isinstance(n, ast.Subscript):
        xs, i = sequence(go(n.value)), go(n.slice)
        if isinstance(i, bool):
            raise NoValue("a boolean as an index")
        i = integer(i)
        if i < 0 or i >= len(xs):
            raise NoValue("index %d out of range" % i)
        return xs[i]
    if isinstance(n, ast.IfExp):
        return go(n.body) if truth(go(n.test)) else go(n.orelse)
    f, a = n.func.id, n.args
    if f == "len":
        return len(sequence(go(a[0])))
    if f == "old":
        return evaluate(a[0], env, bound, True)
    if f == "implies":
        return (not truth(go(a[0]))) or truth(go(a[1]))
    if f in ("forall", "exists", "all", "any"):
        every = f in ("forall", "all")
        if f in ("forall", "exists"):
            var, body, lo, hi = a[0].id, a[3], go(a[1]), go(a[2])
        else:
            g = a[0].generators[0]
            var, body = g.target.id, a[0].elt
            if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                lo, hi = (go(g.iter.args[0]) if len(g.iter.args) == 2 else 0), go(g.iter.args[-1])
            else:
                lo = hi = None
                items = sequence(go(g.iter))
        if lo is not None or hi is not None:
            if isinstance(lo, bool) or isinstance(hi, bool):
                raise NoValue("a boolean as a bound")
            lo, hi = integer(lo), integer(hi)
            if hi - lo > 2000000:
                raise NoValue("a quantifier over more than 2000000 values")
            items = range(lo, hi)
        for k in items:
            if truth(evaluate(body, env, dict(bound, **{var: k}), old)) != every:
                return not every
        return every
    vals = [go(x) for x in a]
    if f in ("min", "max"):
        if len(vals) == 1 and isinstance(vals[0], list):
            vals = vals[0]
        if not vals or any(isinstance(v, bool) for v in vals):
            raise NoValue("%s of nothing or of booleans" % f)
        keys = [number(v, False) for v in vals]
        if any(type(k) is float and math.isnan(k) for k in keys):
            raise NoValue("%s of NaN" % f)
        best = (min if f == "min" else max)(range(len(vals)), key=lambda i: keys[i])
        return vals[best]
    if any(isinstance(v, bool) for v in vals):
        raise NoValue("arithmetic on a boolean")
    if f == "abs":
        return abs(number(vals[0]))
    x, y = vals
    if type(x) is not int or type(y) is not int:
        raise NoValue("%s of values that are not integers" % f)
    if y == 0:
        raise NoValue("division by zero")
    q = abs(x) // abs(y) * (1 if (x >= 0) == (y >= 0) else -1)
    return q if f == "tdiv" else x - y * q


def show(v):
    if v is None:
        return "nil"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, float):
        return "nan" if math.isnan(v) else ("-inf" if v < 0 else "inf") if math.isinf(v) else repr(v)
    if isinstance(v, Atom):
        return "the atom %s" % v
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, list):
        s = "[%s]" % ", ".join(show(x) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    if isinstance(v, Opaque):
        return v.what
    return str(v)


# ------------------------------------------------------------------ types of the specifications
# A type is (what, ...): ("int", lo, hi) | ("float",) | ("number",) | ("bool",) |
# ("text", "binary" or "chars", nonempty) | ("list", type, nonempty); None if no values are made for it.

COMMON = {"integer": ("int", None, None), "non_neg_integer": ("int", 0, None), "pos_integer": ("int", 1, None),
          "neg_integer": ("int", None, -1), "byte": ("int", 0, 255), "char": ("int", 0, 0x10ffff), "arity": ("int", 0, 255),
          "float": ("float",), "number": ("number",), "boolean": ("bool",), "binary": ("text", "binary", False)}
WORDS_OF = {
    "erlang": dict(COMMON, string=("text", "chars", False), nonempty_string=("text", "chars", True)),
    "elixir": dict(COMMON, charlist=("text", "chars", False), nonempty_charlist=("text", "chars", True),
                   **{"String.t": ("text", "binary", False)}),
}


def closing(s, at):
    """The index of the bracket that closes the one at `at`, or None."""
    depth = 0
    for k in range(at, len(s)):
        if s[k] in "([{":
            depth += 1
        elif s[k] in ")]}":
            depth -= 1
            if depth == 0:
                return k
    return None


def split_top(s, sep):
    """`s` split at `sep` outside brackets (`<<` and `>>` are brackets too)."""
    out, depth, start, k = [], 0, 0, 0
    while k < len(s):
        if s.startswith("<<", k) or s.startswith(">>", k):
            depth += 1 if s[k] == "<" else -1
            k += 2
            continue
        if s[k] in "([{":
            depth += 1
        elif s[k] in ")]}":
            depth -= 1
        elif depth == 0 and s.startswith(sep, k):
            out.append(s[start:k])
            k += len(sep)
            start = k
            continue
        k += 1
    return out + [s[start:]]


def parse_type(t, lang):
    t = re.sub(r"^\s*[A-Za-z_]\w*\s*::(?!:)", "", t or "").strip()
    while t.startswith("(") and closing(t, 0) == len(t) - 1:
        t = t[1:-1].strip()
    word = re.sub(r"\s*\(\s*\)$", "", t)
    if word in WORDS_OF[lang]:
        return WORDS_OF[lang][word]
    m = re.match(r"^(-?\d+)\s*\.\.\s*(-?\d+)$", t)
    if m:
        lo, hi = int(m.group(1)), int(m.group(2))
        return ("int", lo, hi) if lo <= hi else None
    inner, some = None, False
    if t.startswith("[") and closing(t, 0) == len(t) - 1:
        parts = [p.strip() for p in split_top(t[1:-1], ",")]
        if len(parts) == 1 or len(parts) == 2 and parts[1] == "...":
            inner, some = parts[0], len(parts) == 2
    m = re.match(r"^(nonempty_)?list\s*\(", t)
    if m and closing(t, m.end() - 1) == len(t) - 1:
        inner, some = t[m.end():-1], bool(m.group(1))
    if not inner:
        return None
    inner = parse_type(inner, lang)
    return ("list", inner, some) if inner else None


def kind_of(tree):
    if tree is None:
        return None
    if tree[0] == "list":
        inner = kind_of(tree[1])
        return "list:" + inner if inner else None
    return {"int": "int", "float": "float", "number": "float", "bool": "bool", "text": "str"}[tree[0]]


def fits(v, tree):
    """Whether a value has a type. A value too large to be handed over is not judged."""
    if isinstance(v, Opaque):
        return v.big
    what = tree[0]
    if what == "int":
        return type(v) is int and (tree[1] is None or v >= tree[1]) and (tree[2] is None or v <= tree[2])
    if what == "float":
        return type(v) is float
    if what == "number":
        return type(v) in (int, float)
    if what == "bool":
        return isinstance(v, bool)
    if what == "text":
        return isinstance(v, str) and not isinstance(v, Atom) and (bool(v) or not tree[2])
    return isinstance(v, list) and (bool(v) or not tree[2]) and all(fits(x, tree[1]) for x in v)


def into(v, tree):
    """A generated value, with integers outside a declared range moved into it."""
    if tree[0] == "int":
        lo, hi = tree[1], tree[2]
        if lo is not None and v < lo:
            v = lo + (lo - v if hi is None else (lo - v) % (hi - lo + 1))
        elif hi is not None and v > hi:
            v = hi - (v - hi if lo is None else (v - hi) % (hi - lo + 1))
        return v
    return [into(x, tree[1]) for x in v] if tree[0] == "list" else v


def as_type(v, tree):
    """What the machine returned, read as its declared type: a list of code points declared as
    text becomes a string. Everything else stays."""
    if tree is None:
        return v
    if tree[0] == "text" and tree[1] == "chars" and isinstance(v, list) and all(
            type(x) is int and 0 <= x <= 0x10ffff for x in v):
        return "".join(chr(x) for x in v)
    if tree[0] == "text" and tree[1] == "chars" and isinstance(v, str):
        return Opaque("a binary, not a list of characters")
    if tree[0] == "text" and tree[1] == "binary" and isinstance(v, list):
        return Opaque("a list, not a binary")
    if tree[0] == "list" and isinstance(v, list):
        return [as_type(x, tree[1]) for x in v]
    return v


def term(v, tree):
    """A value as a term for `dec` in RUNNER."""
    if tree[0] == "int":
        if type(v) is not int or not -DIGITS < v < DIGITS:
            raise ValueError
        return str(v)
    if tree[0] in ("float", "number"):
        if tree[0] == "number" and type(v) is int:
            return str(v)
        if type(v) not in (int, float) or not math.isfinite(v):
            raise ValueError
        return "{f,%d}" % struct.unpack(">Q", struct.pack(">d", float(v)))[0]
    if tree[0] == "bool":
        if not isinstance(v, bool):
            raise ValueError
        return "true" if v else "false"
    if tree[0] == "text":
        if not isinstance(v, str) or any(0xd800 <= ord(c) < 0xe000 for c in v):
            raise ValueError
        return "{%s,[%s]}" % ("b" if tree[1] == "binary" else "l", ",".join(str(ord(c)) for c in v))
    if not isinstance(v, list):
        raise ValueError
    return "{l,[%s]}" % ",".join(term(x, tree[1]) for x in v)


# ------------------------------------------------------------------ the run step (a script)

def decode(v, lang):
    """A value printed by `enc` in RUNNER."""
    if isinstance(v, list):
        return [decode(x, lang) for x in v]
    if isinstance(v, dict):
        if "f" in v:
            return struct.unpack(">d", struct.pack(">Q", v["f"]))[0]
        if "big" in v:
            return Opaque(v["big"], True)
        text = bytes.fromhex(v.get("s") or v.get("a") or v.get("x") or "")
        if "s" in v:
            try:
                return text.decode("utf-8")
            except UnicodeDecodeError:
                return Opaque("a binary that is not UTF-8 text")
        text = text.decode("utf-8", "replace")
        if "a" in v:
            return None if text == "nil" and lang == "elixir" else Atom(text)
        return Opaque(text)
    return v


def identical(a, b):
    if isinstance(a, list) or isinstance(b, list):
        return isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and all(identical(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and (a == b if not isinstance(a, float) else repr(a) == repr(b))


def judge(row, meta, trees, types, ret):
    """("fail", clause, outcome) | ("declined", text) | ("ok", [clause j evaluated]) | ("stop", why)"""
    lang, case = meta["lang"], meta["cases"][str(row["i"])]
    if row["st"] == "stop":
        return ("stop", row["why"])
    got = [as_type(decode(v, lang), t) for v, t in zip(row["in"], types)]
    if len(row["in"]) != len(case) or not identical(got, case):
        return ("stop", "the arguments the function received are not the generated ones (case %d)" % row["i"])
    text = bytes.fromhex(row.get("msg", "")).decode("utf-8", "replace")
    if row["st"] == "declined":
        return ("declined", text)
    if row["st"] == "limit":
        return ("stop", "a call met a limit of the machine: %s" % text[:120])
    if row["st"] == "err":
        return ("fail", -1, ("raises %s" % " ".join(text.split()))[:300])
    result = as_type(decode(row["r"], lang), ret)
    if ret and not fits(result, ret):
        return ("fail", -1, "returns %s, which is not of the declared type %s" % (show(result), meta["ret"]))
    env = {"now": dict(zip(meta["params"], case)), "old": dict(zip(meta["params"], case)), "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(False)
            continue
        if not value:
            return ("fail", j, show(result))
        seen.append(True)
    return ("ok", seen)


def run(path, erl, libs):
    """Runs the calls, evaluates the ensures clauses, prints the one JSON line."""
    def stop(why):
        sys.stderr.write("not tested: %s\n" % " ".join(str(why).split()))
        return 3
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work, lang = os.path.dirname(os.path.abspath(path)), meta["lang"]
    for name, text in (("source." + ("erl" if lang == "erlang" else "ex"), meta["source"]), ("ap_run.erl", RUNNER),
                       ("ap_job.term", meta["job"])):
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(text)
    start = ('{ok,M,B}=compile:file("ap_run",[binary]),{module,M}=code:load_binary(M,"ap_run",B),M:main().')
    try:
        r = subprocess.run([erl, "-noinput", "-boot", "no_dot_erlang", "+S", "2:2", "+SDcpu", "1", "+SDio", "1", "+fnu"]
                           + [x for d in libs for x in ("-pa", d)] + ["-eval", start],
                           capture_output=True, timeout=LIMIT, stdin=subprocess.DEVNULL, cwd=work)
    except subprocess.TimeoutExpired:
        return stop("the calls did not finish in %d seconds" % LIMIT)
    told = os.path.join(work, "ap_stop.txt")
    if os.path.exists(told):
        with open(told, encoding="utf-8", errors="replace") as fh:
            return stop(fh.read())
    if r.returncode != 0:
        rows = (r.stdout + r.stderr).decode("utf-8", "replace").strip().split("\n")
        return stop("the test program failed: %s" % rows[0][:200])
    with open(os.path.join(work, "ap_out.jsonl"), encoding="utf-8") as fh:
        rows = [json.loads(line) for line in fh if line.strip()]
    if not rows or "end" not in rows[-1]:
        return stop("the test program ended early")
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    types, ret = [parse_type(t, lang) for t in meta["types"]], parse_type(meta["ret"], lang)
    ran, declined, last, held = 0, 0, "", [0] * len(trees)
    for row in rows[:-1]:
        got = judge(row, meta, trees, types, ret)
        if got[0] == "stop":
            return stop(got[1])
        if got[0] == "declined":
            declined, last = declined + 1, got[1]
            continue
        ran += 1
        if got[0] == "fail":
            print(json.dumps({"ran": ran, "failure": {"case": row["i"], "clause": got[1], "outcome": got[2]}, "held": held}))
            return 0
        for j, ok in enumerate(got[1]):
            held[j] += 1 if ok else 0
    if ran == 0 and declined:
        return stop("the function declined (%s) every input that satisfies the requires clauses" % last[:80])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


RUNNER = r"""
-module(ap_run).
-export([main/0]).
-define(HEAP, 33554432).     % words: 256 MB
-define(CALL_MS, 5000).

main() ->
    {ok, [Job]} = file:consult("ap_job.term"),
    #{lang := Lang, function := F, arity := A, line := Line, wanted := Wanted, cases := Cases} = Job,
    {Mod, Own, Forms} = load(Lang, maps:get(module, Job)),
    case [L || {function, An, F1, A1, _} <- Forms, F1 =:= F, A1 =:= A, L <- [erl_anno:line(An)]] of
        [Line] -> ok;
        _ -> stop("the compiler does not see the function ~ts/~b at line ~b", [F, A, Line])
    end,
    erlang:function_exported(Mod, F, A) orelse stop("the function is not public", []),
    Raises = case Lang of erlang -> raises(Forms); elixir -> [] end,
    Null = spawn(fun null/0),
    {ok, Out} = file:open("ap_out.jsonl", [write, raw, binary]),
    calls(Cases, Wanted, {Lang, Mod, F, Own, Raises, Null}, Out),
    ok = file:write(Out, "{\"end\":1}\n"),
    ok = file:close(Out),
    erlang:halt(0).

stop(Format, Args) ->
    Text = [case C of $\n -> $\s; _ -> C end || C <- lists:flatten(io_lib:format(Format, Args))],
    file:write_file("ap_stop.txt", unicode:characters_to_binary(Text)),
    erlang:halt(3).

outside(What) -> stop("not run on generated inputs: the file uses ~ts", [What]).

%% ---------------------------------------------------------------- loading the file

load(erlang, _) ->
    case compile:file("source.erl", [binary, debug_info, return_errors]) of
        {ok, Mod, Beam} ->
            fresh(Mod),
            put(own, [Mod]),
            Forms = inspect(Beam, erlang),
            {module, Mod} = code:load_binary(Mod, "source.erl", Beam),
            {Mod, [Mod], Forms};
        {error, [{_, [{Where, M, D} | _]} | _], _} ->
            stop("the file does not compile: ~ts (at ~0tp)", [M:format_error(D), Where]);
        _ -> stop("the file does not compile", [])
    end;
load(elixir, Wanted) ->
    {ok, _} = application:ensure_all_started(elixir),
    {ok, Text} = file:read_file("source.ex"),
    case 'Elixir.Code':string_to_quoted(Text, [{emit_warnings, false}]) of
        {ok, Tree} -> top(Tree);
        {error, _} -> stop("the file does not parse", [])
    end,
    Mods = try 'Elixir.Code':compile_string(Text, <<"source.ex">>)
           catch C:R:S -> stop("the file does not compile: ~ts", ['Elixir.Exception':format_banner(C, R, S)]) end,
    put(own, [M || {M, _} <- Mods]),
    All = [{M, inspect(B, elixir)} || {M, B} <- Mods],
    Mod = list_to_atom("Elixir." ++ Wanted),
    case lists:keyfind(Mod, 1, All) of
        {_, Forms} -> {Mod, [M || {M, _} <- All], Forms};
        false -> stop("the module ~ts was not found", [Wanted])
    end.

fresh(Mod) ->
    exists(Mod) andalso stop("the module name ~ts is that of a library module", [Mod]).

exists(Mod) -> code:is_loaded(Mod) =/= false orelse code:which(Mod) =/= non_existing.

%% ---------------------------------------------------------------- Elixir source, before it is compiled
%% The body of a module runs while it is compiled, so the syntax tree is examined first.

top({'__block__', _, Xs}) -> lists:foreach(fun top1/1, Xs);
top(X) -> top1(X).

top1({defmodule, _, [{'__aliases__', _, _}, [{do, Body}]]} = T) ->
    modules(T), tree(Body);
top1({defmodule, _, _}) -> stop("a module whose name is computed", []);
top1(_) -> stop("not run on generated inputs: the file has code outside a module", []).

modules({defmodule, _, [{'__aliases__', _, Parts} | Rest]}) ->
    fresh(join(Parts)), modules(Rest);
modules({defmodule, _, _}) -> stop("a module whose name is computed", []);
modules(T) when is_tuple(T) -> modules(tuple_to_list(T));
modules([H | T]) -> modules(H), modules(T);
modules(_) -> ok.

join(['Elixir' | Parts]) when Parts =/= [] -> join(Parts);
join(Parts) ->
    lists:all(fun is_atom/1, Parts) orelse stop("a module whose name is computed", []),
    list_to_atom(lists:flatten(lists:join(".", ["Elixir" | [atom_to_list(P) || P <- Parts]]))).

tree({'__aliases__', _, Parts}) ->
    Mod = join(Parts),
    case exists(Mod) andalso not allowed_module(Mod) andalso not exception(Mod) of
        true -> outside(plain(Mod));
        false -> ok
    end;
tree({'@', _, [{Name, _, _}]} = T) ->
    lists:member(Name, [on_load, before_compile, after_compile, after_verify, on_definition, external_resource, compile])
        andalso outside([$@, atom_to_list(Name)]),
    {'@', _, [{_, _, Args}]} = T,
    lists:member(Name, [spec, type, typep, opaque, callback, macrocallback]) orelse tree(Args);
tree({{'.', _, [Left, Name]}, Meta, Args}) when is_atom(Name), is_list(Args) ->
    N = length(Args),
    case Left of
        erlang when Name =:= error; Name =:= raise -> stop("not run on generated inputs: the file uses :erlang.~ts (write raise)", [Name]);
        M when is_atom(M) -> allowed(M, Name, N, true) orelse outside(call_text(M, Name, N));
        {'__aliases__', _, Parts} ->
            Mod = join(Parts),
            tree(Left),
            allowed_module(Mod) andalso not allowed(Mod, Name, N, true) andalso outside(call_text(Mod, Name, N));
        {'__MODULE__', _, _} -> ok;
        _ ->
            N =:= 0 andalso lists:keymember(no_parens, 1, Meta) orelse outside("a call to a module that is known only when it runs"),
            field(Name),
            tree(Left)
    end,
    tree(Args);
tree({'&', _, [{'/', _, [{{'.', _, [_, _]} = F, Meta, []}, A]}]}) when is_integer(A), A >= 0, A < 256 ->
    tree({F, Meta, lists:duplicate(A, 0)});
tree({'|>', _, [Left, {F, Meta, Args}]}) when is_list(Args) ->
    tree(Left), tree({F, Meta, [0 | Args]});
tree({'&', _, [{'/', _, [{Name, _, Ctx}, _]}]} = T) when is_atom(Name), is_atom(Ctx) ->
    lists:member(Name, banned()) andalso outside(atom_to_list(Name)),
    {'&', _, _} = T, ok;
tree({Name, _, Args}) when is_atom(Name), is_list(Args) ->
    lists:member(Name, banned()) andalso outside(atom_to_list(Name)),
    tree(Args);
tree(T) when is_tuple(T) -> tree(tuple_to_list(T));
tree([H | T]) -> tree(H), tree(T);
tree(_) -> ok.

banned() ->
    [spawn, spawn_link, spawn_monitor, send, self, make_ref, node, apply, 'receive', quote, unquote, unquote_splicing,
     defmacro, defmacrop, defguard, defguardp, defimpl, defprotocol, defdelegate, defoverridable, reraise, use, binding, 'var!', 'alias!', dbg].

plain(Mod) ->
    case atom_to_list(Mod) of "Elixir." ++ Name -> Name; Name -> Name end.

%% `x.name` on an atom calls the function name/0 of that module
field(Name) ->
    lists:any(fun(M) -> erlang:function_exported(M, Name, 0) end, [erlang, os, init, code, file, erl_eval, user, net_kernel])
        andalso outside(["a field or call named ", atom_to_list(Name)]).

%% ---------------------------------------------------------------- compiled code: only calls known to stay inside

inspect(Beam, Lang) ->
    {ok, {_, [{abstract_code, {_, Forms}}, {imports, Imports}]}} = beam_lib:chunks(Beam, [abstract_code, imports]),
    [static(M, F, A, Lang =:= elixir) || {M, F, A} <- Imports],
    Local = [{F, A} || {function, _, F, A, _} <- Forms] ++ [I || {attribute, _, import, {_, Is}} <- Forms, I <- Is],
    [forms(X, Local, Lang) || X <- Forms, kept(X)],
    Forms.

kept({attribute, _, Name, _}) when Name =:= on_load; Name =:= nifs -> outside(atom_to_list(Name));
kept({attribute, _, Name, _}) -> Name =:= record;
kept(_) -> true.

forms({call, _, {remote, _, {atom, _, elixir_erl_pass}, _}, [X, {atom, _, Field}]}, L, G) -> field(Field), forms(X, L, G);
forms({call, _, {remote, _, {atom, _, M}, {atom, _, F}}, As}, L, G) -> static(M, F, length(As), G =:= elixir), forms(As, L, G);
forms({call, _, {remote, _, _, _}, _}, _, _) -> outside("a call to a module that is known only when it runs");
forms({call, _, {atom, _, F}, As}, L, G) ->        % a built-in, called without `erlang:`; apply(M, F, []) is one
    lists:member({F, length(As)}, L) orelse static(erlang, F, length(As), G =:= elixir),
    forms(As, L, G);
forms({'fun', _, {function, {atom, _, M}, {atom, _, F}, {integer, _, N}}}, _, G) -> static(M, F, N, G =:= elixir);
forms({'fun', _, {function, _, _, _}}, _, _) -> outside("a fun of a module that is known only when it runs");
forms({'fun', _, {function, F, N}}, L, G) -> lists:member({F, N}, L) orelse static(erlang, F, N, G =:= elixir);
forms({'receive', _, _}, _, _) -> outside("receive");
forms({'receive', _, _, _, _}, _, _) -> outside("receive");
forms({op, _, '!', _, _}, _, _) -> outside("! (send)");
forms(T, L, G) when is_tuple(T) -> forms(tuple_to_list(T), L, G);
forms([H | T], L, G) -> forms(H, L, G), forms(T, L, G);
forms(_, _, _) -> ok.

static(M, F, A, Elixir) ->
    case lists:member(M, get(own)) of
        true -> ok;
        false ->
            exists(M) orelse stop("the file calls ~ts, a module that is not in the file", [plain(M)]),
            allowed(M, F, A, Elixir) orelse outside(call_text(M, F, A)),
            code:ensure_loaded(M),
            M =:= erlang orelse erlang:function_exported(M, F, A) orelse
                stop("the file calls ~ts, which this version of the language does not have", [call_text(M, F, A)])
    end.

call_text(M, F, A) ->
    case atom_to_list(M) of
        "Elixir." ++ Name -> io_lib:format("~ts.~ts/~b", [Name, F, A]);
        Name -> io_lib:format("~ts:~ts/~b", [Name, F, A])
    end.

allowed(erlang, F, A, Elixir) -> bif(F, A) orelse Elixir andalso F =:= raise;
allowed(io, F, A, _) -> F =:= format andalso (A =:= 1 orelse A =:= 2);
allowed(io_lib, F, _, _) -> lists:member(F, [format, fwrite, write, print, char_list, printable_list, printable_unicode_list]);
allowed('Elixir.IO', F, A, _) -> lists:member({F, A}, [{puts, 1}, {write, 1}, {inspect, 1}, {inspect, 2}]);
allowed('Elixir.Enum', F, _, _) -> not lists:member(F, [random, shuffle, take_random]);
allowed('Elixir.Stream', F, _, _) -> not lists:member(F, [interval, timer]);
allowed('Elixir.Kernel', F, A, _) ->
    not lists:member(F, [spawn, spawn_link, spawn_monitor, send, self, make_ref, node]) andalso {F, A} =/= {apply, 3};
allowed(elixir_erl_pass, no_parens_remote, 2, _) -> true;       % its field name is checked in `forms`
allowed(M, _, _, _) -> allowed_module(M) orelse exception(M).

allowed_module(M) ->
    lists:member(M, [lists, maps, math, string, binary, sets, ordsets, orddict, dict, gb_sets, gb_trees, queue, array, proplists,
                     unicode, re, base64,
                     'Elixir.Enum', 'Elixir.Stream', 'Elixir.String', 'Elixir.String.Chars', 'Elixir.List', 'Elixir.List.Chars',
                     'Elixir.Map', 'Elixir.MapSet', 'Elixir.Keyword', 'Elixir.Tuple', 'Elixir.Integer', 'Elixir.Float',
                     'Elixir.Range', 'Elixir.Bitwise', 'Elixir.Access', 'Elixir.Regex', 'Elixir.Inspect', 'Elixir.IO',
                     'Elixir.Kernel', 'Elixir.Kernel.Utils', 'Elixir.Exception', 'Elixir.Enumerable', 'Elixir.Collectable',
                     'Elixir.Base']).

exception(M) ->
    code:ensure_loaded(M) =:= {module, M} andalso erlang:function_exported(M, exception, 1)
        andalso erlang:function_exported(M, '__struct__', 0).

bif(get_module_info, _) -> true;
bif(record_info, 2) -> true;
bif(apply, 2) -> true;
bif(exit, 1) -> true;
bif(F, _) ->
    lists:member(F, ['+', '-', '*', '/', 'div', 'rem', 'band', 'bor', 'bxor', 'bnot', 'bsl', 'bsr', 'and', 'or', 'xor', 'not',
        '==', '/=', '=:=', '=/=', '<', '=<', '>', '>=', '++', '--', abs, append, atom_to_binary, atom_to_list, binary_part,
        binary_to_atom, binary_to_existing_atom, binary_to_float, binary_to_integer, binary_to_list, bit_size,
        bitstring_to_list, byte_size, ceil, floor, round, trunc, element, setelement, append_element, make_tuple,
        delete_element, insert_element, error, throw, float, float_to_binary, float_to_list, hd, tl, integer_to_binary,
        integer_to_list, iolist_size, iolist_to_binary, is_atom, is_binary, is_bitstring, is_boolean, is_float, is_function,
        is_integer, is_list, is_map, is_map_key, is_number, is_pid, is_port, is_record, is_reference, is_tuple, length,
        list_to_atom, list_to_binary, list_to_bitstring, list_to_existing_atom, list_to_float, list_to_integer,
        list_to_tuple, map_get, map_size, max, min, size, split_binary, tuple_size, tuple_to_list, crc32, adler32, md5]).

%% ---------------------------------------------------------------- the calls

calls([], _, _, _) -> ok;
calls(_, 0, _, _) -> ok;
calls([{I, Case} | Rest], Left, Env, Out) ->
    {Lang, M, F, Own, Raises, Null} = Env,
    Args = [dec(X) || X <- Case],
    Self = self(),
    {Pid, Mon} = spawn_opt(fun() ->
            group_leader(Null, self()),
            Row = try apply(M, F, Args) of
                      R -> [<<",\"st\":\"ok\",\"r\":">>, enc(R, 0)]
                  catch
                      C:E:S -> [<<",\"st\":\"">>, verdict(Lang, C, E, S, Own, Raises), <<"\",\"msg\":\"">>,
                                hex(message(Lang, C, E, S)), $"]
                  end,
            Self ! {row, self(), iolist_to_binary(Row)}
        end, [monitor, {max_heap_size, #{size => ?HEAP, kill => true, error_logger => false, include_shared_binaries => true}}]),
    Row = receive
        {row, Pid, B} -> erlang:demonitor(Mon, [flush]), B;
        {'DOWN', Mon, process, Pid, killed} ->
            <<",\"st\":\"stop\",\"why\":\"a call needed more than 256 MB of memory (endless recursion does)\"">>;
        {'DOWN', Mon, process, Pid, _} -> <<",\"st\":\"stop\",\"why\":\"a call ended in a way that could not be read\"">>
    after ?CALL_MS ->
        exit(Pid, kill),
        <<",\"st\":\"stop\",\"why\":\"a call did not finish in 5 seconds\"">>
    end,
    ok = file:write(Out, [<<"{\"i\":">>, integer_to_list(I), <<",\"in\":">>, enc(Args, 0), Row, <<"}\n">>]),
    case Row of
        <<",\"st\":\"ok\"", _/binary>> -> calls(Rest, Left - 1, Env, Out);
        <<",\"st\":\"declined\"", _/binary>> -> calls(Rest, Left, Env, Out);
        _ -> ok
    end.

%% Is it the function's own decision (`declined`), a failure (`err`) or a limit of the machine?
verdict(_, throw, _, _, _, _) -> "declined";
verdict(_, exit, _, _, _, _) -> "declined";
verdict(_, error, system_limit, _, _, _) -> "limit";
verdict(Lang, error, E, [{M, _, _, Loc} | _], Own, Raises) ->
    case lists:member(M, Own) of
        false -> "err";                 % raised by a built-in or library function
        true when Lang =:= elixir ->    % `raise` in the file gives an exception struct; the runtime gives a plain term
            case E of #{'__exception__' := true} -> "declined"; _ -> "err" end;
        true ->
            Line = proplists:get_value(line, Loc, 0),
            Here = [P || {L, P} <- Raises, L =:= Line],
            case lists:any(fun(P) -> fits(P, E) end, Here) of
                true -> "declined";
                false -> case runtime(E) of true -> "err"; false -> "declined" end
            end
    end;
verdict(_, _, _, _, _, _) -> "declined".

%% the reasons the emulator itself raises in the code of a function
runtime(E) when is_atom(E) -> lists:member(E, [badarg, badarith, function_clause, if_clause, undef]);
runtime(E) when is_tuple(E), tuple_size(E) > 0 ->
    lists:member(element(1, E), [badmatch, case_clause, else_clause, try_clause, badfun, badarity, badkey, badmap, badrecord,
                                 bad_generator, bad_filter, bad_generators]);
runtime(_) -> false.

%% the calls of error/1,2,3 written in an Erlang file: {line, the reason as written}
raises({call, An, {atom, _, error}, [R | _]} = T) -> [{erl_anno:line(An), R} | raises(tuple_to_list(T))];
raises({call, An, {remote, _, {atom, _, erlang}, {atom, _, error}}, [R | _]} = T) -> [{erl_anno:line(An), R} | raises(tuple_to_list(T))];
raises(T) when is_tuple(T) -> raises(tuple_to_list(T));
raises([H | T]) -> raises(H) ++ raises(T);
raises(_) -> [].

fits({atom, _, A}, E) -> A =:= E;
fits({tuple, _, [{atom, _, Tag} | Rest]}, E) -> is_tuple(E) andalso tuple_size(E) =:= length(Rest) + 1 andalso element(1, E) =:= Tag;
fits(_, _) -> true.

message(elixir, C, E, S) ->
    case unicode:characters_to_binary('Elixir.Exception':format_banner(C, E, S)) of
        <<"** ", Text/binary>> -> cut(Text);
        Text -> cut(Text)
    end;
message(erlang, C, E, S) ->
    Where = case S of
        [{M, F, A, Loc} | _] when is_integer(A) -> io_lib:format(" in ~ts:~ts/~b~ts", [M, F, A, at(Loc)]);
        [{M, F, As, Loc} | _] -> io_lib:format(" in ~ts:~0tp(~ts)~ts", [M, F, lists:join(", ", [io_lib:format("~0tp", [X], [{chars_limit, 60}]) || X <- As]), at(Loc)]);
        _ -> ""
    end,
    cut(unicode:characters_to_binary([atom_to_list(C), $\s, io_lib:format("~0tp", [E], [{chars_limit, 150}]), Where])).

at(Loc) -> case proplists:get_value(line, Loc) of undefined -> ""; L -> [" at line ", integer_to_list(L)] end.

cut(B) when byte_size(B) > 1000 -> binary:part(B, 0, 1000);
cut(B) -> B.

%% ---------------------------------------------------------------- values

dec({f, Bits}) -> <<X:64/float>> = <<Bits:64>>, X;
dec({b, Codes}) -> unicode:characters_to_binary(Codes);
dec({l, Xs}) -> [dec(X) || X <- Xs];
dec(X) when is_integer(X); is_boolean(X) -> X.

enc(X, _) when is_integer(X), X < 1 bsl 12000, X > -(1 bsl 12000) -> integer_to_binary(X);
enc(X, _) when is_integer(X) -> big("an integer of more than 3600 digits");
enc(X, _) when is_float(X) -> <<Bits:64>> = <<X:64/float>>, [<<"{\"f\":">>, integer_to_binary(Bits), $}];
enc(true, _) -> <<"true">>;
enc(false, _) -> <<"false">>;
enc(X, _) when is_atom(X) -> [<<"{\"a\":\"">>, hex(atom_to_binary(X)), <<"\"}">>];
enc(X, _) when is_binary(X), byte_size(X) =< 20000 -> [<<"{\"s\":\"">>, hex(X), <<"\"}">>];
enc(X, _) when is_binary(X) -> big("a string of more than 20000 bytes");
enc(_, D) when D > 6 -> big("a value nested too deeply");
enc([], _) -> <<"[]">>;
enc(X, D) when is_list(X) ->
    case size_of(X, 0) of
        improper -> other(X);
        many -> big("a list of more than 10000 elements");
        _ -> [$[, lists:join($,, [enc(E, D + 1) || E <- X]), $]]
    end;
enc(X, _) -> other(X).

size_of([], N) -> N;
size_of(_, N) when N >= 10000 -> many;
size_of([_ | T], N) -> size_of(T, N + 1);
size_of(_, _) -> improper.

big(Text) -> [<<"{\"big\":\"">>, Text, <<"\"}">>].
other(X) -> [<<"{\"x\":\"">>, hex(unicode:characters_to_binary(io_lib:format("~0tp", [X], [{chars_limit, 200}]))), <<"\"}">>].

hex(B) -> binary:encode_hex(B).

%% an output device that writes nothing and has no input
null() ->
    receive
        {io_request, From, Ref, Request} -> From ! {io_reply, Ref, reply(Request)}, null();
        _ -> null()
    end.

reply({put_chars, _, Chars}) when is_list(Chars); is_binary(Chars) -> ok;
reply({put_chars, _, io_lib, F, As}) -> try unicode:characters_to_binary(apply(io_lib, F, As)) of _ -> ok catch _:_ -> {error, F} end;
reply({requests, _}) -> ok;
reply(getopts) -> [{encoding, unicode}];
reply({setopts, _}) -> ok;
reply(_) -> {error, enotsup}.
"""


if __name__ == "__main__":
    sys.exit(run(sys.argv[1], sys.argv[2], sys.argv[3:]))


# ------------------------------------------------------------------ the plug-in

from ..langtest import Language, Unreadable      # noqa: E402

IDENT = re.compile(r"^[A-Za-z_]\w*$")
CALLS = {"len": 1, "old": 1, "implies": 2, "abs": 1, "tdiv": 2, "rem": 2}
CONTRACT = re.compile(r"^\s*[%#]+\s*(?:anyproof\s*:?\s*)?(?:requires|ensures|raises\s+\S+)\s*:")


def check(n, params, bound=()):
    """Raises Unreadable unless `evaluate` knows every form in the tree."""
    go = lambda x, b=bound: check(x, params, b)
    if isinstance(n, ast.Constant):
        if type(n.value) not in (bool, int, str, float) or type(n.value) is float and not math.isfinite(n.value):
            raise Unreadable("a constant of another kind")
    elif isinstance(n, ast.Name):
        if n.id not in bound and n.id != "result" and n.id not in params:
            raise Unreadable("the name %s" % n.id)
    elif isinstance(n, ast.BoolOp):
        [go(v) for v in n.values]
    elif isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.Not, ast.USub)):
        go(n.operand)
    elif isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
        go(n.left), go(n.right)
    elif isinstance(n, ast.Compare):
        if any(type(op) not in (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE) for op in n.ops):
            raise Unreadable("a comparison of another kind")
        [go(x) for x in [n.left] + n.comparators]
    elif isinstance(n, ast.Subscript):
        if isinstance(n.slice, ast.Slice):
            raise Unreadable("a slice")
        go(n.value), go(n.slice)
    elif isinstance(n, ast.IfExp):
        go(n.test), go(n.body), go(n.orelse)
    elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
        f, a = n.func.id, n.args
        if f in CALLS and len(a) == CALLS[f] or f in ("min", "max") and a:
            [go(x) for x in a]
        elif f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
            go(a[1]), go(a[2]), check(a[3], params, bound + (a[0].id,))
        elif f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
            g = a[0].generators[0]
            if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                if len(g.iter.args) not in (1, 2) or g.iter.keywords:
                    raise Unreadable("a range with a step")
                [go(x) for x in g.iter.args]
            else:
                go(g.iter)
            check(a[0].elt, params, bound + (g.target.id,))
        else:
            raise Unreadable("the call %s" % f)
    else:
        raise Unreadable("the form %s" % type(n).__name__)

class Beam(Language):
    """What Erlang and Elixir share: everything but the reading of the source."""
    needs = ("erl",)
    file = "unit.json"
    int_range = (-(2 ** 31), 2 ** 31 - 1)       # of the generated values; integers have no limit here

    def kind(self, type_text):
        return kind_of(parse_type(type_text, self.name))

    def expr(self, n, params, bound=(), old=False):
        """A clause is not printed in the language. It is checked to be one `evaluate` knows and
        handed on as text; `run` evaluates it exactly."""
        check(n, params, tuple(bound))
        return ast.unparse(n)

    @staticmethod
    def names(heads, spec_names, arity):
        """The parameter names. `heads` has a list of variables (or None) for every clause."""
        out = []
        for i in range(arity):
            seen = {h[i] for h in heads if h[i]}
            name = seen.pop() if len(seen) == 1 else spec_names[i] if spec_names else None
            if not name or name in out or name in ("True", "False", "None"):
                name = "arg%d" % (i + 1)
            while name in out:
                name += "_"
            out.append(name)
        return out

    def typed(self, names, types):
        """The parameters of a function that can be called, or with the reason why it cannot."""
        out = []
        for p, t in zip(names, types):
            if parse_type(t, self.name) is None:
                out.append(("%s (%s)" % (p, " ".join(t.split())[:60]), None))
            elif p in ("result", "old", "len"):
                out.append(("%s (a name the clauses use themselves)" % p, None))
            else:
                out.append((p, t))
        return out

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params, texts = [p for p, _ in fn["params"]], [t for _, t in fn["params"]]
        types = [parse_type(t, self.name) for t in texts]
        trees = [ast.parse(t, mode="eval").body for t in requires]
        if len(cases) == WANTED * 6:        # generated ones; a given case is run as it is or not at all
            for case in cases:              # in place: the core reports the inputs from this list
                case[:] = [into(v, t) for v, t in zip(case, types)]
        rows, kept = [], {}
        for i, case in enumerate(cases):
            case = [self.as_kind(v, k, t) for v, k, t in zip(case, kinds, types)]
            env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
            try:
                row = "{%d,[%s]}" % (i, ",".join(term(v, t) for v, t in zip(case, types)))
                if not all(fits(v, t) for v, t in zip(case, types)) or not all(truth(evaluate(t, env)) for t in trees):
                    continue
            except (NoValue, RecursionError, ValueError):
                continue
            rows.append(row)
            kept[str(i)] = case
            if len(rows) >= WANTED * 3:
                break
        job = "#{lang => %s, module => \"%s\", function => '%s', arity => %d, line => %d, wanted => %d, cases => [\n%s\n]}.\n" % (
            self.name, fn.get("module", ""), fn["function"], len(params), fn["starts"], WANTED, ",\n".join(rows))
        return json.dumps({"lang": self.name, "source": source, "job": job, "params": params, "types": texts,
                           "ret": fn.get("ret") or "", "ensures": list(ensures), "cases": kept})

    def as_kind(self, v, kind, tree):
        if kind == "float" and tree[0] == "float" and type(v) is int:
            return float(v)
        if kind.startswith("list:") and isinstance(v, list):
            return [self.as_kind(x, kind[5:], tree[1]) for x in v]
        return v

    def libraries(self):
        return []

    def command(self, path, work):
        from ..backends import find_tool
        return [([sys.executable, "-I", os.path.abspath(__file__), path, find_tool("erl") or "erl"] + self.libraries(), LIMIT + 10)]

    def environment(self, work):
        env = {k: v for k, v in Language.environment(self, work).items()
               if not k.startswith(("ERL_", "ELIXIR_", "MIX_", "HEX_"))}      # ERL_FLAGS would change the run
        env.update({"HOME": work, "TMPDIR": work, "MIX_HOME": work, "HEX_HOME": work, "ERL_CRASH_DUMP": os.devnull,
                    "ERL_CRASH_DUMP_BYTES": "0", "LC_ALL": "C.UTF-8"})
        return env


def blank(s):
    return re.sub(r"[^\n]", " ", s)


def between(text, a, b):
    """Whether only comments and empty lines stand between two places."""
    return all(not row.strip() or row.lstrip().startswith(("%", "#")) for row in text[a:b].split("\n"))


def contract_line(text, spec_at, spec_end, def_at):
    """The line the contract is read above: that of the specification, or of the function when the
    contract stands between the two. None if there are contract lines in both places."""
    lines = text.split("\n")
    s, e, d = (text.count("\n", 0, x) for x in (spec_at, spec_end, def_at))
    inside = any(CONTRACT.match(x) for x in lines[e + 1:d])
    above, i = False, s - 1
    while i >= 0 and re.match(r"^\s*[%#@]", lines[i]):
        above = above or bool(CONTRACT.match(lines[i]))
        i -= 1
    return None if inside and above else (d if inside else s) + 1


class Erlang(Beam):
    name = "erlang"
    suffixes = (".erl",)
    refuse = (
        r"^[ \t]*-[ \t]*(?:include|include_lib|define|undef|ifdef|ifndef|if|on_load|nifs)\b", r"\bparse_transform\b",
        r"\b(?:file|filelib|os|net|net_kernel|gen_tcp|gen_udp|ssl|httpc|inet|socket|rand|random|crypto|ets|dets|mnesia|"
        r"persistent_term|counters|atomics|timer|gen_server|supervisor|erl_eval|erl_ddll|rpc|erpc|code|init|sys|application|"
        r"proc_lib):[a-z]\w*[ \t]*[(/]",         # as code: `% exit code: none` is prose
        r"\bio:(?!format\b)[a-z]\w*[ \t]*[(/]",
        r"\b(?:spawn|spawn_link|spawn_monitor|spawn_opt|spawn_request|open_port|load_nif|halt|erase)\s*\(", r"\breceive\b",
    )

    @staticmethod
    def mask(text):
        """The text with comments, strings, quoted atoms and characters made blank, same length."""
        out = []
        at = 0
        token = re.compile(
            r"%[^\n]*|\$\\?(?s:.)|(\"{3,})[ \t]*\n(?s:.*?)\n[ \t]*\1|\"(?:[^\"\\]|\\(?s:.))*\"|'(?:[^'\\]|\\(?s:.))*'")
        for m in token.finditer(text):
            s = m.group(0)
            out += [text[at:m.start()], blank(s) if s[0] == "%" else s[0] + blank(s[1:-1]) + s[0] if s[0] in "\"'" else "0" + blank(s[1:])]
            at = m.end()
        return "".join(out) + text[at:]

    @staticmethod
    def variable(pattern):
        sides = [x.strip() for x in split_top(pattern, "=")]
        names = [x for x in sides if re.match(r"^[A-Z]\w*$", x)]
        return names[0] if len(names) == 1 else None

    def functions(self, text):
        code = self.mask(text)
        forms, at = [], 0
        for m in re.finditer(r"\.(?=\s|$)", code):
            start = at + len(code[at:m.start()]) - len(code[at:m.start()].lstrip())
            if start < m.start():
                forms.append((start, code[start:m.start()]))
            at = m.end()
        exported, everything, specs, twice, found, own = set(), False, {}, set(), [], set()
        for start, body in forms:
            m = re.match(r"-\s*([a-z]\w*)\s*", body)
            if m and m.group(1) == "export":
                exported |= {(f, int(n)) for f, n in re.findall(r"([a-z]\w*)\s*/\s*(\d+)", body)}
            elif m and m.group(1) == "compile" and re.search(r"\bexport_all\b", body):
                everything = True
            elif m and m.group(1) in ("type", "opaque", "nominal"):
                own |= set(re.findall(r"^\(?\s*([a-z]\w*)", body[m.end():]))
            elif m and m.group(1) == "spec":
                s = self.specification(body[m.end():])
                if s:
                    key = (s["name"], len(s["types"]))
                    if key in specs:
                        twice.add(key)
                    specs[key] = dict(s, at=start, end=start + len(body))
            elif not m:
                m = re.match(r"([a-z]\w*)\s*\(", body)
                if not m:
                    continue
                name, heads = m.group(1), []
                for h in re.finditer(r"(?:^|;)\s*%s\s*(\()" % re.escape(name), body):
                    end = closing(body, h.start(1))
                    if end is not None and re.match(r"\s*(?:->|when\b)", body[end + 1:]):
                        inner = body[h.end():end]
                        heads.append([self.variable(p) for p in split_top(inner, ",")] if inner.strip() else [])
                if heads and all(len(h) == len(heads[0]) for h in heads):
                    found.append((start, name, heads))
        public = lambda f, n: everything or (f, n) in exported
        count = {}
        for _, name, heads in found:
            count.setdefault(name, []).append(len(heads[0]))
        out = []
        for start, name, heads in found:
            arity = len(heads[0])
            shown = name
            if len(count[name]) > 1 and not (public(name, arity) and sum(public(name, n) for n in count[name]) == 1):
                shown = "%s/%d" % (name, arity)
            spec, why, line = specs.get((name, arity)), None, text.count("\n", 0, start) + 1
            starts = line
            if spec and between(text, spec["end"] + 1, start):
                line = contract_line(text, spec["at"], spec["end"], start)
                if line is None:
                    line, why = starts, "its parameters: contract lines stand both above and below the -spec; put them in one place"
            if not public(name, arity):
                why = "its parameters: the function is not exported"
            elif not spec:
                why = "its parameters: the function has no type specification (write `-spec %s(%s) -> integer().` directly above it)" % (
                    name, ", ".join(["integer()"] * arity))
            elif spec["why"] or (name, arity) in twice:
                why = "its parameters: %s" % (spec["why"] or "the function has two specifications")
            types = spec["types"] if spec else []
            shadowed = [t for t in types + ([spec["ret"]] if spec else []) if own & set(re.findall(r"[a-z]\w*", t)) & set(WORDS_OF["erlang"])]
            if not why and shadowed:
                why = "its parameters: the file defines its own type with the name of a built-in type"
            params = [(why, None)] if why else self.typed(self.names(heads, spec["names"], arity), types)
            out.append({"name": shown, "line": line, "params": params, "ret": spec["ret"] if spec else None,
                        "function": name, "starts": starts})
        return out

    @staticmethod
    def specification(body):
        """The text after `-spec`, read: {"name", "types", "names", "ret", "why"}."""
        m = re.match(r"(?:[a-z]\w*\s*:\s*)?([a-z]\w*)\s*(\()", body)
        end = closing(body, m.start(2)) if m else None
        if end is None:
            return None
        inner = body[m.end():end]
        types = [" ".join(p.split()) for p in split_top(inner, ",")] if inner.strip() else []
        arrow = re.match(r"\s*->", body[end + 1:])
        rest = body[end + 1 + arrow.end():] if arrow else ""
        why = None if arrow else "the specification could not be read"
        if len(split_top(rest, ";")) > 1:
            why = "the specification has several clauses"
        parts = re.split(r"\bwhen\b", rest)
        ret = " ".join(parts[0].split())
        names = [(re.match(r"([A-Z]\w*)\s*(?:::|$)", t) or [None, None])[1] for t in types]
        given = {}
        for c in split_top(parts[1], ",") if len(parts) > 1 else []:
            v = re.match(r"\s*([A-Z]\w*)\s*::(.*)$", c, re.S)
            if v:
                given[v.group(1)] = " ".join(v.group(2).split())
        types, ret = [given.get(t, t) for t in types], given.get(ret, ret)
        return {"name": m.group(1), "types": types, "names": names, "ret": ret, "why": why}


LANGUAGE = Erlang()
