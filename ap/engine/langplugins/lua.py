"""Lua 5.4, tested against its contract (no proof method here).

Lua has no type declarations, so the kinds of the parameters are read from LuaLS annotations in
the comment directly above the function, under the contract lines:

    -- requires: lo <= hi
    -- ensures: result >= lo && result <= hi
    ---@param x integer
    ---@param lo integer
    ---@param hi integer
    ---@return integer
    function clamp(x, lo, hi) ... end

`integer` -> int, `number` -> float, `string` -> str, `boolean` -> bool, `T[]` -> list of T.
Tested are `function name(...)` and `local function name(...)` that start in the first column,
and `function M.name(...)` (reported as "M.name") when `local M = {}` starts a line and
`return M` is the last statement of the file.

How a run is made, and who evaluates what
-----------------------------------------
No clause is ever evaluated by Lua. Lua integers are 64-bit and wrap silently, `/` always gives
a float and `//` floors, so a clause printed as Lua code would share the faults it should find.

1. `harness` (Python, in the engine's process) evaluates the `requires` clauses on every
   generated case with Python's own integers and writes only the cases that satisfy all of them
   into the Lua program. A case on which a `requires` clause cannot be evaluated is left out.
2. The Lua program loads the user's file, unchanged, as one chunk named `source` in an
   environment that has no `io`, `os`, `debug`, `package`, `require`, `load`, `coroutine` or
   `math.random`, calls the real function once per case under `xpcall`, and prints one JSON line
   per call: the arguments before the call, how the call ended, the first returned value and the
   arguments after the call. Integers are printed in decimal, floats in hexadecimal (`%a`, exact),
   strings as bytes; a float is never confused with an integer.
3. `run` (Python, this file started as a script by `command`; it is the step that prints the one
   JSON line of the protocol) reads those lines and evaluates each `ensures` clause with exact
   values: integers are Python integers, a finite float is the exact fraction it stands for.

The numbers in the JSON line:

- `ran`: the calls of the real function that returned normally, whose result has the declared
  `---@return` kind, and on which no clause was false; at most 200.
- `held[j]`: on how many of those calls clause j was evaluated and was exactly true.
- A clause is "not evaluated" on a call when its evaluation has no value: an index out of range,
  a division by zero, arithmetic or ordering on something that is not a number (nil, a table
  that is not a list), a condition that is not a boolean, NaN or infinity in arithmetic. It is
  then neither held nor failed on that call. A clause with `held[j] == 0` is reported by the core
  as not evaluated on any input, and a contract none of whose clauses was evaluated is not
  "tested".

Lists: a Lua list is a table with the keys 1..n. The clause language counts from 0, so `xs[k]`
in a clause is the Lua element `xs[k+1]`, and `len(xs)` is n. A failure whose clause uses an
index says so in its outcome text. A table that is not such a list has no value in a clause.

Failures and declining
----------------------
- An error raised by the Lua runtime or by a library function (arithmetic on nil, indexing nil,
  integer division by zero, a failed string/number coercion, stack overflow, `assert` that fails,
  "bad argument" from a library function) is a failure of the function, clause -1.
- `error(...)` called by code of the user's file is the function declining the input: the call is
  not counted and is not a failure. The rule: the `xpcall` message handler looks at the frame
  that raised (`debug.getinfo(2, "f")`); it is declining exactly when that frame is the built-in
  `error` function. Limits of the rule: an `error(e)` that re-raises a runtime error the function
  caught with `pcall` counts as declining; `assert(false)` counts as a failure.
- `---@return integer` and a float result (3.0 where 3 was meant, the usual effect of `/`) is a
  failure, and so is any result whose kind differs from the declared `---@return` kind. Without
  `---@return` the result is only judged by the clauses.
- Every failure is run a second time, alone, in a fresh Lua process before it is reported; if it
  does not repeat, the function keeps state between calls and nothing is reported.

State: a file with a top-level assignment to a global that is not a function definition is not
run; this is checked on the text and again while the file is loaded, and a function that assigns
a global while it runs stops the run. State kept in top-level locals or in a module table is not
seen by these checks; the second run of a failure is the guard against it.

`print` is replaced by a function that converts its arguments and writes nothing. Only the first
returned value is `result`. Memory is limited to 1 GB where the system allows it, one call to
200 million VM instructions, one Lua process to 20 seconds; a run that meets a limit is not a
failure of the function, it ends as not tested.
"""
import ast
import json
import math
import os
import re
import subprocess
import sys
from fractions import Fraction

WANTED = 200
LIMIT = 20          # seconds for one Lua process


# ------------------------------------------------------------------ exact clause evaluation

class NoValue(Exception):
    """The clause has no value on this input: it is neither held nor failed."""


class Opaque:
    """A Lua value a clause cannot talk about (a table that is not a list, a function, bytes that are not text)."""

    def __init__(self, what):
        self.what = what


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
    return False


def ordered(op, a, b):
    if isinstance(a, str) and isinstance(b, str):
        pass
    elif isinstance(a, bool) or isinstance(b, bool):
        raise NoValue("an ordering of booleans")
    else:
        a, b = number(a, False), number(b, False)
    return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b}[op]


def sequence(v):
    if isinstance(v, (list, str)):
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
        if isinstance(n.op, ast.Add) and (isinstance(a, str) and isinstance(b, str) or isinstance(a, list) and isinstance(b, list)):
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
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, list):
        s = "{%s}" % ", ".join(show(x) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    if isinstance(v, Opaque):
        return v.what
    return str(v)


def fits(v, kind):
    """Whether a Lua value has a declared kind (a `number` may be an integer or a float)."""
    if kind == "int":
        return type(v) is int
    if kind == "float":
        return type(v) in (int, float)
    if kind == "bool":
        return isinstance(v, bool)
    if kind == "str":
        return isinstance(v, str)
    return isinstance(v, list) and all(fits(x, kind[5:]) for x in v)


def kind_word(kind):
    return {"int": "integer", "float": "number", "bool": "boolean", "str": "string"}.get(kind) or kind_word(kind[5:]) + "[]"


def what_kind(v):
    if v is None:
        return "nil"
    if isinstance(v, bool):
        return "a boolean"
    if isinstance(v, float):
        return "a float"
    if isinstance(v, int):
        return "an integer"
    if isinstance(v, str):
        return "a string"
    if isinstance(v, list):
        return "a table"
    return "a value that is not a list"


# ------------------------------------------------------------------ the run step (a script)

def decode(v):
    """A value printed by the Lua program."""
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, dict):
        if "f" in v:
            return float(v["f"]) if v["f"] in ("nan", "inf", "-inf") else float.fromhex(v["f"])
        if "s" in v:
            try:
                return bytes.fromhex(v["s"]).decode("utf-8")
            except UnicodeDecodeError:
                return Opaque("a string that is not UTF-8 text")
        return Opaque(str(v.get("x", "a value that cannot be shown")))
    return v


def identical(a, b):
    """The same value and the same kind (1 is not 1.0)."""
    if isinstance(a, list) or isinstance(b, list):
        return isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and all(identical(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and (a == b or (isinstance(a, float) and repr(a) == repr(b)))


def lua(binary, path, only=None):
    """The JSON lines of one Lua process, or a refusal text."""
    def limit():
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
        except Exception:
            pass
    try:
        r = subprocess.run([binary, path] + ([str(only)] if only is not None else []), capture_output=True, timeout=LIMIT,
                           stdin=subprocess.DEVNULL, preexec_fn=limit if os.name == "posix" else None)
    except subprocess.TimeoutExpired:
        return None, "the calls did not finish in %d seconds" % LIMIT
    err = r.stderr.decode("utf-8", "replace").strip().split("\n")
    told = [x for x in err if x.startswith("not tested:")]
    if told:
        return None, told[-1][len("not tested:"):].strip()
    if r.returncode != 0:
        return None, "the Lua program failed: %s" % (err[-1][:200] if err else "")
    rows = []
    for line in r.stdout.decode("utf-8", "replace").split("\n"):
        if line.startswith("{"):
            rows.append(json.loads(line))
    return rows, None


def judge(row, meta, trees):
    """What one call showed: ("fail", clause, outcome) | ("declined",) | ("ok", [clause j evaluated])
    or ("stop", why)."""
    case = meta["cases"][str(row["i"])]
    before = decode(row["in"])
    if not identical(before, case):
        return ("stop", "the arguments Lua received are not the generated ones (case %d)" % row["i"])
    if row["st"] == "declined":
        return ("declined",)
    if row["st"] == "mem":
        return ("stop", "a call ran out of memory")
    text = bytes.fromhex(row.get("msg", "")).decode("utf-8", "replace")
    if row["st"] == "unknown":
        return ("stop", "an error could not be attributed: %s" % text[:120])
    if row["st"] == "err":
        return ("fail", -1, ("raises %s" % text)[:300])
    result = decode(row["r"])
    ret = meta["ret"]
    if ret and not fits(result, ret):
        note = ""
        if ret == "int" and isinstance(result, float):
            note = " (in Lua 5.4 `/` and `^` always give a float; `//` floors)"
        return ("fail", -1, "returns %s, %s, where ---@return %s is declared%s" % (show(result), what_kind(result), kind_word(ret), note))
    env = {"now": dict(zip(meta["params"], decode(row["out"]))), "old": dict(zip(meta["params"], case)), "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except NoValue:
            seen.append(False)
            continue
        except RecursionError:
            seen.append(False)
            continue
        if not value:
            note = ""
            if any(isinstance(x, ast.Subscript) for x in ast.walk(tree)):
                note = " (clauses count from 0: xs[k] in the clause is the Lua element xs[k+1])"
            return ("fail", j, show(result) + note)
        seen.append(True)
    return ("ok", seen)


def run(path, binary):
    """Runs the Lua program, evaluates the ensures clauses, prints the one JSON line."""
    def stop(why):
        sys.stderr.write("not tested: %s\n" % why)
        return 3
    meta = None
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("--AP_META "):
                meta = json.loads(line[len("--AP_META "):])
                break
    if meta is None:
        return stop("the test program has no description of its cases")
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    rows, why = lua(binary, path)
    if rows is None:
        return stop(why)
    ran, declined, last = 0, 0, None
    held = [0] * len(trees)
    for row in rows:
        if "stop" in row:
            return stop(row["stop"])
        got = judge(row, meta, trees)
        if got[0] == "stop":
            return stop(got[1])
        if got[0] == "declined":
            declined += 1
            last = bytes.fromhex(row.get("msg", "")).decode("utf-8", "replace")
            continue
        if got[0] == "fail":
            # the same input alone, in a fresh process: a failure that needs earlier calls is not one of this input
            again, why = lua(binary, path, row["i"])
            second = judge(again[0], meta, trees) if again and len(again) == 1 and "stop" not in again[0] else None
            if not second or second[:2] != got[:2]:
                return stop("a failure was not repeated when its input was run alone; the function keeps state between calls")
            print(json.dumps({"ran": ran + 1, "failure": {"case": row["i"], "clause": got[1], "outcome": got[2]}, "held": held}))
            return 0
        ran += 1
        for j, ok in enumerate(got[1]):
            held[j] += 1 if ok else 0
        if ran >= meta["wanted"]:
            break
    if ran == 0 and declined:
        return stop("the function raised an error of its own (%s) on every input that satisfies the requires clauses"
                    % (last or "error")[:80])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


if __name__ == "__main__":
    sys.exit(run(sys.argv[1], sys.argv[2]))


# ------------------------------------------------------------------ the plug-in

from ..langtest import Language, Unreadable      # noqa: E402

FUNCTION = re.compile(r"^(local[ \t]+)?function[ \t]+([A-Za-z_][\w.:]*)[ \t]*\(([^)]*)\)", re.M)
IDENT = re.compile(r"^[A-Za-z_]\w*$")
WORDS = {"and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in", "local", "nil", "not",
         "or", "repeat", "return", "then", "true", "until", "while"}
CALLS = {"len": 1, "old": 1, "implies": 2, "abs": 1, "tdiv": 2, "rem": 2}


def lua_string(s):
    try:
        data = s.encode("utf-8")
    except UnicodeEncodeError:
        raise Unreadable("a string that is not text")
    return '"%s"' % "".join(chr(b) if 32 <= b < 127 and b not in (34, 92) else "\\%03d" % b for b in data)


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


class Lua(Language):
    name = "lua"
    suffixes = (".lua",)
    needs = ("lua",)
    file = "unit.lua"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # Nothing that reaches outside the function, is random, or keeps state in globals is run on
    # generated inputs. The patterns are words: one in a comment or a string refuses the file too.
    refuse = (
        r"\brequire\b", r"\bio\s*\.", r"\bos\s*\.", r"\bdebug\s*\.", r"\bload\b", r"\bloadstring\b", r"\bdofile\b",
        r"\bloadfile\b", r"\bpackage\s*\.", r"\bmath\s*\.\s*random(?:seed)?\b", r"\bcoroutine\s*\.", r"\b_G\b", r"\b_ENV\b",
        r"\bcollectgarbage\b", r"\bstring\s*\.\s*dump\b", r"\bio\s*\[", r"\bos\s*\[",
        r"\bsetmetatable\s*\(\s*(?:string|math|table|utf8)\b",
        # a global assigned at top level (a function definition is `function name`, not an assignment)
        r"^[A-Za-z_]\w*(?:[ \t]*,[ \t]*[A-Za-z_][\w.]*)*[ \t]*=(?!=)",
    )
    KINDS = {"integer": "int", "number": "float", "string": "str", "boolean": "bool"}

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        """Every `function` that starts in the first column. That it really is, at that line,
        a function with exactly these parameters is checked again by the Lua program."""
        out = []
        last = [r for r in (re.sub(r"--.*$", "", row).strip() for row in text.split("\n")) if r]
        returned = re.match(r"^return\s+([A-Za-z_]\w*)\s*;?$", last[-1]) if last else None
        for m in FUNCTION.finditer(text):
            name, listed, why = m.group(2), m.group(3), None
            notes = self.annotations(text, m.start())
            if ":" in name:
                why = "self (a method defined with ':' needs an object)"
            elif "." in name:
                table = name.split(".")[0]
                if m.group(1) or name.count(".") > 1:
                    why = "%s (not a function of a module table)" % name
                elif not (re.search(r"^local[ \t]+%s[ \t]*=[ \t]*\{" % re.escape(table), text, re.M)
                          and returned and returned.group(1) == table):
                    why = "%s (not a module table declared with `local %s = {` at top level and returned at the end)" % (
                        table, table)
            params = []
            for k, part in enumerate(p.strip() for p in listed.split(",") if p.strip()):
                if part == "...":
                    params.append(("... (variadic arguments)", None))
                elif not IDENT.match(part) or part in WORDS:
                    params.append(("parameter %d" % (k + 1), None))
                elif part not in notes["params"]:
                    params.append(("%s (declare the parameter type with ---@param)" % part, None))
                else:
                    params.append((part, notes["params"][part]))
            if len({p for p, _ in params}) != len(params):
                why = why or "a parameter name (used twice)"
            if why:
                params = [(why, None)] + params
            out.append({"name": name, "line": text.count("\n", 0, m.start()) + 1, "params": params, "ret": notes["ret"],
                        "local": bool(m.group(1))})
        return out

    @staticmethod
    def annotations(text, at):
        """`---@param name type` and the first `---@return type` in the comment lines directly above.
        A parameter declared twice or as optional (`name?`) has no type."""
        lead = text[:at].split("\n")[:-1]
        params, ret, twice = {}, None, set()
        while lead and re.match(r"^\s*--", lead[-1]):
            row = lead.pop()
            m = re.match(r"^\s*---\s*@param\s+([A-Za-z_]\w*)(\??)\s+(\S+)", row)
            if m:
                if m.group(1) in params:
                    twice.add(m.group(1))
                params[m.group(1)] = "?" if m.group(2) else m.group(3)
            m = re.match(r"^\s*---\s*@return\s+(\S+)", row)
            if m:
                ret = m.group(1)        # read upwards: the topmost one, the first returned value, stays
        for p in twice:
            params[p] = "?"
        return {"params": params, "ret": ret}

    def kind(self, t):
        t = t.strip()
        if t in self.KINDS:
            return self.KINDS[t]
        if t.endswith("[]"):
            inner = self.kind(t[:-2])
            return "list:" + inner if inner else None
        return None

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        if kind == "bool":
            if not isinstance(v, bool):
                raise Unreadable("a value that is not a boolean")
            return "true" if v else "false"
        if kind == "int":
            if type(v) is not int or not -(2 ** 63) <= v < 2 ** 63:
                raise Unreadable("a value that is not a 64-bit integer")
            # the numeral 9223372036854775808 is a float in Lua, so the least integer is not written with a minus sign
            return "math.mininteger" if v == -(2 ** 63) else str(v) if v >= 0 else "(%d)" % v
        if kind == "float":
            if type(v) not in (int, float) or not math.isfinite(v):
                raise Unreadable("a value that is not a finite number")
            s = repr(float(v))
            return s if v >= 0 and not s.startswith("-") else "(%s)" % s
        if kind == "str":
            if not isinstance(v, str):
                raise Unreadable("a value that is not a string")
            return lua_string(v)
        if not isinstance(v, list):
            raise Unreadable("a value that is not a list")
        return "{%s}" % ", ".join(self.literal(x, kind[5:]) for x in v)

    def expr(self, n, params, bound=(), old=False):
        """A clause is not printed as Lua. It is checked to be one `evaluate` knows and handed
        on as text; `run` evaluates it exactly."""
        check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    PRELUDE = r"""
local ap_error, ap_getinfo, ap_xpcall, ap_type, ap_mtype = error, debug.getinfo, xpcall, type, math.type
local ap_fmt, ap_byte, ap_gsub, ap_out, ap_errs, ap_exit = string.format, string.byte, string.gsub, io.stdout, io.stderr, os.exit
local ap_next, ap_rawget, ap_rawset, ap_pack, ap_unpack, ap_concat = next, rawget, rawset, table.pack, table.unpack, table.concat
local ap_tostring, ap_select, ap_huge, ap_load, ap_setmt = tostring, select, math.huge, load, setmetatable
local ap_sethook = debug.sethook

local function ap_hex(s)
  return (ap_gsub(s, ".", function(c) return ap_fmt("%02x", ap_byte(c)) end))
end
local function ap_stop(code, why)
  ap_out:flush()
  ap_errs:write("not tested: ", (ap_gsub(why, "[\r\n]", " ")), "\n")
  ap_exit(code)
end
local function ap_enc(v, depth)
  local t = ap_type(v)
  if t == "nil" then return "null" end
  if t == "boolean" then return v and "true" or "false" end
  if t == "number" then
    if ap_mtype(v) == "integer" then return ap_fmt("%d", v) end
    if v ~= v then return '{"f":"nan"}' end
    if v == ap_huge then return '{"f":"inf"}' end
    if v == -ap_huge then return '{"f":"-inf"}' end
    return ap_fmt('{"f":"%a"}', v)
  end
  if t == "string" then
    if #v > 4096 then return ap_fmt('{"x":"a string of %d bytes"}', #v) end
    return '{"s":"' .. ap_hex(v) .. '"}'
  end
  if t == "table" then
    if depth > 6 then return '{"x":"a table nested too deeply"}' end
    local n = 0
    for _ in ap_next, v do
      n = n + 1
      if n > 10000 then return '{"x":"a table with more than 10000 entries"}' end
    end
    local parts = {}
    for i = 1, n do
      local e = ap_rawget(v, i)
      if e == nil then return '{"x":"a table that is not a list"}' end
      parts[i] = ap_enc(e, depth + 1)
    end
    return "[" .. ap_concat(parts, ",") .. "]"
  end
  return '{"x":"a ' .. t .. '"}'
end
local function ap_row(xs, n)
  local parts = {}
  for i = 1, n do parts[i] = ap_enc(xs[i], 0) end
  return "[" .. ap_concat(parts, ",") .. "]"
end

-- what the file may use: no io, os, debug, package, require, load, coroutine, math.random
local ap_state = nil
local function ap_lib(lib, name, drop)
  local copy = {}
  for k, v in ap_next, lib do if not drop[k] then copy[k] = v end end
  return ap_setmt({}, {__index = copy, __metatable = false,
    __newindex = function(_, k) ap_state = ap_state or (name .. "." .. ap_tostring(k)) end})
end
getmetatable("").__metatable = false
local ap_store = {
  assert = assert, error = error, ipairs = ipairs, pairs = pairs, next = next, select = select, tostring = tostring,
  tonumber = tonumber, type = type, pcall = pcall, xpcall = xpcall, rawget = rawget, rawset = rawset, rawequal = rawequal,
  rawlen = rawlen, setmetatable = setmetatable, getmetatable = getmetatable, _VERSION = _VERSION,
  print = function(...) for i = 1, ap_select("#", ...) do ap_tostring((ap_select(i, ...))) end end,
  math = ap_lib(math, "math", {random = true, randomseed = true}), string = ap_lib(string, "string", {dump = true}),
  table = ap_lib(table, "table", {}), utf8 = ap_lib(utf8, "utf8", {}),
}
local ap_loading = true
local ap_env = ap_setmt({}, {__index = ap_store, __metatable = false, __newindex = function(_, k, v)
  if ap_loading and ap_type(v) == "function" and ap_type(k) == "string" and ap_store[k] == nil then
    ap_rawset(ap_store, k, v)       -- a function definition at top level
  else
    ap_state = ap_state or ap_tostring(k)
  end
end})
"""

    BODY = r"""
local ap_chunk, ap_why = ap_load(ap_src .. ap_trailer, "=source", "t", ap_env)
if not ap_chunk then
  if ap_trailer ~= "" and ap_load(ap_src, "=source", "t", ap_env) then
    ap_stop(3, "a local function of a file that ends with a return statement cannot be called from outside the file")
  end
  ap_stop(3, "the file does not compile: " .. ap_tostring(ap_why))
end
local ap_ok, ap_ret = ap_xpcall(ap_chunk, function(e) return ap_tostring(e) end)
if not ap_ok then ap_stop(3, "the top-level code of the file raised: " .. ap_tostring(ap_ret)) end
ap_loading = false
if ap_state then
  ap_stop(4, "not run on generated inputs: the file assigns the global " .. ap_state ..
    " at top level, which is state kept between calls")
end
local ap_fn
if ap_how == "global" then ap_fn = ap_store[ap_name]
elseif ap_how == "local" then ap_fn = ap_ret
elseif ap_type(ap_ret) == "table" then ap_fn = ap_rawget(ap_ret, ap_name) end
local ap_info = ap_type(ap_fn) == "function" and ap_getinfo(ap_fn, "Su") or nil
if not (ap_info and ap_info.what == "Lua" and ap_info.source == "=source" and ap_info.linedefined == ap_line
        and ap_info.nparams == ap_np and not ap_info.isvararg) then
  ap_stop(3, "the function defined at line " .. ap_line .. " is not a function of the top level with exactly the parameters read")
end

local ap_only = arg and tonumber(arg[1])
local ap_calls = 0
for _, ap_case in ipairs(ap_cases) do
  if ap_calls >= ap_wanted then break end
  if ap_only == nil or ap_case[1] == ap_only then
    local ap_args = ap_case[2]
    local ap_before = ap_row(ap_args, ap_np)
    local ap_class, ap_msg, ap_spin = nil, nil, false
    ap_sethook(function() ap_spin = true; ap_error("the instruction limit of the test program") end, "", 200000000)
    local ap_res = ap_pack(ap_xpcall(ap_fn, function(e)
      -- level 2 is what raised: the built-in `error` when the file's own code called it
      local who = ap_getinfo(2, "f")
      ap_class = (who and who.func == ap_error) and "declined" or "err"
      ap_msg = ap_type(e) == "string" and e or ("an error value that is a " .. ap_type(e))
      return e
    end, ap_unpack(ap_args, 1, ap_np)))
    ap_sethook()
    if ap_spin then
      ap_out:write('{"stop":"a call did not finish within 200 million VM instructions (case ', ap_case[1], ')"}\n')
      break
    end
    if ap_state then
      ap_out:write('{"stop":"not run on generated inputs: the function assigns the global ',
        (ap_gsub(ap_state, '[^%w_.]', '?')), ' while it runs, which is state kept between calls"}\n')
      break
    end
    local ap_line_out
    if ap_res[1] then
      ap_calls = ap_calls + 1
      ap_line_out = ap_fmt('{"i":%d,"in":%s,"st":"ok","r":%s,"n":%d,"out":%s}', ap_case[1], ap_before,
        ap_enc(ap_res[2], 0), ap_res.n - 1, ap_row(ap_args, ap_np))
    else
      if ap_class == nil then
        ap_msg = ap_tostring(ap_res[2])
        ap_class = ap_msg == "not enough memory" and "mem" or "unknown"
      end
      ap_line_out = ap_fmt('{"i":%d,"in":%s,"st":"%s","msg":"%s"}', ap_case[1], ap_before, ap_class, ap_hex(ap_msg:sub(1, 400)))
    end
    ap_out:write(ap_line_out, "\n")
    if ap_class == "err" or ap_class == "mem" or ap_class == "unknown" then break end
  end
end
ap_out:flush()
ap_exit(0)
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        trees = [ast.parse(t, mode="eval").body for t in requires]
        rows, kept = [], {}
        for i, case in enumerate(cases):
            # literals first: a value that cannot be written as its declared kind is not run
            try:
                row = "{%d, {%s}}" % (i, ", ".join(self.literal(v, k) for v, k in zip(case, kinds)))
                case = [self.as_kind(v, k) for v, k in zip(case, kinds)]
            except Unreadable:
                continue
            env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
            try:
                if not all(truth(evaluate(t, env)) for t in trees):
                    continue
            except (NoValue, RecursionError):
                continue
            rows.append(row)
            kept[str(i)] = case
            if len(rows) >= WANTED * 3:
                break
        ret = self.kind(fn["ret"]) if fn.get("ret") else None
        meta = {"params": params, "ret": ret, "ensures": list(ensures), "cases": kept, "wanted": WANTED}
        name = fn["name"]
        how = "module" if "." in name else "local" if fn.get("local") else "global"
        short = name.split(".")[-1]
        head = ("-- AnyProof test program for %s (generated)\n--AP_META %s\n" % (name, json.dumps(meta)))
        table = ("local ap_src = %s\nlocal ap_trailer = %s\nlocal ap_how, ap_name, ap_line, ap_np, ap_wanted = %s, %s, %d, %d, %d\n"
                 "local ap_cases = {\n%s\n}\n" % (
                     lua_string(source), lua_string("\nreturn " + short if how == "local" else ""), lua_string(how),
                     lua_string(short), fn["line"], len(params), WANTED, ",\n".join(rows)))
        return head + self.PRELUDE + table + self.BODY

    def as_kind(self, v, kind):
        if kind == "float":
            return float(v)
        return [self.as_kind(x, kind[5:]) for x in v] if kind.startswith("list:") else v

    def command(self, path, work):
        from ..backends import find_tool
        return [([sys.executable, "-I", os.path.abspath(__file__), path, find_tool("lua") or "lua"], 2 * LIMIT + 10)]

    def environment(self, work):
        env = Language.environment(self, work)
        for key in list(env):
            if key.startswith("LUA_"):          # LUA_INIT would run code before the program
                env.pop(key)
        return env


LANGUAGE = Lua()
