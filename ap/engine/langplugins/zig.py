"""Zig (written for 0.17), tested against its contract (no proof method here).

    /// requires: lo <= hi
    /// ensures: result >= lo and result <= hi
    pub fn clamp(x: i32, lo: i32, hi: i32) i32 { ... }

Tested are functions at the top level of the file, `fn` and `pub fn`. A function inside a
container is listed as "Container.name" and reported as unsupported.

Who evaluates what
------------------
No clause is evaluated by Zig. Clauses are evaluated by Python on the printed values: integers are
Python integers, a finite float is the exact fraction it stands for. (So a clause `result == a + b`
over `f64` is false where the addition rounded.)

1. `harness` (Python, in the engine's process) fits the generated values to the declared types,
   evaluates the `requires` clauses and keeps the cases that satisfy all of them.
2. `run` (Python, this file started as a script by `command`) writes the user's file, unchanged
   but for one added last line `pub const ap_target = <function>;`, next to a generated `main.zig`,
   compiles both once in Debug mode and runs the program. For each case the program prints the
   arguments it holds, calls the real function, and prints the result and the arguments after it.
3. `run` evaluates the `ensures` clauses on those lines and prints the one JSON line.

Debug mode checks integer overflow, bounds, division by zero, casts and `unreachable`; each of them
panics. In the modes without safety checks the same input is undefined behaviour.

Values
------
- `iN` and `uN` for N from 1 to 128, `usize`, `isize` (taken as 64 bits): "int". Generated values lie
  within 32 bits and are fitted to the type: for an unsigned type a negative value loses its sign,
  then the value is clipped. The fitted value is the one run and reported.
- `bool`, `f64`; slices `[]const T` and `[]T` (a `[]T` argument is a fresh copy for each call, so the
  function may write to it and `old(xs)` is the value before the call); arrays `[N]T` with N written
  as a number up to 64: "list:...". An inner slice must be `const`.
- `[]const u8` is generated as text ("str", ASCII), alone or as an element. `[]u8` and `[N]u8` are
  lists of integers.
- In a clause, every string is what it is in Zig, a sequence of bytes: `len(s)` (or `s.len`) counts bytes
  and `s[k]` is an integer. A literal of one ASCII character next to an integer is its code, so
  `s[k] >= '0'` and `result == 'a'` mean what they mean in Zig; a literal next to a sequence is its UTF-8 bytes.

Results
-------
- `!T`: a returned error is the function declining the input. The call is not counted and no
  clause is judged on it.
- `?T`: `result` is the value itself, or `null`. `result == null` and `result != null` are the
  tests for it; `result == 3` is false for null; ordering, arithmetic, `len` or an index on null
  has no value, so write `result != null ==> result >= 0`.
- Structs, enums, pointers to one item and other results have no value in a clause.

A clause has no value on a call when an index is out of range, a divisor is zero, or kinds do not
fit (a number compared with a list). It is then neither held nor failed on that call.

Failures and declining
----------------------
- A panic during the call is a failure, clause -1, with the panic message; so is a call on which the
  process dies by a signal (stack overflow, invalid memory access). A panic cannot be caught and
  ends the process: the case was printed before the call, so the panic belongs to it.
- `@panic` with a message that starts with "invalid argument" or "precondition" (in any letter
  case) is the function declining; the remaining cases run in a new process.
- Every failure is run a second time, alone, in a new process, before it is reported.
- A call that does not finish ends the run as not tested, and the input is named.

Files that are not run
----------------------
See `gate`. It reads the text without comments, strings and `test` blocks, and refuses whatever
reaches outside the function, keeps state between calls or switches the safety checks off. Of `std`
only `math`, `mem`, `sort`, `ascii`, `unicode` and `debug.assert` may be named.

Caches: the local cache is in the temporary work folder. The global cache (compiled runtime parts,
the same for every function; about 50 MB) is shared: `$ANYPROOF_TOOLS/zig/cache`, or a private folder in the
temporary folder. A warm one saves about 6 of 7 seconds per function.
"""
import ast
import json
import math
import os
import random
import re
import stat
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

WANTED = 200        # calls that return
ROWS = 400          # cases in one program, so that some may decline
BUILD = 150         # seconds to compile
LIMIT = 20          # seconds for one process of calls
TOTAL = 60          # seconds for all of them


# ------------------------------------------------------------------ exact clause evaluation

class NoValue(Exception):
    """The clause has no value on this input: it is neither held nor failed."""


class Opaque:
    """A Zig value a clause cannot talk about."""

    def __init__(self, what):
        self.what = what


class Text:
    """A string or character literal of a clause."""

    def __init__(self, s):
        self.s = s
        self.data = list(s.encode("utf-8", "surrogatepass"))

    def code(self):
        if len(self.s) == 1 and ord(self.s) < 128:
            return ord(self.s)
        raise NoValue("a string compared with a number")


def is_number(v):
    return type(v) in (int, float) or isinstance(v, Fraction)


def number(v, finite=True):
    if isinstance(v, Text):
        return v.code()
    if type(v) is int or isinstance(v, Fraction):
        return v
    if type(v) is float:
        if math.isnan(v) or math.isinf(v):
            if finite:
                raise NoValue("arithmetic on %r" % v)
            return v
        return Fraction(v)
    raise NoValue("not a number")


def truth(v):
    if v is True or v is False:
        return v
    raise NoValue("a condition that is not true or false")


def same(a, b):
    """Equality of two values of the clause language. Values of different kinds are not compared."""
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) and isinstance(b, bool):
        return a == b
    if isinstance(a, Text) and isinstance(b, Text):
        return a.data == b.data
    if is_number(a) and (is_number(b) or isinstance(b, Text)) or is_number(b) and isinstance(a, Text):
        return number(a, False) == number(b, False)     # exact; NaN equals nothing
    if isinstance(a, (list, Text)) and isinstance(b, (list, Text)):
        a, b = (x.data if isinstance(x, Text) else x for x in (a, b))
        return len(a) == len(b) and all([same(x, y) for x, y in zip(a, b)])
    raise NoValue("a comparison of values of different kinds")


def ordered(op, a, b):
    a, b = number(a, False), number(b, False)
    return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b}[op]


def sequence(v):
    if isinstance(v, Text):
        return v.data
    if isinstance(v, list):
        return v
    raise NoValue("a value that has no length")


def integer(v):
    v = number(v)
    if type(v) is int:
        return v
    if v.denominator == 1:
        return int(v)
    raise NoValue("not an integer")


def evaluate(n, env, bound=None, old=False):
    """The value of a clause tree. env: {"now": {param: value}, "old": {...}, "result": value}."""
    bound = bound or {}
    go = lambda x, b=bound, o=old: evaluate(x, env, b, o)
    if isinstance(n, ast.Constant):
        return Text(n.value) if isinstance(n.value, str) else n.value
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
        return (not truth(go(n.operand))) if isinstance(n.op, ast.Not) else -number(go(n.operand))
    if isinstance(n, ast.BinOp):
        a, b = go(n.left), go(n.right)
        if isinstance(n.op, ast.Add) and isinstance(a, list) and isinstance(b, list):
            return a + b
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
        xs, i = sequence(go(n.value)), integer(go(n.slice))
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
        items = None
        if f in ("forall", "exists"):
            var, body, lo, hi = a[0].id, a[3], go(a[1]), go(a[2])
        else:
            g = a[0].generators[0]
            var, body = g.target.id, a[0].elt
            if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                lo, hi = (go(g.iter.args[0]) if len(g.iter.args) == 2 else 0), go(g.iter.args[-1])
            else:
                items = sequence(go(g.iter))
        if items is None:
            lo, hi = integer(lo), integer(hi)
            if hi - lo > 200000:
                raise NoValue("a quantifier over more than 200000 values")
            items = range(lo, hi)
        for k in items:
            if truth(evaluate(body, env, dict(bound, **{var: k}), old)) != every:
                return not every
        return every
    vals = [go(x) for x in a]
    if f in ("min", "max"):
        if len(vals) == 1:
            vals = sequence(vals[0])
        if not vals:
            raise NoValue("%s of nothing" % f)
        keys = [number(v, False) for v in vals]
        if any(type(k) is float and math.isnan(k) for k in keys):
            raise NoValue("%s of NaN" % f)
        return (min if f == "min" else max)(keys)
    if f == "abs":
        return abs(number(vals[0]))
    x, y = number(vals[0]), number(vals[1])
    if type(x) is not int or type(y) is not int:
        raise NoValue("%s of values that are not integers" % f)
    if y == 0:
        raise NoValue("division by zero")
    q = abs(x) // abs(y) * (1 if (x >= 0) == (y >= 0) else -1)
    return q if f == "tdiv" else x - y * q


def show(v, text=False):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, list):
        s = None
        if text and all(type(x) is int and 0 <= x < 256 for x in v):
            try:
                s = json.dumps(bytes(v).decode("utf-8"))
            except UnicodeDecodeError:
                pass
        s = s if s is not None else "{%s}" % ", ".join(show(x, text) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    if isinstance(v, Opaque):
        return v.what
    return str(v)


def clause_value(v, kind):
    """A generated value as the clause evaluator sees it."""
    if kind == "str":
        return list(v.encode("utf-8"))
    return [clause_value(x, kind[5:]) for x in v] if kind.startswith("list:") else v


def identical(a, b):
    """The same value and the same kind (1 is not 1.0)."""
    if isinstance(a, list) or isinstance(b, list):
        return isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and all(identical(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and (a == b or (isinstance(a, float) and repr(a) == repr(b)))


# ------------------------------------------------------------------ the run step (a script)

def decode(v):
    """A value printed by the Zig program."""
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, dict):
        if "f" in v:
            return struct.unpack(">d", struct.pack(">Q", int(v["f"], 16)))[0]
        return Opaque("a result that is %s" % v.get("x", "not shown"))
    return v


def shared_cache():
    """A folder only this user can write, kept between runs, or None."""
    tools = os.environ.get("ANYPROOF_TOOLS")
    if tools and os.path.isdir(os.path.join(tools, "zig")):
        place = os.path.join(tools, "zig", "cache")
    else:
        place = os.path.join(tempfile.gettempdir(), "anyproof-zig-cache-%d" % (os.getuid() if hasattr(os, "getuid") else 0))
    try:
        os.makedirs(place, mode=0o700, exist_ok=True)
        info = os.lstat(place)
        if stat.S_ISDIR(info.st_mode) and os.access(place, os.W_OK) and (
                not hasattr(os, "getuid") or info.st_uid == os.getuid() and not info.st_mode & 0o002):
            return place
    except OSError:
        pass
    return None


def calls(exe, start, count):
    """One process: (rows, how it ended). A row is {"k", "in"} and then either "r" and "out", "e" (an
    error was returned), "p" and "m" (a panic), or nothing more: the process ended during the call."""
    def limit():
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
            resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
        except Exception:
            pass
    ended = None
    try:
        r = subprocess.run([exe], input=b"%d %d\n" % (start, count), capture_output=True, timeout=LIMIT,
                           cwd=os.path.dirname(exe), env={}, preexec_fn=limit if os.name == "posix" else None)
        out, ended = r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        out, ended = e.stderr or b"", "time"
    rows = []
    for line in out.decode("utf-8", "replace").split("\n"):
        try:
            got = json.loads(line) if line.startswith("{") and line.endswith("}") else None
        except ValueError:
            got = None
        if got is None:
            continue
        if "k" in got:
            rows.append(got)
        elif rows:
            rows[-1].update(got)
    return rows, ended


DECLINES = re.compile(r"\s*(?:invalid argument|precondition)", re.I)


def judge(row, ended, last, meta, trees):
    """What one call showed: ("fail", clause, outcome) | ("declined", why) | ("ok", [clause j held])
    or ("stop", why)."""
    case = [clause_value(v, k) for v, k in zip(meta["cases"][row["k"]], meta["kinds"])]
    if not identical(decode(row["in"]), case):
        return ("stop", "the arguments the Zig program holds are not the generated ones (case %d)" % row["k"])
    if "p" in row:
        text = bytes.fromhex(row["m"]).decode("utf-8", "replace")
        if row["p"] != 1:
            return ("stop", "the test program itself panicked: %s" % text[:200])
        if DECLINES.match(text):
            return ("declined", text)
        return ("fail", -1, ("panics: %s" % text)[:300])
    if "e" in row:
        return ("declined", "error.%s" % row["e"])
    if "r" not in row:
        if not last:
            return ("stop", "the output of the test program could not be read")
        if ended == "time":
            inputs = ", ".join("%s = %s" % (p, show(v, True)) for p, v in zip(meta["params"], case))
            return ("stop", "the calls did not finish in %d seconds; the last one started was with %s" % (LIMIT, inputs[:200]))
        if row.get("done"):
            return ("stop", "the result of a call could not be shown (the program ended while reading it)")
        if type(ended) is int and ended < 0:
            return ("fail", -1, "ends the process with signal %d%s" % (
                -ended, " (a stack overflow or an invalid memory access)" if -ended in (7, 10, 11) else ""))
        return ("stop", "the test program ended during a call without a panic (exit status %s)" % ended)
    result = decode(row["r"])
    env = {"now": dict(zip(meta["params"], decode(row["out"]))), "old": dict(zip(meta["params"], case)), "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(False)
            continue
        if not value:
            return ("fail", j, show(result, meta["text"]))
        seen.append(True)
    return ("ok", seen)


def run(path, zig):
    """Compiles the program, runs it, evaluates the ensures clauses, prints the one JSON line."""
    import time

    def stop(why):
        sys.stderr.write("not tested: %s\n" % " ".join(why.split()))
        return 3
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work = os.path.dirname(os.path.abspath(path))
    for name in ("source.zig", "main.zig"):
        with open(os.path.join(work, name), "w", encoding="utf-8", newline="") as fh:
            fh.write(meta[name])
    env = {k: v for k, v in os.environ.items() if not k.startswith("ZIG_")}
    env["ZIG_LOCAL_CACHE_DIR"] = os.path.join(work, "local-cache")
    env["ZIG_GLOBAL_CACHE_DIR"] = shared_cache() or os.path.join(work, "global-cache")
    exe = os.path.join(work, "unit")
    try:
        r = subprocess.run([zig, "build-exe", "main.zig", "-femit-bin=" + exe, "--color", "off"], capture_output=True,
                           text=True, errors="replace", timeout=BUILD, cwd=work, env=env, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return stop("the test program was not compiled in %d seconds" % BUILD)
    if r.returncode != 0 or not os.path.exists(exe):
        rows = [x for x in r.stderr.split("\n") if x.strip()]
        first = [x for x in rows if "error:" in x] or rows[:1]
        return stop("the test program could not be built: %s" % (first[0].strip()[:240] if first else "no message"))
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    ran, declined, why, held = 0, 0, "", [0] * len(trees)
    start, total, began = 0, len(meta["cases"]), time.time()
    while start < total and ran < WANTED:
        if time.time() - began > TOTAL:
            return stop("the calls did not finish in %d seconds" % TOTAL)
        rows, ended = calls(exe, start, total - start)
        if not rows or [x["k"] for x in rows] != list(range(start, start + len(rows))):
            return stop("the test program printed no readable result (exit status %s)" % ended)
        for at, row in enumerate(rows):
            got = judge(row, ended, at == len(rows) - 1, meta, trees)
            if got[0] == "stop":
                return stop(got[1])
            if got[0] == "declined":
                declined, why = declined + 1, got[1]
                continue
            if got[0] == "fail":
                # the same input alone, in a new process
                again, ended = calls(exe, row["k"], 1)
                second = judge(again[0], ended, True, meta, trees) if len(again) == 1 else None
                if second != got:
                    return stop("a failure was not repeated when its input was run alone")
                print(json.dumps({"ran": ran + 1, "failure": {"case": meta["index"][row["k"]], "clause": got[1],
                                                              "outcome": got[2]}, "held": held}))
                return 0
            ran += 1
            for j, ok in enumerate(got[1]):
                held[j] += 1 if ok else 0
            if ran >= WANTED:
                break
        else:
            start = rows[-1]["k"] + 1
            if start < total and "p" not in rows[-1]:
                return stop("the test program ended early (exit status %s)" % ended)
    if ran == 0 and declined:
        return stop("the function declined (%s) every input that satisfies the requires clauses" % why[:80])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


if __name__ == "__main__":
    sys.exit(run(sys.argv[1], sys.argv[2]))


# ------------------------------------------------------------------ reading the source

from ..langtest import Language, Unreadable      # noqa: E402

LEXEME = re.compile(r"//[^\n]*|\\\\[^\n]*|\"(?:[^\"\\\n]|\\.)*\"|'(?:[^'\\\n]|\\.)+'")
CONTAINER = re.compile(r"\b(?:struct|union|enum|opaque)\s*(?:\((?:[^(){}]|\([^(){}]*\))*\))?\s*$")
NAMED = re.compile(r"\bconst\s+([A-Za-z_]\w*)\s*(?::\s*type\s*)?=\s*(?:packed\s+|extern\s+)?$")
FUNCTION = re.compile(r"^[ \t]*(?:(?:pub|export|inline|noinline)\s+)*fn\s+([A-Za-z_]\w*)\s*\(", re.M)
TEST = re.compile(r"^test\b[^{};]*\{", re.M)
STD = re.compile(r'@import\s*\(\s*"std"\s*\)')
STD_USE = re.compile(r"\s*\.\s*(?:(?:math|mem|sort|ascii|unicode)\b|debug\s*\.\s*assert\b)")
INT = re.compile(r"^([iu])(\d{1,3})$")
SLICE = re.compile(r"^\[\s*\]\s*(const\b)?\s*(.+)$", re.S)
ARRAY = re.compile(r"^\[\s*(\d+)\s*\]\s*(.+)$", re.S)
CALLS = {"len": 1, "old": 1, "implies": 2, "abs": 1, "tdiv": 2, "rem": 2}


def mask(text):
    """The text with comments and the insides of literals replaced by spaces; positions stay."""
    def blank(m):
        s = m.group(0)
        return " " * len(s) if s[0] in "/\\" else s[0] + " " * (len(s) - 2) + s[-1]
    return LEXEME.sub(blank, text)


def closing(text, at, pair):
    """The position after the bracket that closes the one at `at`, or None."""
    depth = 0
    for i in range(at, len(text)):
        if text[i] == pair[0]:
            depth += 1
        elif text[i] == pair[1]:
            depth -= 1
            if depth == 0:
                return i + 1
    return None


def code(text):
    """`mask`, with top-level `test` blocks blanked too: they are not compiled into the program."""
    m = mask(text)
    at = 0
    while True:
        t = TEST.search(m, at)
        if not t:
            return m
        end = closing(m, t.end() - 1, "{}")
        if end is None:
            return m
        m = m[:t.start()] + re.sub(r"[^\n]", " ", m[t.start():end]) + m[end:]
        at = end


def nesting(m):
    """For each position where the enclosing brace changes: [(position, innermost is a container, path)].
    `path` is the list of names of the enclosing containers, or None inside anything else."""
    out, stack = [(0, True, [])], []
    for b in re.finditer(r"[{}]", m):
        if b.group(0) == "{":
            before = m[max(0, b.start() - 400):b.start()]
            c = CONTAINER.search(before)
            name = NAMED.search(before[:c.start()]) if c else None
            path = out[-1][2]
            stack.append((bool(c), path + [name.group(1)] if name and path is not None else None))
        elif stack:
            stack.pop()
        out.append((b.end(),) + (stack[-1] if stack else (True, [])))
    return out


def around(levels, at):
    import bisect
    return levels[bisect.bisect_right([x[0] for x in levels], at) - 1]


OUTSIDE = (
    (r"\bextern\b", "extern"), (r"\basm\b", "asm"), (r"\bthreadlocal\b", "threadlocal"), (r"@\s*\"", "a name written as @\"...\""),
    (r"@(?:cImport|cInclude|cDefine|cUndef|embedFile|extern|export|field|ptrFromInt|intFromPtr|returnAddress|frameAddress|"
     r"errorReturnTrace|cVaStart|cVaArg|cVaCopy|cVaEnd)\b", None),
    (r"\bfn\s+main\s*\(", "its own main"), (r"\bap_target\b", "the name ap_target"),
)


def gate(text):
    """Why the file is not run, or None."""
    m = code(text)
    for pattern, what in OUTSIDE:
        hit = re.search(pattern, m)
        if hit:
            return "the file uses %s" % (what or hit.group(0))
    if re.search(r"@setRuntimeSafety\b", m):
        return "the file uses @setRuntimeSafety, which can switch off the checks a test relies on"
    levels = nesting(m)
    for hit in re.finditer(r"\bvar\b", m):
        if around(levels, hit.start())[1]:
            return "the file uses a container-level var, which is state kept between calls"
    names = set()
    for hit in re.finditer(r"@import\b", m):
        whole = STD.match(text, hit.start())
        if not whole:
            other = re.match(r'@import\s*\(\s*("[^"\n]*")', text[hit.start():])
            return "the file uses @import(%s)" % (other.group(1) if other else "...")
        bound = re.search(r"\bconst\s+([A-Za-z_]\w*)\s*(?::\s*type\s*)?=\s*$", m[:hit.start()])
        if bound and re.match(r"\s*;", m[whole.end():]):
            names.add((bound.group(1), bound.start(1)))
        elif not STD_USE.match(m, whole.end()):
            return "the file uses a part of std that is not one of math, mem, sort, ascii, unicode, debug.assert"
    for name in {n for n, _ in names}:
        for hit in re.finditer(r"\b%s\b" % re.escape(name), m):
            if (name, hit.start()) in names or STD_USE.match(m, hit.end()):
                continue
            part = re.match(r"(?:\s*\.\s*\w+)*", m[hit.end():]).group(0)
            return "the file uses %s" % re.sub(r"\s", "", name + part)[:40]
    return None


def split(text):
    parts, depth, cur = [], 0, ""
    for ch in text:
        depth += ch in "([{"
        depth -= ch in ")]}"
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    return [p.strip() for p in parts + [cur] if p.strip()]


def int_type(t):
    """(lowest, highest) of an integer type, or None."""
    if t in ("usize", "isize"):
        t = t[0] + "64"
    m = INT.match(t)
    if not m or not 1 <= int(m.group(2)) <= 128 or m.group(2)[0] == "0":
        return None
    n = int(m.group(2))
    return (0, 2 ** n - 1) if m.group(1) == "u" else (-(2 ** (n - 1)), 2 ** (n - 1) - 1)


def unsupported(t, inner=False):
    """Why no values are made for a declared type, or None when they are."""
    t = t.strip()
    if int_type(t) or t in ("bool", "f64"):
        return None
    if t in ("anytype", "type") or t.startswith("comptime_"):
        return "%s: a generic function" % t
    if re.search(r"\bAllocator$", t):
        return "an allocator"
    if t.startswith("?"):
        return "an optional"
    if t.startswith("*") or re.match(r"^\[\s*\*", t):
        return "a pointer that is not a slice"
    if re.match(r"^\[[^\]]*:", t):
        return "a type with a sentinel"
    m = SLICE.match(t)
    if m:
        if inner and not m.group(1):
            return "a mutable slice inside another type"
        if re.match(r"(?:align|volatile|allowzero|addrspace)\b", m.group(2)):
            return "a slice with pointer attributes"
        return unsupported(m.group(2), True)
    m = ARRAY.match(t)
    if m:
        return "an array of more than 64 items" if int(m.group(1)) > 64 else unsupported(m.group(2), True)
    if t.startswith("["):
        return "an array whose length is not written as a number"
    return "the type %s, of which no values are made" % re.sub(r"\s+", " ", t)[:40]


def check(n, params, bound=()):
    """Raises Unreadable unless `evaluate` knows every form in the tree."""
    go = lambda x, b=bound: check(x, params, b)
    if isinstance(n, ast.Constant):
        if n.value is not None and type(n.value) not in (bool, int, str, float) or type(
                n.value) is float and not math.isfinite(n.value):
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


class Spelling(ast.NodeTransformer):
    """Zig's `xs.len` and `null` in a clause."""

    def visit_Attribute(self, n):
        self.generic_visit(n)
        if n.attr == "len":
            return ast.Call(func=ast.Name(id="len", ctx=ast.Load()), args=[n.value], keywords=[])
        return n

    def visit_Name(self, n):
        return ast.Constant(value=None) if n.id == "null" else n


# ------------------------------------------------------------------ the plug-in

MAIN = r"""// AnyProof test program (generated)
const std = @import("std");
const source = @import("source.zig");
pub const std_options: std.Options = .{ .enable_segfault_handler = false };
pub const panic = std.debug.FullPanic(onPanic);

var phase: u8 = 0; // 1 while the function runs
var buffer: [1 << 16]u8 = undefined;
var used: usize = 0;

fn flush() void {
    std.debug.print("{s}", .{buffer[0..used]});
    used = 0;
}
fn put(comptime form: []const u8, args: anytype) void {
    if (buffer.len - used < 1024) flush();
    used += (std.fmt.bufPrint(buffer[used..], form, args) catch unreachable).len;
}
fn onPanic(msg: []const u8, _: ?usize) noreturn {
    used = 0;
    put("\n{{\"p\":{d},\"m\":\"", .{phase});
    for (msg[0..@min(msg.len, 400)]) |c| put("{x:0>2}", .{c});
    put("\"}}\n", .{});
    flush();
    std.process.exit(9);
}
fn enc(v: anytype) void {
    const T = @TypeOf(v);
    switch (@typeInfo(T)) {
        .bool => put("{s}", .{if (v) "true" else "false"}),
        .int => put("{d}", .{v}),
        .float => |f| if (f.bits <= 64) {
            put("{{\"f\":\"{x}\"}}", .{@as(u64, @bitCast(@as(f64, v)))});
        } else put("{{\"x\":\"a float of more than 64 bits\"}}", .{}),
        .optional => |o| if (@typeInfo(o.child) == .optional) {
            put("{{\"x\":\"an optional of an optional\"}}", .{});
        } else if (v) |x| enc(x) else put("null", .{}),
        .void => put("{{\"x\":\"void\"}}", .{}),
        .array => items(v[0..]),
        .pointer => |p| if (p.size == .slice) items(v) else put("{{\"x\":\"a pointer\"}}", .{}),
        else => put("{{\"x\":\"a value of the type {s}\"}}", .{@tagName(@typeInfo(T))}),
    }
}
fn items(v: anytype) void {
    if (v.len > 10000) return put("{{\"x\":\"a list of {d} items\"}}", .{v.len});
    put("[", .{});
    for (v, 0..) |x, i| {
        if (i > 0) put(",", .{});
        enc(x);
    }
    put("]", .{});
}
fn finish(r: anytype, args: anytype) void {
    put("{{\"r\":", .{});
    enc(r);
    put(",\"out\":", .{});
    row(args);
    put("}}\n", .{});
}
fn row(args: anytype) void {
    put("[", .{});
    inline for (args, 0..) |a, i| {
        if (i > 0) put(",", .{});
        enc(a);
    }
    put("]", .{});
}

const Case = struct { %(fields)s };
const cases = [_]Case{
%(rows)s
};
%(buffers)s
fn one(k: usize) void {
    const c = cases[k];
    _ = &c;
%(copies)s    const args = .{ %(args)s };
    put("{{\"k\":{d},\"in\":", .{k});
    row(args);
    put("}}\n", .{});
    flush();
    phase = 1;
    const r = source.ap_target(%(call)s);
    phase = 2;
    put("{{\"done\":1}}\n", .{});
    flush();
    if (@typeInfo(@TypeOf(r)) == .error_union) {
        if (r) |x| finish(x, args) else |e| put("{{\"e\":\"{s}\"}}\n", .{@errorName(e)});
    } else finish(r, args);
    flush();
    phase = 0;
}

pub fn main() void {
    var line: [64]u8 = undefined;
    const n = std.posix.read(0, &line) catch 0;
    var at: [2]usize = .{ 0, 0 };
    var i: usize = 0;
    for (line[0..n]) |ch| {
        if (ch == ' ') i = 1 else if (ch >= '0' and ch <= '9') at[i] = at[i] * 10 + (ch - '0');
    }
    for (at[0]..@min(cases.len, at[0] + at[1])) |k| one(k);
}
"""


class Zig(Language):
    name = "zig"
    suffixes = (".zig",)
    needs = ("zig",)
    file = "unit.json"
    int_range = (-(2 ** 31), 2 ** 31 - 1)

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        out = []
        m = code(text)
        levels = nesting(m)
        for f in FUNCTION.finditer(m):
            _, _, path = around(levels, f.start(1))
            end = closing(m, f.end() - 1, "()")
            body = self.body(m, end) if end else None
            if path is None or body is None:
                continue            # local to a function, or a prototype
            ret = re.sub(r"\s+", " ", m[end:body]).strip()
            params, reasons = [], []
            for k, part in enumerate(split(m[f.end():end - 1])):
                p = re.match(r"^((?:comptime|noalias)\s+)?([A-Za-z_]\w*)\s*:\s*(.+)$", part, re.S)
                if not p:
                    reasons.append("a variadic argument" if part.startswith("...") else "parameter %d (not read)" % (k + 1))
                    continue
                name, t = p.group(2), p.group(3).strip()
                why = "comptime: a generic function" if (p.group(1) or "").startswith("comptime") else unsupported(t)
                if name == "_":
                    why = why or "a parameter without a name"
                if name == "result":
                    why = why or "its name is the word for the result in a contract"
                params.append(("%s (%s)" % (name, why), None) if why else (name, t))
            if path:
                reasons.append("%s (a function inside a container is not called in this version)" % ".".join(path + [f.group(1)]))
            if re.search(r"(?:^|[!?])\s*(?:type|noreturn)$", ret):
                reasons.append("the result (%s)" % ret)
            out.append({"name": ".".join(path + [f.group(1)]), "line": m.count("\n", 0, f.start(1)) + 1,
                        "params": [(r, None) for r in reasons] + params, "ret": ret})
        return out

    @staticmethod
    def body(m, at):
        """The position of the brace that opens the body, after the return type."""
        i = at
        while i < len(m):
            if m[i] == "(":
                i = closing(m, i, "()") or len(m)
                continue
            if m[i] == ";":
                return None
            if m[i] == "{":
                if not (re.search(r"\berror\s*$", m[at:i]) or CONTAINER.search(m[at:i])):
                    return i
                i = closing(m, i, "{}") or len(m)
                continue
            i += 1
        return None

    def kind(self, t):
        t = t.strip()
        if unsupported(t):
            return None
        if int_type(t):
            return "int"
        if t in ("bool", "f64"):
            return {"bool": "bool", "f64": "float"}[t]
        m = SLICE.match(t)
        if m and m.group(1) and m.group(2).strip() == "u8":
            return "str"
        return "list:" + self.kind((m or ARRAY.match(t)).group(2))

    # --- values ------------------------------------------------------------------------
    def fitted(self, v, t, spare):
        """A generated value moved into the declared type."""
        t = t.strip()
        r = int_type(t)
        if r:
            return min(r[1], max(r[0], -v if v < 0 and r[0] == 0 else v))
        if self.kind(t) in ("bool", "float", "str"):
            return v
        array = ARRAY.match(t)
        inner = (array or SLICE.match(t)).group(2)
        items = list(v)
        if array:
            n = int(array.group(1))
            rng = random.Random(repr(v))
            items = (items + [rng.choice(spare) for _ in range(n - len(items)) if spare])[:n]
        ordered_ = all(isinstance(x, (int, float)) for x in items) and v == sorted(v)
        items = [self.fitted(x, inner, ()) for x in items]
        return sorted(items) if ordered_ else items

    def literal_of(self, v, t):
        """A Zig literal of the declared type; Unreadable when the value is not one of it."""
        t = t.strip()
        kind, r = self.kind(t), int_type(t)
        if r:
            if type(v) is not int or not r[0] <= v <= r[1]:
                raise Unreadable("a value outside the type %s" % t)
            return str(v)
        if kind == "bool":
            if not isinstance(v, bool):
                raise Unreadable("a value that is not a boolean")
            return "true" if v else "false"
        if kind == "float":
            if type(v) not in (int, float):
                raise Unreadable("a value that is not a number")
            return "@bitCast(@as(u64, 0x%016x))" % struct.unpack(">Q", struct.pack(">d", float(v)))[0]
        if kind == "str":
            if not isinstance(v, str):
                raise Unreadable("a value that is not a string")
            try:
                return '"%s"' % "".join(chr(b) if 32 <= b < 127 and b not in (34, 92) else "\\x%02x" % b
                                        for b in v.encode("utf-8"))
            except UnicodeEncodeError:
                raise Unreadable("a string that is not text")
        if not isinstance(v, (list, tuple)):
            raise Unreadable("a value that is not a list")
        array = ARRAY.match(t)
        if array and len(v) != int(array.group(1)):
            raise Unreadable("a list of another length than %s" % t)
        inner = (array or SLICE.match(t)).group(2)
        return "%s{%s}" % ("." if array else "&.", ", ".join(self.literal_of(x, inner) for x in v))

    def as_kind(self, v, kind):
        if kind == "float":
            return float(v)
        return [self.as_kind(x, kind[5:]) for x in v] if kind.startswith("list:") else v

    def expr(self, n, params, bound=(), old=False):
        """A clause is not printed as Zig. It is checked to be one `evaluate` knows and handed on as
        text; `run` evaluates it exactly."""
        n = Spelling().visit(n)
        check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        why = gate(source)
        if why:
            raise Unreadable("not run on generated inputs: %s" % why)
        params = [p for p, _ in fn["params"]]
        types = [t for _, t in fn["params"]]
        trees = [ast.parse(t, mode="eval").body for t in requires]
        generated = len(cases) >= 6         # fewer are inputs given to be confirmed: those are not changed
        spares = [sorted({x for case in cases[:200] for x in case[i]}, key=repr) if ARRAY.match(t.strip()) and kinds[i] in (
            "list:int", "list:bool", "list:float", "list:str") else () for i, t in enumerate(types)]
        rows, kept, index = [], [], []
        for i, case in enumerate(cases):
            if generated:
                # in place: the core reports this same list as the input of a failure
                case[:] = [self.fitted(v, t, s) for v, t, s in zip(case, types, spares)]
            try:
                row = "    .{ %s }," % ", ".join(".a%d = %s" % (j, self.literal_of(v, t)) for j, (v, t) in enumerate(zip(case, types)))
                values = [self.as_kind(v, k) for v, k in zip(case, kinds)]
            except Unreadable:
                continue
            seen = dict(zip(params, [clause_value(v, k) for v, k in zip(values, kinds)]))
            try:
                if not all(truth(evaluate(t, {"now": seen, "old": seen})) for t in trees):
                    continue
            except (NoValue, RecursionError):
                continue
            rows.append(row)
            kept.append(values)
            index.append(i)
            if len(rows) >= (ROWS if params else 1):
                break
        if not rows:
            raise Unreadable("no input that fits the declared types satisfied the requires clauses")
        fields, buffers, copies, args = [], [], [], []
        for j, t in enumerate(types):
            t, m = t.strip(), SLICE.match(t.strip())
            if m and not m.group(1):
                size = max(1, max(len(case[j]) for case in kept))
                fields.append("a%d: []const %s" % (j, m.group(2)))
                buffers.append("var m%d: [%d]%s = undefined;\n" % (j, size, m.group(2)))
                copies.append("    @memcpy(m%d[0..c.a%d.len], c.a%d);\n" % (j, j, j))
                args.append("@as(%s, m%d[0..c.a%d.len])" % (t, j, j))
            else:
                fields.append("a%d: %s" % (j, t))
                args.append("c.a%d" % j)
        main = MAIN % {"fields": ", ".join(fields), "rows": "\n".join(rows), "buffers": "".join(buffers),
                       "copies": "".join(copies), "args": ", ".join(args),
                       "call": ", ".join("args[%d]" % j for j in range(len(args)))}
        return json.dumps({"params": params, "kinds": kinds, "ensures": list(ensures), "cases": kept, "index": index,
                           "text": bool(re.search(r"\]\s*(?:const\s+)?u8$", fn["ret"] or "")),
                           "main.zig": main, "source.zig": source + "\npub const ap_target = %s;\n" % fn["name"]})

    def command(self, path, work):
        from ..backends import find_tool
        zig = os.path.realpath(find_tool("zig") or "zig")
        return [([sys.executable, "-I", os.path.abspath(__file__), path, zig], BUILD + TOTAL + 3 * LIMIT)]


LANGUAGE = Zig()
