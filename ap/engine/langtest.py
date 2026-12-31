"""Testing a function against its contract in languages that have no proof method here.

One core, one small plug-in per language. The core reads the function's signature, makes inputs
from the parameter types, prints the contract clauses as code of that language, and writes a
harness: the source file as it is, the inputs as literals, and a loop that keeps the inputs
satisfying `requires`, calls the real function and evaluates each `ensures` clause. The harness
is compiled and run by the language's own tools. Its answer is one line of JSON.

This is testing. Passing is reported as "tested", never as a proof; a failure is an input on
which the real function broke its contract, and is reported with that input.

A plug-in is a subclass of `Language`; see `TypeScript` for the reference.
"""
import ast
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import tempfile

from . import js_source, names, procs, spec as spec_lang


class Unreadable(Exception):
    pass


def c_ops(text):
    lit = re.compile(r'"(?:[^"\\]|\\.)*"' + r"|'(?:[^'\\]|\\.)*'")

    def outside(t):
        t = re.sub(r"\b([A-Za-z_]\w*)\.(?:len\(\)|length\b(?!\s*\())", r"len(\1)", t)
        t = t.replace("!==", "!=").replace("===", "==")
        t = names.SUFFIX.sub(lambda m: m[1] or m[2], t)
        t = re.sub(r"&&", " and ", t)
        t = re.sub(r"\|\|", " or ", t)
        t = re.sub(r"!(?!=)", " not ", t)
        return re.sub(r"\bfalse\b", "False", re.sub(r"\btrue\b", "True", t))
    # a string or character literal is part of the claim: nothing inside one is rewritten
    out, at = [], 0
    for m in lit.finditer(text):
        out += [outside(text[at:m.start()]), m.group(0)]
        at = m.end()
    return "".join(out) + outside(text[at:])


LIKE_C = ("c", "cpp", "java", "rust")       # where `/` and `%` in a clause are the language's own


def native(text):
    from .universal import c_ops as read
    return read(text)


def clause_tree(text):
    t = c_ops(text.strip()).strip()     # `!a` becomes ` not a`
    if "==>" in t:
        a, b = t.split("==>", 1)
        t = "implies((%s), (%s))" % (a, b)
    try:
        return ast.parse(t, mode="eval").body
    except SyntaxError:
        raise Unreadable("not an expression of the clause language")


def make(kind, rng, pool):
    """A value of a kind: int, bool, str, float, or list:<kind>. Small values are most likely."""
    if kind == "bool":
        return rng.random() < 0.5
    if kind == "int":
        r = rng.random()
        if r < 0.5:
            return rng.randint(-4, 6)
        if r < 0.75 and pool:
            return rng.choice(pool) + rng.choice((-1, 0, 0, 1))
        if r < 0.95:
            return rng.randint(-100, 100)
        v = rng.choice((-1, 1)) * rng.choice((1000, 46341, 2 ** 31 - 1))
        return -2 ** 31 if v == 1 - 2 ** 31 else v          # the smallest one is the one without an opposite
    if kind == "float":
        return rng.choice((0.0, 1.0, -1.0, 0.5, 2.5, -3.25, float(rng.randint(-50, 50))))
    if kind == "str":
        return "".join(rng.choice("ab0 9A-z.") for _ in range(
            rng.choice((0, 1, 1, 2, 3, 4, 6)) if rng.random() < 0.95 else rng.randint(7, 40)))
    if kind.startswith("list:"):
        items = [make(kind[5:], rng, pool) for _ in range(
            rng.choice((0, 1, 1, 2, 3, 4, 5, 7)) if rng.random() < 0.93 or ":" in kind[5:] else rng.randint(8, 40))]
        r = rng.random()
        if kind[5:] in ("int", "str", "float"):
            if r < 0.3:
                items = sorted(items)
            elif r < 0.4:
                items = sorted(set(items))
            elif r < 0.45 and items:
                items = [items[0]] * len(items)
        return items
    raise Unreadable("no generator for %s" % kind)


class Language:
    """What the core needs to know about one language. Override the class attributes and the
    methods marked for it; everything else has a C-like default."""
    name = ""
    suffixes = ()
    needs = ()                  # programs that must be on the PATH
    refuse = ()                 # regular expressions: a file matching one is not run on generated inputs
    cuts = False                # `alone` cuts the function out: what else is in the file does not matter
    refuse_part = ()            # the same for what `alone` leaves of the file
    tells = False               # its harness writes `ap_case N` to stderr before it runs case N
    throws = False              # its harness checks the raises clauses in fn["raises"]
    file = "unit.txt"           # the harness file name
    int_range = (-(2 ** 31), 2 ** 31 - 1)

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        """[{"name", "line", "params": [(name, type text)], "ret": type text or None}]"""
        raise NotImplementedError

    def kind(self, type_text):
        """The generator kind of a declared type, or None when values of it cannot be made."""
        raise NotImplementedError

    def alone(self, text, name, strict=True):
        """The part of the file that is run to test the function; Unreadable says why it cannot be run."""
        return text

    def guarded(self, whole, name):
        return ""

    def make(self, kind, rng, pool):
        return make(kind, rng, pool)

    def shown(self, v):
        """A generated value for the report (JSON)."""
        return v

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        if kind == "bool":
            return "true" if v else "false"
        if kind in ("int", "float"):
            return repr(v) if v >= 0 else "(%r)" % v
        if kind == "str":
            return json.dumps(v)
        return self.list_literal([self.literal(x, kind[5:]) for x in v], kind)

    def list_literal(self, items, kind):
        return "[%s]" % ", ".join(items)

    def length(self, x):
        return "%s.length" % x

    def index(self, x, i):
        return "%s[%s]" % (x, i)

    def equal(self, a, b, negate=False):
        return "(%s %s %s)" % (a, "!=" if negate else "==", b)

    def forall(self, var, lo, hi, body, every=True):
        raise Unreadable("quantifiers are not printed for %s" % self.name)

    def each(self, var, xs, body, every=True):
        raise Unreadable("quantifiers are not printed for %s" % self.name)

    def call(self, f, args):
        """abs, min, max, fdiv, fmod, tdiv, rem on integers."""
        raise Unreadable("%s is not printed for %s" % (f, self.name))

    def ternary(self, c, a, b):
        return "(%s ? %s : %s)" % (c, a, b)

    def old_name(self, p):
        return "old_" + p

    def expr(self, n, params, bound=(), old=False):
        go = lambda x, b=bound, o=old: self.expr(x, params, b, o)
        if isinstance(n, ast.Constant):
            if type(n.value) in (bool, int, str, float):
                return self.literal(n.value, {bool: "bool", int: "int", str: "str", float: "float"}[type(n.value)])
            raise Unreadable("a constant of another kind")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return n.id
            if n.id == "result":
                return "result"
            if n.id in params:
                return self.old_name(n.id) if old else n.id
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(go(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % go(n.operand)
            if isinstance(n.op, ast.USub):
                return "(-%s)" % go(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = go(n.left), go(n.right)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b)
            if isinstance(n.op, ast.FloorDiv):
                return self.call("fdiv", [a, b])
            if isinstance(n.op, ast.Mod):
                return self.call("fmod", [a, b])
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    parts.append(self.equal(a, b, isinstance(op, ast.NotEq)))
                elif type(op) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    parts.append("(%s %s %s)" % (a, {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}[type(op)], b))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.Subscript):
            return self.index(go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return self.ternary(go(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                return self.length(go(a[0]))
            if f == "old" and len(a) == 1:
                return self.expr(a[0], params, bound, True)
            if f == "implies" and len(a) == 2:
                return "(!%s || %s)" % (go(a[0]), go(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                inner = bound + (a[0].id,)
                return self.forall(a[0].id, go(a[1]), go(a[2]), self.expr(a[3], params, inner, old), f == "forall")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                inner = bound + (g.target.id,)
                body = self.expr(a[0].elt, params, inner, old)
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2):
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return self.forall(g.target.id, lo, go(g.iter.args[-1]), body, f == "all")
                return self.each(g.target.id, go(g.iter), body, f == "all")
            if f in ("abs", "min", "max", "tdiv", "rem"):
                return self.call(f, [go(x) for x in a])
        raise Unreadable("the form %s" % type(n).__name__)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        """The whole program text. `requires` and `ensures` are printed conditions."""
        raise NotImplementedError

    def command(self, path, work):
        """[(argv, timeout seconds), ...]: the last one runs the harness and prints the JSON line."""
        raise NotImplementedError

    def environment(self, work):
        return dict(os.environ)


# Parameter types whose values reach beyond 32 bits, by language: the largest value. The ordinary
# generated integers stay near 32 bits; a sum of two of them never wraps in 64.
WIDE = {
    "go": {"int": 63, "int64": 63}, "kotlin": {"Long": 63}, "swift": {"Int": 63, "Int64": 63}, "scala": {"Long": 63},
    "csharp": {"long": 63, "Int64": 63}, "dart": {"int": 63}, "php": {"int": 63}, "julia": {"Int": 63, "Int64": 63},
    "haskell": {"Int": 63, "Int64": 63}, "lua": {"integer": 63}, "java": {"long": 63, "Long": 63},
    "rust": {"i64": 63, "isize": 63}, "ocaml": {"int": 62}, "zig": {"i64": 63, "isize": 63}, "fsharp": {"int64": 63, "long": 63},
    "clojure": {"^long": 63, "integer": 63},
}
# Every whole-number type of a language whose generated values are clipped to the declared type, for `near_the_limits`.
SIGNED = lambda n: (-(2 ** (n - 1)), 2 ** (n - 1) - 1)
TYPED = {"rust": dict([("i%d" % n, SIGNED(n)) for n in (8, 16, 32, 64)] + [("u%d" % n, (0, 2 ** n - 1)) for n in (8, 16, 32, 64)] +
                      [("isize", SIGNED(64)), ("usize", (0, 2 ** 64 - 1))]),
         "java": {"int": SIGNED(32), "long": SIGNED(64), "short": SIGNED(16), "byte": SIGNED(8), "Integer": SIGNED(32), "Long": SIGNED(64)}}
LOOPS = re.compile(r"\b(?:for|foreach|while|until|loop|repeat|do|recur|goto|fold\w*|times|upto|iterate)\b")


def repeats(lang, text, fn):
    """Whether the function has a loop or a call of itself."""
    lines = text.split("\n")
    start = max(0, (fn.get("line") or 1) - 1)
    later = [f["line"] - 1 for f in lang.functions(text) if (f.get("line") or 0) - 1 > start]
    body = "\n".join(lines[start:min(later) if later else len(lines)])
    own = re.escape(fn["name"].split(".")[-1])
    before = r"[\w-]" if lang.name == "clojure" else r"\w"        # there `-` can be part of a name
    uses = [m.start() for m in re.finditer(r"(?<!%s)%s(?!\w)" % (before, own), body)]
    heads = [u for u in uses if u == 0 or body[u - 1] == "\n"]        # Haskell: a signature and equations
    return bool(LOOPS.search(body)) or len(uses) - len(heads) > (0 if heads else 1)


def the_ends(kinds, cases, low, high, most=24):
    """Cases with the smallest and the largest number: each parameter alone, the others as in an ordinary case, and together."""
    values = {"int": (low, high), "list:int": ([low], [high], [high, low], [high, high])}
    at = [i for i, k in enumerate(kinds) if k in values]
    out = [cases[n % len(cases)][:i] + [v] + cases[n % len(cases)][i + 1:] for n, (i, v) in enumerate((i, v) for i in at for v in values[kinds[i]])]
    if 1 < len(at) <= 4:
        for n, vs in enumerate(itertools.product(*(values[kinds[i]][:2] for i in at))):
            case = list(cases[n % len(cases)])
            for i, v in zip(at, vs):
                case[i] = v
            out.append(case)
    return out[:most]


def at_the_limits(lang, text, fn, kinds, seed, wanted=24):
    """Cases with some 64-bit parameters near their type's limits, or None. Not for a function
    with a loop or a call of itself: counting to 2^63 does not end."""
    limits = [WIDE.get(lang.name, {}).get("".join((t or "").split())) for _, t in fn["params"]]
    if not any(limits):
        return None
    if repeats(lang, text, fn):
        return None
    rng, out = random.Random(seed), []
    for _ in range(wanted):
        case = []
        for k, bits in zip(kinds, limits):
            if bits and rng.random() < 0.75:
                top = 2 ** bits - 1
                case.append(rng.choice((top, top - 1, top // 2 + 1, -top - 1, -top, -(top // 2) - 2)))
            else:
                v = make(k, rng, [])
                case.append(max(lang.int_range[0], min(lang.int_range[1], v)) if k == "int" else v)
        if all(not k.startswith("list:") or lang.name not in ("rust", "zig") for k in kinds):
            out.append(case)
    return out or None


def numbers(text):
    """The whole numbers written in a file, whatever their size, digits in groups and hexadecimal ones too."""
    found = {int(x.replace("_", ""), 0) for x in re.findall(r"(?<![\w.])(?:0[xX][0-9a-fA-F_]+|[1-9][0-9_]*|0)(?=(?:[uUlL]+|[iu](?:8|16|32|64|128|size))?(?![\w.]))", text)}
    return sorted(found)[:60] or [0]


def stated(spec, name, lo, hi):
    """The range that the requires clauses give a number by comparing it with written numbers. Only a hint for where to look: the harness checks every clause."""
    def value(n):
        try:
            v = ast.literal_eval(n)
            return v if type(v) is int else None
        except ValueError:
            return None
    for t in (spec or {}).get("requires", []):
        try:
            parts = [clause_tree(native(t))]
        except Unreadable:
            continue
        while parts:
            n = parts.pop()
            if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
                parts += n.values
            elif isinstance(n, ast.Compare):
                row = [n.left] + n.comparators
                for a, op, b in zip(row, n.ops, row[1:]):
                    less, strict = isinstance(op, (ast.Lt, ast.LtE)), isinstance(op, (ast.Lt, ast.Gt))
                    if not less and not isinstance(op, (ast.Gt, ast.GtE)):
                        continue
                    a, b = (a, b) if less else (b, a)       # a <= b
                    if isinstance(b, ast.Name) and b.id == name and value(a) is not None:
                        lo = max(lo, value(a) + strict)
                    if isinstance(a, ast.Name) and a.id == name and value(b) is not None:
                        hi = min(hi, value(b) - strict)
    return lo, hi


def near_the_limits(lang, text, fn, kinds, seed, spec=None, wanted=400):
    """Cases with numbers around the limits of the declared types, around the numbers written in the file and around each other, or None."""
    table = TYPED.get(lang.name)
    if not table or any(k not in ("int", "bool", "list:int") for k in kinds) or not any("int" in k for k in kinds):
        return None
    ranges = []
    for (p, t), k in zip(fn["params"], kinds):
        words = [w for w in re.findall(r"\w+", t or "") if w in table]
        if "int" in k and len(words) != 1:
            return None
        ranges.append(None if "int" not in k else table[words[0]] if k != "int" else stated(spec, p, *table[words[0]]))
        if ranges[-1] and ranges[-1][0] > ranges[-1][1]:
            return None
    rng, near, out = random.Random(seed), numbers(text), []

    def one(lo, hi, before):
        base = lambda: rng.choice((rng.choice(near), rng.choice(near), 2 ** rng.randrange(0, 65), -(2 ** rng.randrange(0, 64)), 10 ** rng.randrange(0, 20), lo, hi, hi // 2, lo // 2, 0)) + rng.choice((0, 0, 0, 1, -1, 2, -2))
        r = rng.random()
        v = (rng.choice(before) + rng.choice((0, 0, 0, 1, -1)) if before and r < 0.2 else base() - rng.choice(before) if before and r < 0.35 else
             rng.randint(lo, hi) if r > 0.95 else rng.randint(-20, 200) if r > 0.85 else base())
        return v if lo <= v <= hi else rng.choice((lo, hi, min(hi, max(lo, 0)), min(hi, max(lo, 1)), rng.randint(lo, hi)))
    for _ in range(wanted):
        case, before = [], []
        for k, r in zip(kinds, ranges):
            if k == "bool":
                case.append(rng.random() < 0.5)
                continue
            made = [one(*r, before) for _ in range(1 if k == "int" else rng.choice((0, 1, 1, 2, 3, 4, 8)))]
            if k != "int" and made:
                made = [made[0]] * len(made) if rng.random() < 0.2 else sorted(made) if rng.random() < 0.5 else made
            before += made
            case.append(made[0] if k == "int" else made)
        out.append(case)
    return out


def test(lang, text, name, spec, wanted=200, seed=20261228, given=None):
    """What `run_cases` finds on generated inputs; if nothing fails, a small second batch at the limits of 64-bit parameters and
    a third one near the limits of the declared types. Only a failure of the later batches changes the answer."""
    got = run_cases(lang, text, name, spec, wanted, seed, given)
    died = got.pop("died", False) or got.get("big") or got.get("slow")
    if given is None and died and not got.get("failure"):       # perhaps it reserves as much memory as a number says
        plain = run_cases(lang, text, name, spec, wanted, seed, None, ends=False)
        plain.pop("died", None)
        got = plain if plain.get("ran") else got
    if given is not None or got.get("failure") or not got.get("ran"):
        return got
    fn = next(f for f in lang.functions(text) if f["name"] == name)
    kinds = kinds_of(lang, fn)
    cases = at_the_limits(lang, text, fn, kinds, seed) if all(k and not k.startswith(("go:", "rs:")) for k in kinds) else None
    if cases:
        more = run_cases(lang, text, name, spec, wanted, seed, cases)
        if more.get("failure"):
            return dict(more, unread=got["unread"])
    cases = near_the_limits(lang, text, fn, kinds, seed, spec)
    if cases:
        more = run_cases(lang, text, name, spec, wanted, seed, cases, seconds=5)
        if more.get("failure"):
            return dict(more, unread=got["unread"])
    return got


def kinds_of(lang, fn):
    """The generator kind of each parameter: by its declared type, or as the reader of the file found it (`fn["kinds"]`)."""
    known = fn.get("kinds") or [None] * len(fn["params"])
    return [(lang.kind(t) if t else None) or k for (_, t), k in zip(fn["params"], known)]


def run_cases(lang, text, name, spec, wanted, seed, given, ends=True, seconds=None):
    """`one_run`, again without an input that used up the memory or the time (`lang.tells`: the harness says on which input it is).
    Such an input is counted: nothing is known about it."""
    left_out, big, slow = set(), 0, 0
    while True:
        got = one_run(lang, text, name, spec, wanted, seed, given, left_out, ends, seconds)
        at = got.pop("stuck", None)
        if at is None or given is not None or len(left_out) >= 3:
            break
        left_out.add(at[0])
        big, slow = big + (at[1] == "memory"), slow + (at[1] == "time")
        if slow > 1:
            break
    if not got.get("skipped"):
        got.update({k: v for k, v in (("big", big), ("slow", slow)) if v})
    return got


def one_run(lang, text, name, spec, wanted, seed, given, left_out=(), ends=True, seconds=None):
    """{"ran": n, "failure": {...} or None, "unread": [...]} or {"skipped": reason}.
    `given` is a list of cases to run in place of generated ones (a tool's counterexample to
    confirm on the real function).

    The harness may add "held": [n0, n1, ...], how often each ensures clause was evaluated and
    held. A clause that was never evaluated is then reported as not evaluated, not as held."""
    from .backends import find_tool
    missing = [p for p in lang.needs if not find_tool(p)]
    if missing:
        return {"skipped": "%s is not installed" % ", ".join(missing)}
    for pattern in () if lang.cuts else lang.refuse:
        m = re.search(pattern, text, re.M)
        if m:
            return {"skipped": "not run on generated inputs: the file uses %s" % m.group(0).strip()[:40]}
    try:
        fn = next((f for f in lang.functions(text) if f["name"] == name), None)
    except Exception as e:
        return {"skipped": "the file could not be read: %s" % str(e)[:80]}
    if fn is None:
        return {"skipped": "the function was not found by the signature reader"}
    if fn.get("cannot"):
        return {"skipped": "not run on generated inputs: it is %s" % fn["cannot"]}
    kinds = kinds_of(lang, fn)
    if any(k is None for k in kinds):
        bad = [p for (p, _), k in zip(fn["params"], kinds) if k is None]
        untyped = [p for p, t in fn["params"] if t is None and p in fn.get("untyped", ())]
        if untyped:
            return {"skipped": "no type is given for %s%s" % (", ".join(untyped), "" if lang.name != "javascript" else
                                                              " (a comment line such as `@param {number} %s` gives one)" % untyped[0])}
        return {"skipped": "no values can be made for the type of %s" % ", ".join(bad)}
    params = [p for p, _ in fn["params"]]
    if "result" in params:
        return {"skipped": "a parameter is named result, which in a contract is the returned value"}
    unread, requires, ensures = [], [], []
    for kind_, into in (("requires", requires), ("ensures", ensures)):
        for t in (spec or {}).get(kind_, []):
            try:
                if kind_ == "requires" and re.match(r"^\s*separate\(", t):
                    continue            # generated inputs are always separate objects
                into.append((t, lang.expr(clause_tree(native(t) if lang.name in LIKE_C else t), params)))
            except Unreadable:
                unread.append("%s: %s" % (kind_, t))
    raises = []
    for key, t in ((spec or {}).get("raises") or {}).items():
        said = "raises %s: %s" % (key.split(":", 1)[-1], t)
        try:
            if not lang.throws or not re.fullmatch(r"[A-Za-z_$][\w$]*", key.split(":", 1)[-1]):
                raise Unreadable("a raises clause")
            raises.append((said, key.split(":", 1)[-1], lang.expr(clause_tree(t), params)))
        except Unreadable:
            unread.append(said)
    if raises:
        fn = dict(fn, raises=[(e, c) for _, e, c in raises])
    if any(u.startswith("requires") for u in unread):
        # an unread requires clause cannot be tested around: inputs it excludes would be run
        return {"skipped": "a requires clause could not be written in %s: %s" % (
            lang.name, "; ".join(u for u in unread if u.startswith("requires")))}
    rng = random.Random(seed)
    pool = sorted({int(x) for x in re.findall(r"(?<![\w.])\d{1,6}(?![\w.])", text)})[:40]
    lo, hi = lang.int_range

    def fit(v, kind):
        if kind.startswith(("js:", "go:", "rs:")):
            return v
        if kind == "int":
            return max(lo, min(hi, v))
        return [fit(x, kind[5:]) for x in v] if kind.startswith("list:") else v
    try:
        whole, text = text, lang.alone(text, name, False)
        fn = dict(fn, guard=lang.guarded(whole, name), **({"seconds": seconds} if seconds else {}))
    except Unreadable as e:
        return {"skipped": "not run on generated inputs: %s" % e}
    for pattern in lang.refuse_part:
        m = re.search(pattern, text, re.M)
        if m:
            return {"skipped": "not run on generated inputs: it uses %s" % m.group(0).strip()[:40]}
    cases = given if given is not None else [[fit(lang.make(k, rng, pool), k) for k in kinds] for _ in range(wanted * 6)]
    if given is None and ends and not repeats(lang, whole, fn):       # counting to 2^31 takes too long; some generated cases do it anyway
        cases[60:60] = the_ends(kinds, cases, lo, hi)        # after ordinary ones: a small input that fails is easier to read
    cases = [c for k, c in enumerate(cases) if k not in left_out] if left_out else cases
    if lang.name in ("c", "cpp"):       # the printed clauses are read by the same compiler as the file
        why = names.reason(text, lang.name)
        if why:
            return {"skipped": "not run on generated inputs: " + why}
    try:
        program = lang.harness(text, fn, cases, kinds, [c for _, c in requires], [c for _, c in ensures])
    except Unreadable as e:
        return {"skipped": "no test program can be written for this function: %s" % e}
    with tempfile.TemporaryDirectory() as work:
        work = os.path.realpath(work)
        path = os.path.join(work, lang.file)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(program)
        out = None
        steps = lang.command(path, work)
        for argv, limit in steps:
            try:
                r = procs.run(argv, limit, work, lang.environment(work))
            except subprocess.TimeoutExpired as e:
                return dict(stuck(lang, e.stderr, "time", params, cases, left_out),
                            skipped="the test program did not finish in %d seconds%s" % (limit, on_input(lang, e.stderr, params, cases)), died=argv is steps[-1][0])
            if r.returncode != 0:
                rows = [x for x in (r.stderr or r.stdout).strip().split("\n") if x.strip()]
                told = [x for x in rows if x.startswith("not tested:")]
                if told:        # the harness's own statement of why nothing can be concluded
                    return {"skipped": told[-1][len("not tested:"):].strip()[:300]}
                if "heap out of memory" in r.stderr:
                    return dict(stuck(lang, r.stderr, "memory", params, cases, left_out), skipped="it used all the memory it was given%s" % (
                        on_input(lang, r.stderr, params, cases)), died=True)
                first = [x.replace(work + "/", "") for x in rows if "error" in x.lower()] or rows[-1:]
                return {"skipped": "the test program could not be built or run: %s" % (first[0].strip()[:200] if first else ""), "died": argv is steps[-1][0]}
            out = r.stdout
    line = [x for x in (out or "").strip().split("\n") if x.startswith("{")]
    if not line:
        return {"skipped": "the test program printed no result"}
    got = json.loads(line[-1])
    if got.get("skipped"):
        return {"skipped": str(got["skipped"])[:300]}
    result = {"ran": min(got.get("ran", 0), wanted) if not got.get("failure") else got.get("ran", 0),
              "failure": None, "unread": unread}
    if got.get("threw") and got.get("said"):
        result["threw"] = {"times": got["threw"], "inputs": dict(zip(params, map(lang.shown, cases[got["said"]["case"]]))),
                           "error": got["said"]["error"][:160]}
    held, clauses = got.get("held"), ["ensures: " + t for t, _ in ensures] + [t for t, _, _ in raises]
    if isinstance(held, list) and len(held) == len(clauses):
        unread += ["%s (could not be evaluated on any input)" % clauses[j] for j, n in enumerate(held) if not n]
    f = got.get("failure")
    if f:
        case = cases[f["case"]]
        result["failure"] = {"inputs": dict(zip(params, map(lang.shown, case))),
                             "outcome": f["outcome"] if f["clause"] < 0 or f.get("thrown") else "returns %s" % f["outcome"],
                             "clause": None if f["clause"] < 0 else ensures[f["clause"]][0] if f["clause"] < len(ensures) else
                             clauses[f["clause"]]}
    return result


def last_case(lang, stderr, cases):
    said = stderr.decode("utf-8", "replace") if isinstance(stderr, bytes) else stderr or ""
    at = re.findall(r"(?m)^ap_case (\d+)$", said) if lang.tells else []
    return int(at[-1]) if at and int(at[-1]) < len(cases) else None


def on_input(lang, stderr, params, cases):
    k = last_case(lang, stderr, cases)
    return "" if k is None else ", with " + ", ".join("%s=%s" % (p, json.dumps(lang.shown(v))[:80]) for p, v in zip(params, cases[k]))


def stuck(lang, stderr, what, params, cases, left_out):
    """{"stuck": (its number among all generated cases, what)} when the harness said on which case it was."""
    k = last_case(lang, stderr, cases)
    if k is None:
        return {}
    for gone in sorted(left_out):       # the number before the others were taken out
        k += gone <= k
    return {"stuck": (k, what)}


# ---------------------------------------------------------------- TypeScript and JavaScript

class TypeScript(Language):
    """The function is run with what it uses and nothing else of its file (js_source.File.needed)."""
    name = "typescript"
    suffixes = (".ts", ".mts", ".cts")
    needs = ("node",)
    throws = tells = True
    file = "unit.ts"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # nothing that reaches outside the function is run on generated inputs
    refuse_part = (r"\bimport\b", r"\brequire\s*\(", r"\bfetch\s*\(", r"\beval\s*\(", r"\bFunction\s*\(",
                   r"\bglobalThis\b", r"\bglobal\b", r"\bDate\b", r"Math\.random", r"\bsetTimeout\b", r"\bsetInterval\b", r"\bawait\b",
                   r"\bXMLHttpRequest\b", r"\bWebSocket\b", r"\bprocess\b", r"\bqueueMicrotask\b", r"\bsetImmediate\b", r"\bPromise\b",
                   r"\.\s*constructor\b", r"\[\s*[\"'`]constructor", r"\bap_\w+", r"\\u(?:00[0-7]|\{0*[0-7]?[0-9a-fA-F]\})",
                   r"\b(?:document|window|localStorage|sessionStorage|crypto|performance)\b(?!\s*[:=])")

    def functions(self, text):
        try:
            file = js_source.File(text)
        except js_source.Unclear as e:
            raise ValueError("the file could not be split into its statements: %s" % e)
        out = []
        for p in file.parts:
            fn = p.get("fn")
            if p["kind"] != "function" or not fn:
                continue
            params, untyped, cannot = [], [], fn["cannot"]
            for name, t, optional in fn["params"]:
                t = t or self.jsdoc(text, p["span"][0], name)
                if not t:
                    untyped.append(name)
                if t and t.endswith("="):           # JSDoc: {number=}
                    t, optional = t[:-1], True
                tree = file.tree(t, fn["generic"]) if t else None
                if t and tree is None and optional:
                    tree = "undef"                  # left out in every call
                elif tree is not None and optional:
                    tree = ["union", [tree, tree, tree, "undef"]]
                kind = self.flat(tree)
                params.append((name, None if cannot or tree is None else kind or "js:" + json.dumps(tree)))
            if cannot and not params:
                params = [("()", None)]             # no tool may take it for a function that can be called and judged
            ret = file.tree(fn["ret"], fn["generic"]) if fn["ret"] else None
            out.append({"name": p["names"][0], "line": file.line(p), "params": params, "cannot": cannot, "untyped": untyped,
                        "ret": None if ret is None else self.flat(ret) or "js:" + json.dumps(ret), "written_ret": fn["ret"]})
        return out

    @classmethod
    def flat(cls, tree):
        """The kind of the core for a plain type or a list of such, else None."""
        if tree in ("int", "bool", "str"):
            return tree
        if isinstance(tree, list) and tree[0] == "list":
            inner = cls.flat(tree[1])
            return "list:" + inner if inner else None
        return None

    @staticmethod
    def jsdoc(text, at, param):
        """The type from `@param {type} name` in the comment above the function, for plain JavaScript."""
        lead = text[:at].rstrip().split("\n")
        block = []
        while lead and re.match(r"^\s*(/\*\*|\*|\*/|//)", lead[-1]):
            block.append(lead.pop())
        for row in block:
            m = re.search(r"@param\s*\{((?:[^{}]|\{[^{}]*\})+)\}\s*\[?%s(?![\w$])" % re.escape(param), row)
            if m:
                t = m.group(1).strip()
                t = "%s | null" % t[1:] if t.startswith("?") else t.lstrip("!")
                return t + "=" if re.search(r"\}\s*\[", m.group(0)) and not t.endswith("=") else t
        return None

    def kind(self, t):
        """`functions` gives the kinds themselves; a type as it is written is read too."""
        t = t.strip()
        if t.startswith("js:") or re.fullmatch(r"(?:list:)*(?:int|bool|str)", t):
            return t
        try:
            tree = js_source.File("").tree(t)
        except js_source.Unclear:
            return None
        return None if tree is None else self.flat(tree) or "js:" + json.dumps(tree)

    def make(self, kind, rng, pool):
        if not kind.startswith("js:"):
            return make(kind, rng, pool)
        lo, hi = self.int_range
        return js_source.make(json.loads(kind[3:]), rng, lambda k: max(lo, min(hi, make(k, rng, pool))) if k == "int" else make(k, rng, pool))

    def literal(self, v, kind):
        return js_source.literal(v) if kind.startswith("js:") else Language.literal(self, v, kind)

    def shown(self, v):
        return js_source.shown(v)

    def alone(self, text, name, strict=True):
        try:
            return js_source.File(text).needed(name, strict)
        except js_source.Unclear as e:
            raise Unreadable(str(e))

    def guarded(self, whole, name):
        """What stops the run, as not tested, when a name that is imported is asked for its value."""
        file = js_source.File(whole)
        file.needed(name)
        return "".join("ap_absent(%s);" % json.dumps(n) for n in sorted(file.absent))

    def expr(self, n, params, bound=(), old=False):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "sum" and len(n.args) == 1:
            return "ap_sum(%s)" % self.expr(n.args[0], params, bound, old)
        if isinstance(n, ast.Attribute) and not n.attr.startswith("_"):
            return "ap_get(%s, %s)" % (self.expr(n.value, params, bound, old), json.dumps(n.attr))
        return Language.expr(self, n, params, bound, old)

    def equal(self, a, b, negate=False):
        return "(%sap_eq(%s, %s))" % ("!" if negate else "", a, b)

    def index(self, x, i):
        # the language answers an index out of range with `undefined`; a clause that reads one has
        # no value, which must not look like a clause that is false
        return "ap_at(%s, %s)" % (x, i)

    def forall(self, var, lo, hi, body, every=True):
        return "ap_%s(%s, %s, (%s) => %s)" % ("all" if every else "any", lo, hi, var, body)

    def each(self, var, xs, body, every=True):
        return "ap_%s(0, %s.length, (ap_k) => ((%s) => %s)(%s[ap_k]))" % ("all" if every else "any", xs, var, body, xs)

    def call(self, f, args):
        if f in ("abs", "min", "max"):
            return "ap_M.%s(%s)" % (f, ", ".join(args))
        return "ap_%s(%s)" % (f, ", ".join(args))

    def typed(self, clause, fn):
        """The clause, false when the function returned something else than its declared type: null >= 0 and "5" > 3 hold in
        JavaScript, and so does any comparison with an object that has a valueOf of its own."""
        kind = self.kind(fn["ret"]) if fn.get("ret") else None
        if not re.search(r"\bresult\b", clause):
            return clause
        if kind and kind.startswith("js:"):         # null >= 0 holds in JavaScript and says nothing here: not evaluated
            return "ap_there(result) && (%s)" % clause
        return "ap_typed(result, %s) && (%s)" % (json.dumps(kind or "any"), clause)

    # Placed before the text of the file: what decides is taken from the language before the file can change it.
    PRELUDE = """
const ap_M = {abs: Math.abs, min: Math.min, max: Math.max, floor: Math.floor, trunc: Math.trunc};
const ap_json = JSON.stringify, ap_isArray = Array.isArray, ap_isInt = Number.isInteger, ap_clone = structuredClone, ap_log = console.log;
const ap_T = [TypeError, RangeError, ReferenceError], ap_text = String, ap_err = console.error, ap_exit = process.exit.bind(process);
const ap_space = globalThis;
const ap_keys = Reflect.ownKeys, ap_look = Reflect.getOwnPropertyDescriptor, ap_is = Object.is;
const ap_owners = [JSON, Math, Reflect, Object, Array, String, Number, Boolean, Map, Set, Symbol, TypeError,
    RangeError, ReferenceError, Error, Object.prototype, Array.prototype, String.prototype, Number.prototype, Boolean.prototype,
    Map.prototype, Set.prototype, Function.prototype, Error.prototype, TypeError.prototype, RangeError.prototype,
    Reflect.getPrototypeOf([][Symbol.iterator]())];
const ap_was = ap_owners.map((o) => ap_keys(o).map((k) => [k, ap_look(o, k)]));
// Did the file change one of the language's own objects? Then neither its clauses nor its result can be judged here.
function ap_changed() {
    for (let i = 0; i < ap_owners.length; i++) {
        if (ap_keys(ap_owners[i]).length !== ap_was[i].length) return true;
        for (let j = 0; j < ap_was[i].length; j++) {
            const now = ap_look(ap_owners[i], ap_was[i][j][0]), was = ap_was[i][j][1];
            if (now === undefined || !ap_is(now.value, was.value) || now.get !== was.get || now.set !== was.set) return true;
        }
    }
    return false;
}
function ap_eq(a, b) {
    if (typeof a !== typeof b) return false;
    if (typeof a !== "object" || a === null || b === null) return a === b;
    if (!ap_isArray(a) || !ap_isArray(b)) throw new ap_T[0]("a clause compares objects");
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (!ap_eq(a[i], b[i])) return false;
    return true;
}
function ap_typed(x, kind) {
    if (kind === "any") return true;
    if (kind === "int") return typeof x === "number";
    if (kind === "bool") return typeof x === "boolean";
    if (kind === "str") return typeof x === "string";
    if (!ap_isArray(x)) return false;
    let inner = "";
    for (let i = 5; i < kind.length; i++) inner += kind[i];
    for (let i = 0; i < x.length; i++) if (!ap_typed(x[i], inner)) return false;
    return true;
}
function ap_there(x) { if (x === null || x === undefined) throw new ap_T[0]("a clause about no value"); return true; }
function ap_get(x, k) {
    if (x === null || x === undefined || typeof x === "object" && ap_look(x, k) === undefined) throw new ap_T[0]("a clause about a field that is not there");
    return x[k];
}
function ap_sum(xs) {
    let s = 0;
    for (let i = 0; i < xs.length; i++) { if (typeof xs[i] !== "number") throw new ap_T[0]("a sum of something else"); s += xs[i]; }
    return s;
}
// An error that the code makes itself (`throw new RangeError(...)`) is its own decision; the engine makes its errors without
// calling the constructor that the code sees.
const ap_own = new WeakSet(), ap_wasOwn = WeakSet.prototype.has.bind(ap_own), ap_toOwn = WeakSet.prototype.add.bind(ap_own);
for (const ap_E of ap_T) {
    const ap_name = ap_E.name, ap_build = Reflect.construct;
    ap_space[ap_name] = new Proxy(ap_E, {
        construct(t, a, n) { const e = ap_build(t, a, n); ap_toOwn(e); return e; },
        apply(t, _, a) { const e = ap_build(t, a); ap_toOwn(e); return e; },
    });
}
function ap_threw(e, name) { return typeof e === "object" && e !== null && ap_text(e.name) === name; }
let ap_threwOwn = 0, ap_said = null;
function ap_absent(name) {
    Object.defineProperty(ap_space, name, {get() { ap_err("not tested: it uses " + name + ", which is imported"); ap_exit(3); }});
}
function ap_wrong(e) { if (typeof e === "object" && e !== null && ap_wasOwn(e)) return false; for (let i = 0; i < 3; i++) if (e instanceof ap_T[i]) return true; return false; }
// A plain copy: a proxy, or an object with functions of its own, has no value that a clause can be asked about.
function ap_value(x) { return typeof x === "object" && x !== null ? ap_clone(x) : x; }
function ap_at(x, i) { if (!ap_isInt(i) || i < 0 || i >= x.length) throw new ap_T[1]("clause index"); return x[i]; }
function ap_all(lo, hi, f) { for (let k = lo; k < hi; k++) { if (!f(k)) return false; } return true; }
function ap_any(lo, hi, f) { for (let k = lo; k < hi; k++) { if (f(k)) return true; } return false; }
function ap_fdiv(a, b) { return ap_M.floor(a / b); }
function ap_fmod(a, b) { return a - b * ap_M.floor(a / b); }
function ap_tdiv(a, b) { return ap_M.trunc(a / b); }
function ap_rem(a, b) { return a - b * ap_M.trunc(a / b); }
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        maybe = [p for (p, _), k in zip(fn["params"], kinds) if k.startswith("js:") and js_source.nullable(json.loads(k[3:]))]
        requires = ["(%s%s)" % ("".join("ap_there(%s) && " % p for p in maybe if re.search(r"(?<![\w$])%s(?![\w$])" % re.escape(p), c)), c)
                    for c in requires]
        rows = ",\n".join("[%s]" % ", ".join(self.literal(v, k) for v, k in zip(case, kinds)) for case in cases)
        take = "".join("    const %s = ap_clone(ap_case[%d]); const %s = ap_clone(ap_case[%d]);\n"
                       % (p, i, self.old_name(p), i) for i, p in enumerate(params))
        checks = "".join(
            "    try { if (%s) ap_held[%d]++; else if (ap_fail === null) ap_fail = {case: ap_i, clause: %d, "
            "outcome: ap_json(result) ?? 'undefined'}; } catch (e) { }\n" % (self.typed(c, fn), j, j) for j, c in enumerate(ensures))
        first = len(ensures)
        before = after = caught = ""
        for j, (name, c) in enumerate(fn.get("raises") or ()):      # E is thrown exactly when the condition holds
            before += "    let ap_due%d: any = null; try { ap_due%d = !!(%s); } catch (e) { }\n" % (j, j, c)
            caught += ("        if (ap_threw(e, %s)) { if (ap_due%d === true) { ap_held[%d]++; continue; }\n"
                       "            if (ap_due%d === false) { ap_fail = {case: ap_i, clause: %d, thrown: true, outcome: ap_text(e)}; continue; } }\n"
                       % (json.dumps(name), j, first + j, j, first + j))
            after += ("    if (ap_due%d === true && ap_fail === null) ap_fail = {case: ap_i, clause: %d, outcome: ap_json(result) ?? 'undefined'};\n"
                      "    if (ap_due%d === false) ap_held[%d]++;\n" % (j, first + j, j, first + j))
        return """%s
%s
const ap_cases: any[][] = [
%s
];
let ap_ran = 0;
const ap_held: number[] = [%s];
let ap_fail: any = null;
for (let ap_i = 0; ap_i < ap_cases.length && ap_fail === null && ap_ran < %d; ap_i++) {
    const ap_case = ap_cases[ap_i];
%s    try { if (!(%s)) continue; } catch (e) { continue; }
    ap_ran++;
    ap_err("ap_case " + ap_i);
    let result: any;
%s    try { result = %s(%s); } catch (e) {
%s        // an error the engine raises is a failure; one the function throws itself is its own decision, and one that says the
        // input is not what a library reads (JSON.parse, new URL) is that of its caller: both are counted and told
        if (ap_wrong(e) && e.code !== "ERR_INVALID_URL") ap_fail = {case: ap_i, clause: -1, outcome: ap_text(e)};
        else { ap_threwOwn++; if (ap_said === null) { try { ap_said = {case: ap_i, error: ap_text(e)}; } catch (x) { } } }
        continue;
    }
    try { result = ap_value(result); } catch (e) { continue; }
%s%s}
if (ap_changed()) { ap_err("not tested: the file changes the language's own objects"); ap_exit(3); }
ap_log(ap_json({ran: ap_ran, failure: ap_fail, held: ap_held, threw: ap_threwOwn, said: ap_said}));
""" % (self.PRELUDE + fn.get("guard", ""), source, rows, ", ".join("0" for _ in range(first + len(fn.get("raises") or ()))), 200, take, " && ".join(requires) or "true",
       before, fn["name"], ", ".join(params), caught, checks, after)

    def command(self, path, work):
        # the permission model: no file writes, no child processes, no network modules, reads in its folder only
        real = os.path.realpath(work)
        return [(["node", "--max-old-space-size=1024", "--permission", "--allow-fs-read=" + real, "--no-warnings",
                  os.path.join(real, os.path.basename(path))], 15)]


class JavaScript(TypeScript):
    name = "javascript"
    suffixes = (".js", ".mjs", ".cjs")
    file = "unit.mjs"

    def harness(self, source, fn, cases, kinds, requires, ensures):
        text = TypeScript.harness(self, source, fn, cases, kinds, requires, ensures)
        return text.replace("const ap_cases: any[][]", "const ap_cases").replace("let ap_fail: any", "let ap_fail").replace(
            "const ap_held: number[]", "const ap_held").replace(
            "let result: any;", "let result;").replace(": any = null; try {", " = null; try {")


LANGUAGES = {l.name: l for l in (TypeScript(), JavaScript())}
# languages that have a proof method elsewhere in the engine and use this core only for testing
# what that method leaves open (a plug-in says so with `proof_elsewhere = True`)
EXTRA = {}


def _plugins():
    import importlib
    import pkgutil
    from . import langplugins
    for info in pkgutil.iter_modules(langplugins.__path__):
        try:
            lang = importlib.import_module("%s.%s" % (langplugins.__name__, info.name)).LANGUAGE
        except Exception:
            continue
        (EXTRA if getattr(lang, "proof_elsewhere", False) else LANGUAGES).setdefault(lang.name, lang)


_plugins()
SUFFIXES = {s: l.name for l in LANGUAGES.values() for s in l.suffixes}
