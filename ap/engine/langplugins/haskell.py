"""Haskell (GHC), tested against its contract (no proof method here).

What is tested: a top-level function that has a type signature line, all of whose parameters are
`Int`, `Integer`, `Bool`, `String`, `Double` or lists of them (nested). The contract comments
stand directly above the signature line:

    -- requires: n >= 0
    -- ensures: result >= 1
    fact :: Integer -> Integer
    fact 0 = 1
    fact n = n * fact (n - 1)

Parameter names. A Haskell signature has no names, so a clause names a parameter by the variable
the equations use at that position (`n` above; `xs` for `f xs@(x:_) = ...`). A position where the
equations use no variable, or different variables, is called `arg1`, `arg2`, ... (counted from 1).

The harness is two modules. `ApH.hs` holds everything that does not depend on the file: a small
dynamic value type, the operations of the clause language over it, and the loop that runs the
cases. `Main.hs` is the user's file with its module header replaced by `module Main (main)`,
one `import qualified ApH`, and a few lines appended that convert the arguments, call the
function, and state the clauses. The appended lines use only `ApH.` names and names starting
with `ap`, so nothing the file defines (not even its own `map` or `length`) can change them.

Clauses are evaluated over `Integer` (exact) and `Double`, never over `Int`: `result == a * b`
is false where the function's `Int` product wrapped at 64 bits. A clause whose evaluation fails
(an index out of range, a division by zero, values of different kinds compared, a quantifier
over more than 2,000,000 integers) is not evaluated for that case: neither held nor failed.
Values are immutable, so `old(x)` is `x`.

Laziness. The result is evaluated completely (every element of every list, every character)
inside the handler of its case, so an error hidden in an unevaluated part of the result is
found, and is reported for the input that produced it.

Failures (clause -1): any exception raised while the result is evaluated: `error` and
`undefined` (ErrorCall), a missing pattern (PatternMatchFail), `head []` and `!!` out of range,
ArithException (division by zero, ...), ArrayException, `<<loop>>`, and so on.

Declining. Pure Haskell has no "invalid argument" exception. The narrow rule here: an `error`
whose message starts with "invalid argument" or "precondition" (letter case ignored) is the
function declining the input: the case is neither a failure nor counted as run.

Limits. The program runs with `-K64m -M1g`, five seconds per call, sixty seconds in all. A call
that exceeds one of them is NOT reported as a failure (a deep but finite recursion would have
succeeded with GHC's default stack): the whole function is reported as not tested, naming the
case and its inputs. Each case is written to stderr before it runs, so that a run killed from
outside is attributed to its case too.

Not run on generated inputs: a file that imports anything other than Data.List, Data.Char,
Data.Maybe, Data.Bits, Data.Ord, Data.Function and Prelude, that mentions `IO`, `System.`,
`Foreign`, `GHC.`, `Debug.Trace`, `unsafe...`, `IORef`, `MVar`, a `foreign` declaration, a
pragma other than a short list, or its own `main`. The patterns are words: one inside a comment
refuses the file too. The file is also compiled with `-XSafe`, so the compiler itself rejects
unsafe imports and Template Haskell.
"""
import ast
import os
import re
import sys

from ..langtest import Language, Unreadable

SCALARS = {"Int": "int", "Integer": "int", "Bool": "bool", "String": "str", "Double": "float"}
WANTED = 200
KEYWORDS = {"case", "class", "data", "default", "deriving", "do", "else", "foreign", "if", "import", "in", "infix",
            "infixl", "infixr", "instance", "let", "module", "newtype", "of", "then", "type", "where", "forall",
            "pattern", "mdo", "proc", "rec"}
SYMBOL = "!#$%&*+./<=>?@\\^|-~:"
PRAGMAS = "BangPatterns|TupleSections|LambdaCase|MultiWayIf|ScopedTypeVariables|NumericUnderscores|BinaryLiterals|" \
          "Haskell2010|GHC2021|Safe"
IDENT = re.compile(r"^[a-z_][A-Za-z0-9_]*$")


def mask(text):
    """`text` with the inside of comments, strings and character literals blanked, positions kept.
    Pragmas (`{-# ... #-}`) are kept: they are part of the program."""
    out, i, n = list(text), 0, len(text)

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "
    while i < n:
        ch = text[i]
        if text.startswith("{-#", i):
            j = text.find("#-}", i)
            i = n if j < 0 else j + 3
        elif text.startswith("{-", i):
            depth, j = 1, i + 2                 # block comments nest
            while j < n and depth:
                if text.startswith("{-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-}", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif text.startswith("--", i):
            j = i
            while j < n and text[j] == "-":
                j += 1
            if (i > 0 and text[i - 1] in SYMBOL) or (j < n and text[j] in SYMBOL):
                i = j                           # an operator such as --> or |--
            else:
                j = text.find("\n", i)
                j = n if j < 0 else j
                blank(i, j)
                i = j
        elif ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n and text[j + 1].isspace():      # a string gap
                    j += 1
                    while j < n and text[j].isspace():
                        j += 1
                    j += 1
                elif text[j] == "\\":
                    j += 2
                elif text[j] == "\n":
                    break
                else:
                    j += 1
            blank(i + 1, j)
            i = j + 1
        elif ch == "'":
            m = None
            if i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'"):     # not the prime of a name
                m = re.match(r"'(?:\\[A-Za-z0-9^@\[\]\\_\"'&]+|[^'\\\n])'", text[i:])
            if m:
                blank(i + 1, i + m.end() - 1)
                i += m.end()
            else:
                i += 1
        else:
            i += 1
    return "".join(out)


def split_top(text, sep):
    """The parts of `text` between occurrences of `sep` that are not inside brackets."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        ch = text[i]
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            i += len(sep)
            start = i
            continue
        i += 1
    parts.append(text[start:])
    return [p.strip() for p in parts]


def parse_type(t):
    """A type as a tree: a scalar name, "Char", "Ordering", "()", ("list", t), ("maybe", t),
    ("either", a, b) or ("tuple", [t, ...]). None for anything else."""
    toks = re.findall(r"\(\s*\)|[()\[\],]|[A-Za-z_][\w'.]*|\S", t or "")
    pos = [0]

    def atom():
        if pos[0] >= len(toks):
            return None
        tok = toks[pos[0]]
        pos[0] += 1
        if re.match(r"^\(\s*\)$", tok):
            return "()"
        if tok == "(":
            items = []
            while True:
                inner = whole()
                if inner is None:
                    return None
                items.append(inner)
                if pos[0] < len(toks) and toks[pos[0]] == ",":
                    pos[0] += 1
                    continue
                break
            if pos[0] >= len(toks) or toks[pos[0]] != ")":
                return None
            pos[0] += 1
            return items[0] if len(items) == 1 else ("tuple", items) if len(items) <= 4 else None
        if tok == "[":
            inner = whole()
            if inner is None or pos[0] >= len(toks) or toks[pos[0]] != "]":
                return None
            pos[0] += 1
            return "String" if inner == "Char" else ("list", inner)
        if tok in SCALARS or tok in ("Char", "Ordering"):
            return tok
        return None

    def whole():
        if pos[0] < len(toks) and toks[pos[0]] == "Maybe":
            pos[0] += 1
            inner = atom()
            return ("maybe", inner) if inner is not None else None
        if pos[0] < len(toks) and toks[pos[0]] == "Either":
            pos[0] += 1
            a = atom()
            b = atom() if a is not None else None
            return ("either", a, b) if b is not None else None
        return atom()
    tree = whole()
    return tree if tree is not None and pos[0] == len(toks) else None


def kind_of(tree):
    """The generator kind of a parameter type, or None (results may have more types than parameters)."""
    if isinstance(tree, str):
        return SCALARS.get(tree)
    if isinstance(tree, tuple) and tree[0] == "list":
        inner = kind_of(tree[1])
        return "list:" + inner if inner else None
    return None


def view(tree):
    """The Haskell function that turns a value of the type into the harness's dynamic value."""
    if isinstance(tree, str):
        return {"Int": "ApH.vI", "Integer": "ApH.vZ", "Bool": "ApH.vB", "String": "ApH.vS", "Double": "ApH.vD",
                "Char": "ApH.vC", "Ordering": "ApH.vO", "()": "ApH.vU"}[tree]
    if tree[0] == "list":
        return "(ApH.vL %s)" % view(tree[1])
    if tree[0] == "maybe":
        return "(ApH.vM %s)" % view(tree[1])
    if tree[0] == "either":
        return "(ApH.vE %s %s)" % (view(tree[1]), view(tree[2]))
    return "(ApH.vT%d %s)" % (len(tree[1]), " ".join(view(x) for x in tree[1]))


def hs_string(s):
    out = []
    for ch in s:
        o = ord(ch)
        if ch in '\\"':
            out.append("\\" + ch)
        elif 0x20 <= o <= 0x7e:
            out.append(ch)
        elif 0xD800 <= o <= 0xDFFF:
            raise Unreadable("a string that is not text")
        else:
            out.append("\\%d\\&" % o)
    return '"%s"' % "".join(out)


def float_text(v):
    v = float(v)
    if v != v or v in (float("inf"), float("-inf")):
        raise Unreadable("a number that is not finite")
    return repr(v)


def value(v, tree):
    """The text that Haskell's `read` turns into `v` at exactly the declared type."""
    if tree in ("Int", "Integer"):
        if isinstance(v, float) or not isinstance(v, (int, bool)):
            raise Unreadable("a value that is not an integer")
        v = int(v)
        if tree == "Int" and not -2 ** 63 <= v < 2 ** 63:
            raise Unreadable("the value %d does not fit Int" % v)        # `read` would wrap it silently
        return "%d" % v
    if tree == "Bool":
        return "True" if v else "False"
    if tree == "String":
        if not isinstance(v, str):
            raise Unreadable("a value that is not a string")
        return hs_string(v)
    if tree == "Double":
        return float_text(v)
    if not isinstance(v, (list, tuple)):
        raise Unreadable("a value that is not a list")
    return "[%s]" % ",".join(value(x, tree[1]) for x in v)


def chunks(code):
    """The top-level declarations of masked code: (offset, text), one per line that starts in the
    first column together with the indented lines that follow it."""
    out, start, at = [], None, 0
    for row in code.split("\n"):
        if row[:1].strip() and not row.startswith("{-#") and not row.startswith("#"):
            if start is not None:
                out.append((start, code[start:at]))
            start = at
        elif row.startswith("{-#") and start is not None:
            out.append((start, code[start:at]))
            start = None
        at += len(row) + 1
    if start is not None:
        out.append((start, code[start:]))
    return out


def head_atoms(head):
    """The patterns of one equation, left to right: the variable a pattern binds for the whole
    argument, or None for any other pattern. None when the text is not a list of patterns."""
    out, i, n = [], 0, len(head)

    def group(k):
        depth = 0
        while k < n:
            if head[k] in "([":
                depth += 1
            elif head[k] in ")]":
                depth -= 1
                if depth == 0:
                    return k + 1
            k += 1
        return n
    while i < n:
        ch = head[i]
        if ch.isspace() or ch in "!~":
            i += 1
            continue
        if ch in "([":
            i = group(i)
            out.append(None)
            continue
        m = re.match(r"[a-z_][\w']*", head[i:])
        if m:
            name = m.group(0)
            i += m.end()
            if head[i:i + 1] == "@":            # an as-pattern: the name is the whole argument
                i += 1
                if head[i:i + 1] in ("(", "["):
                    i = group(i)
                else:
                    i += (re.match(r"[\w']*|\"[^\"]*\"|'[^']*'", head[i:]) or re.match("", "")).end()
            out.append(None if name == "_" or name in KEYWORDS else name)
            continue
        m = re.match(r"[A-Z][\w'.]*|\d[\w.]*|\"[^\"\n]*\"|'[^'\n]*'", head[i:])
        if not m:
            return None
        i += m.end()
        out.append(None)
    return out


def why_not(t):
    """Why no values are generated for the parameter type `t`."""
    if "->" in t:
        return "a function parameter"
    words = re.findall(r"[A-Za-z_][\w'.]*", t)
    low = [w for w in words if w[0].islower() or w[0] == "_"]
    if low:
        return "the type variable %s: only monomorphic signatures are tested" % low[0]
    if "IO" in words:
        return "an IO action"
    if words[:1] == ["Maybe"] or words[:1] == ["Either"]:
        return "a %s parameter" % words[0]
    if t.strip().startswith("(") and "," in t:
        return "a tuple parameter"
    return "the type %s: values are generated for Int, Integer, Bool, String, Double and lists of them" % " ".join(t.split())


class Haskell(Language):
    name = "haskell"
    suffixes = (".hs",)
    needs = ("ghc",)
    file = "Main.hs"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    refuse = (
        r"^[ \t]*import\b(?!\s+(?:safe\s+)?(?:qualified\s+)?"
        r"(?:Data\.(?:List|Char|Maybe|Bits|Ord|Function)|Prelude)(?![\w.']))[^\n]*",
        r"(?i)\{-#(?!\s*(?:(?:INLINE|NOINLINE|INLINABLE)\b|LANGUAGE\s+(?:%s)(?:\s*,\s*(?:%s))*\s*#-\}))[^\n#]{0,40}" % (
            PRAGMAS, PRAGMAS),
        r"\bSystem\s*\.\s*\w+", r"\bIO\b", r"\bunsafe\w*", r"\bForeign\b", r"^[ \t]*foreign\b", r"\bDebug\s*\.\s*Trace\b",
        r"\bGHC\s*\.\s*\w+", r"\bControl\s*\.\s*(?:Concurrent|Exception|Monad\s*\.\s*ST)\b",
        r"\bIORef\b", r"\bMVar\b", r"\bSTRef\b", r"\bTVar\b", r"\bTemplateHaskell\b", r"\bQuasiQuotes\b",
        r"^main\b[^\n]{0,20}",                              # its own main
        r"\bap[A-Z]\w*", r"\bApH\b",                        # names of the harness
        r"^#[ \t]*(?:include|define|if|ifdef|ifndef)\b",    # the C preprocessor
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        code = mask(text)
        sigs, order, heads = {}, [], {}
        for at, body in chunks(code):
            m = re.match(r"([a-z_][\w']*(?:\s*,\s*[a-z_][\w']*)*)\s*::(?![%s])" % re.escape(SYMBOL), body)
            if m:
                for name in [x.strip() for x in m.group(1).split(",")]:
                    if name not in sigs:
                        sigs[name] = (at, body[m.end():])
                        order.append(name)
                continue
            m = re.match(r"([a-z_][\w']*)", body)
            if not m or m.group(1) in KEYWORDS:
                continue
            name, rest = m.group(1), body[m.end():]
            infix = re.match(r"\s*`([a-z_][\w']*)`", rest)
            if infix:                                       # x `name` y = ...
                name, rest = infix.group(1), None
            if name not in heads:
                heads[name] = {"at": at, "eqs": []}
                if name not in order:
                    order.append(name)
            if rest is not None:
                depth, end = 0, len(rest)
                for k, ch in enumerate(rest):
                    if ch in "([{":
                        depth += 1
                    elif ch in ")]}":
                        depth -= 1
                    elif ch in "=|" and depth == 0:
                        end = k
                        break
                heads[name]["eqs"].append(head_atoms(rest[:end]))
        out = []
        for name in order:
            if name not in heads:
                continue                                    # a signature without a definition
            if name not in sigs:
                out.append({"name": name, "line": text.count("\n", 0, heads[name]["at"]) + 1, "ret": None, "params": [(
                    "its parameters: the function has no type signature (declare the type signature, "
                    "for example `%s :: Int -> Int`, above it)" % name, None)]})
                continue
            at, sig = sigs[name]
            sig = " ".join(sig.split())
            parts = split_top(sig, "->")
            if len(parts) < 2 and "=>" not in sig and not re.search(r"\bforall\b", sig):
                continue                                    # a constant, not a function
            eqs = [e for e in heads[name]["eqs"] if e is not None and len(e) <= len(parts) - 1]
            names, used = [], set()
            for i in range(len(parts) - 1):
                seen = {e[i] for e in eqs if len(e) > i and e[i]}
                pname = seen.pop() if len(seen) == 1 else "arg%d" % (i + 1)
                while pname in used:
                    pname += "_"
                used.add(pname)
                names.append(pname)
            why = None
            if "=>" in sig:
                why = "a class constraint: only monomorphic signatures are tested"
            elif re.search(r"\bforall\b", sig):
                why = "a forall type"
            elif re.search(r"\bIO\b", parts[-1]):
                why = "an IO result: the function is an action, not a pure function"
            elif parse_type(parts[-1]) is None:
                low = [w for w in re.findall(r"[A-Za-z_][\w'.]*", parts[-1]) if w[0].islower()]
                why = ("a result with the type variable %s: only monomorphic signatures are tested" % low[0] if low else
                       "a result of type %s, which the harness cannot evaluate completely" % parts[-1])
            params = []
            for pname, ptype in zip(names, parts[:-1]):
                if why:
                    params.append((pname, None))
                elif kind_of(parse_type(ptype)) is None:
                    params.append(("%s (%s)" % (pname, why_not(ptype)), None))
                elif pname == "result":
                    params.append(("%s (a name the clauses use themselves)" % pname, None))
                else:
                    params.append((pname, ptype))
            if why:
                params = [(why, None)]
            out.append({"name": name, "line": text.count("\n", 0, at) + 1, "params": params, "ret": parts[-1]})
        return out

    def kind(self, type_text):
        return kind_of(parse_type(type_text))

    # --- printing clauses: every value is a dynamic value of ApH ----------------------------
    def literal(self, v, kind):
        if kind == "bool":
            return "ApH.true" if v else "ApH.false"
        if kind == "int":
            return "(ApH.int (%d))" % v
        if kind == "float":
            return "(ApH.dbl (%s))" % float_text(v)
        if kind == "str":
            return "(ApH.str %s)" % hs_string(v)
        raise Unreadable("a constant of another kind")

    def expr(self, n, params, bound=(), old=False):
        go = lambda x, b=bound: self.expr(x, params, b, old)
        if isinstance(n, ast.Constant):
            if type(n.value) in (bool, int, str, float):
                return self.literal(n.value, {bool: "bool", int: "int", str: "str", float: "float"}[type(n.value)])
            raise Unreadable("a constant of another kind")
        if isinstance(n, ast.Name):
            if n.id in bound or n.id == "result" or n.id in params:
                return n.id                     # values do not change: old(x) is x
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            f = "ApH.and2" if isinstance(n.op, ast.And) else "ApH.or2"
            acc = go(n.values[-1])
            for v in reversed(n.values[:-1]):
                acc = "(%s %s %s)" % (f, go(v), acc)
            return acc
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(ApH.not1 %s)" % go(n.operand)
            if isinstance(n.op, ast.USub):
                return "(ApH.neg %s)" % go(n.operand)
            if isinstance(n.op, ast.UAdd):
                return go(n.operand)
        if isinstance(n, ast.BinOp):
            f = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}.get(type(n.op))
            if f:
                return "(ApH.%s %s %s)" % (f, go(n.left), go(n.right))
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                f = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge"}.get(type(op))
                if not f:
                    raise Unreadable("the comparison %s" % type(op).__name__)
                parts.append("(ApH.%s %s %s)" % (f, terms[i], terms[i + 1]))
            acc = parts[-1]
            for p in reversed(parts[:-1]):
                acc = "(ApH.and2 %s %s)" % (p, acc)
            return acc
        if isinstance(n, ast.Subscript):
            return "(ApH.at %s %s)" % (go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return "(ApH.ite %s %s %s)" % (go(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args

            def binder(var):
                if not IDENT.match(var) or var in KEYWORDS or var == "_" or var.startswith("ap"):
                    raise Unreadable("the name %s" % var)
                return bound + (var,)
            if f == "len" and len(a) == 1:
                return "(ApH.len %s)" % go(a[0])
            if f == "old" and len(a) == 1:
                return go(a[0])
            if f == "implies" and len(a) == 2:
                return "(ApH.imp %s %s)" % (go(a[0]), go(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                inner = binder(a[0].id)
                return "(ApH.%s %s %s (\\%s -> %s))" % (
                    "allR" if f == "forall" else "anyR", go(a[1]), go(a[2]), a[0].id, go(a[3], inner))
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                inner = binder(g.target.id)
                body = go(a[0].elt, inner)
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return "(ApH.%s %s %s (\\%s -> %s))" % (
                        "allR" if f == "all" else "anyR", lo, go(g.iter.args[-1]), g.target.id, body)
                return "(ApH.%s %s (\\%s -> %s))" % ("each" if f == "all" else "some", go(g.iter), g.target.id, body)
            if f == "abs" and len(a) == 1:
                return "(ApH.absV %s)" % go(a[0])
            if f in ("min", "max") and a:
                if len(a) == 1:
                    return "(ApH.%sL %s)" % (f, go(a[0]))
                acc = go(a[0])
                for x in a[1:]:
                    acc = "(ApH.%s2 %s %s)" % (f, acc, go(x))
                return acc
            if f in ("tdiv", "rem") and len(a) == 2:
                return "(ApH.%s %s %s)" % ("tdiv" if f == "tdiv" else "remV", go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        ret = parse_type(fn.get("ret"))
        if ret is None:
            raise Unreadable("the result type %s cannot be evaluated completely" % fn.get("ret"))
        if kind_of(ret) is None and ret != "Char" and any(re.search(r"(?<![\w'.])result(?![\w'])", c) for c in ensures):
            raise Unreadable("the clauses cannot read a result of type %s" % fn.get("ret"))
        if not names:
            raise Unreadable("it has no parameters")
        args = ["apA%d" % i for i in range(len(names))]
        vals = ["apV%d" % i for i in range(len(names))]
        lam = " ".join(names)
        pre = "ApH.true"
        for c in reversed(requires):
            pre = c if pre == "ApH.true" else "(ApH.and2 %s %s)" % (c, pre)
        rows = "[%s]" % ",".join(
            "".join("(%s," % value(v, t) for v, t in zip(case, trees)) + "()" + ")" * len(trees) for case in cases)
        pattern = "".join("(%s, " % a for a in args) + "()" + ")" * len(args)
        glue = (
            "\n\n"
            "apOne %s = ApH.Case apPre apR apEns [%s]\n"
            "  where\n"
            "    apR = %s (%s %s)\n"
            "%s"
            "    apPre = (\\%s -> %s) %s\n"
            "    apEns = (\\%s result -> [%s]) %s apR\n"
            "\n"
            "apCases :: [ApH.Case]\n"
            "apCases = ApH.cases (\\%s -> apOne %s) %s\n"
            "\n"
            "main = ApH.run %d %d apCases\n"
            % (" ".join(args), ", ".join("(%s, %s)" % (hs_string(p), v) for p, v in zip(names, vals)),
               view(ret), "Main." + fn["name"], " ".join(args),      # qualified: the file may define its own `map`
               "".join("    %s = %s %s\n" % (v, view(t), a) for v, t, a in zip(vals, trees, args)),
               lam, pre, " ".join(vals),
               lam, ", ".join(ensures), " ".join(vals),
               pattern, " ".join(args), hs_string(rows), WANTED, len(ensures)))
        # the module header: this file becomes Main, whatever it was called and whatever it exported
        code = mask(source)
        m = re.match(r"(?:\s*\{-#.*?#-\})*", code, re.S)
        at = m.end()
        mine = "module Main (main) where\nimport qualified ApH\n{-# LINE %d \"input.hs\" #-}\n"
        h = re.compile(r"\s*module\b").match(code, at)
        if h:
            depth, k, end = 0, h.end(), None
            while k < len(code):
                if code[k] == "(":
                    depth += 1
                elif code[k] == ")":
                    depth -= 1
                elif depth == 0 and re.compile(r"where\b").match(code, k) and not (code[k - 1].isalnum() or code[k - 1] in "_'"):
                    end = k + 5
                    break
                k += 1
            if end is None:
                raise Unreadable("the module header could not be read")
            return source[:at] + "\n" + mine % (source.count("\n", 0, end) + 1) + source[end:] + glue
        at = code.rfind("\n", 0, at) + 1 if code[:at].strip() else 0       # whole lines only
        return source[:at] + mine % (source.count("\n", 0, at) + 1) + source[at:] + glue

    WRAPPER = r"""
import subprocess, sys
exe, limit = sys.argv[1], float(sys.argv[2])
def last_case(err):
    if isinstance(err, bytes):
        err = err.decode("utf-8", "replace")
    rows = [x for x in (err or "").split("\n") if x.startswith("ap-case ")]
    return ("generated case " + rows[-1][8:300]) if rows else "the first generated case"
try:
    r = subprocess.run([exe], capture_output=True, text=True, errors="replace", timeout=limit, stdin=subprocess.DEVNULL)
except subprocess.TimeoutExpired as e:
    sys.stderr.write("not tested: the test program was stopped after %d seconds, while running %s\n" % (limit, last_case(e.stderr)))
    sys.exit(1)
if r.returncode != 0:
    rows = [x for x in r.stderr.split("\n") if x.strip() and not x.startswith("ap-case ")]
    told = [x for x in rows if x.startswith("not tested:")]
    sys.stderr.write((told[-1] if told else "not tested: the test program stopped (exit code %d%s) while running %s" % (
        r.returncode, ": " + rows[0][:120] if rows else "", last_case(r.stderr))) + "\n")
    sys.exit(1)
sys.stdout.write(r.stdout)
"""

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        with open(os.path.join(real, "ApH.hs"), "w", encoding="utf-8") as fh:
            fh.write(HELPERS)
        exe = os.path.join(real, "apunit")
        build = [find_tool("ghc") or "ghc", "-O0", "-w", "-v0", "-XSafe", "-fno-omit-yields", "-package-env", "-",
                 "-i" + real, "-outputdir", os.path.join(real, "apbuild"), "-rtsopts=ignoreAll",
                 "-with-rtsopts=-K64m -M1g", "-o", exe, os.path.join(real, os.path.basename(path))]
        return [(build, 180), ([sys.executable, "-I", "-c", self.WRAPPER, exe, "60"], 90)]

    def environment(self, work):
        env = dict(os.environ)
        for name in ("GHCRTS", "GHC_ENVIRONMENT", "GHC_PACKAGE_PATH"):
            env.pop(name, None)
        # the compiler writes nothing outside the work folder
        env.update({"HOME": work, "TMPDIR": work, "XDG_CACHE_HOME": os.path.join(work, ".cache"),
                    "XDG_CONFIG_HOME": os.path.join(work, ".config"), "XDG_DATA_HOME": os.path.join(work, ".data")})
        env.setdefault("LANG", "C.UTF-8")
        env["LC_ALL"] = env.get("LC_ALL") or "C.UTF-8"
        return env


def contracts(text):
    """The contract comments above each signature line: name -> {"requires": [...], "ensures": [...]}.
    The same reading as `project.source_specs`, for as long as that does not know `--` comments."""
    lines, out = text.split("\n"), {}
    for f in LANGUAGE.functions(text):
        spec, i = {}, f["line"] - 2
        while i >= 0 and re.match(r"^\s*--", lines[i]):
            m = re.match(r"^\s*--+\s*(?:\|\s*)?(?:anyproof\s*:?\s*)?(requires|ensures)\s*:\s*(.+?)\s*$", lines[i])
            if m:
                spec.setdefault(m.group(1), []).insert(0, m.group(2))
            i -= 1
        if spec:
            out[f["name"]] = spec
    return out


HELPERS = r"""{-# LANGUAGE Safe #-}
-- The part of the test harness that does not depend on the file under test.
module ApH where

import Control.Exception
import Data.Char (ord, toLower)
import qualified Data.List as L
import Data.Typeable (typeOf)
import Numeric (showHex)
import System.Exit
import System.IO
import System.Timeout (timeout)

-- a value as the clauses see it: integers are exact
data V = VI !Integer | VB !Bool | VS String | VD !Double | VL [V] | VX String

data Undef = Undef String deriving Show
instance Exception Undef

undef :: String -> a
undef = throw . Undef

-- complete evaluation
forceS :: String -> ()
forceS [] = ()
forceS (c : cs) = c `seq` forceS cs

force :: V -> ()
force (VS s) = forceS s
force (VX s) = forceS s
force (VL xs) = go xs
  where go [] = ()
        go (y : ys) = force y `seq` go ys
force v = v `seq` ()

-- views of the values of the program
vI :: Int -> V
vI x = VI (toInteger x)
vZ :: Integer -> V
vZ = VI
vB :: Bool -> V
vB = VB
vS :: String -> V
vS = VS
vD :: Double -> V
vD = VD
vC :: Char -> V
vC c = VS [c]
vL :: (a -> V) -> [a] -> V
vL f xs = VL (map f xs)
-- results the clauses cannot read: evaluated completely, shown in a failure
vO :: Ordering -> V
vO o = VX (show o)
vU :: () -> V
vU () = VX "()"
vM :: (a -> V) -> Maybe a -> V
vM _ Nothing = VX "Nothing"
vM f (Just x) = VX ("Just (" ++ showV (f x) ++ ")")
vE :: (a -> V) -> (b -> V) -> Either a b -> V
vE f _ (Left x) = VX ("Left (" ++ showV (f x) ++ ")")
vE _ g (Right x) = VX ("Right (" ++ showV (g x) ++ ")")
vT2 :: (a -> V) -> (b -> V) -> (a, b) -> V
vT2 f g (a, b) = VX ("(" ++ showV (f a) ++ ", " ++ showV (g b) ++ ")")
vT3 :: (a -> V) -> (b -> V) -> (c -> V) -> (a, b, c) -> V
vT3 f g h (a, b, c) = VX ("(" ++ showV (f a) ++ ", " ++ showV (g b) ++ ", " ++ showV (h c) ++ ")")
vT4 :: (a -> V) -> (b -> V) -> (c -> V) -> (d -> V) -> (a, b, c, d) -> V
vT4 f g h k (a, b, c, d) =
  VX ("(" ++ showV (f a) ++ ", " ++ showV (g b) ++ ", " ++ showV (h c) ++ ", " ++ showV (k d) ++ ")")

showV :: V -> String
showV (VI n) = show n
showV (VB b) = show b
showV (VD d) = show d
showV (VS s) = show s
showV (VL xs) = "[" ++ L.intercalate ", " (map showV xs) ++ "]"
showV (VX s) = s

-- constants of a clause
int :: Integer -> V
int = VI
dbl :: Double -> V
dbl = VD
str :: String -> V
str = VS
true, false :: V
true = VB True
false = VB False

truth :: V -> Bool
truth (VB b) = b
truth _ = undef "not a boolean"

and2, or2, imp :: V -> V -> V
and2 a b = if truth a then VB (truth b) else VB False
or2 a b = if truth a then VB True else VB (truth b)
imp a b = if truth a then VB (truth b) else VB True
not1 :: V -> V
not1 a = VB (not (truth a))
ite :: V -> V -> V -> V
ite c a b = if truth c then a else b

num2 :: (Integer -> Integer -> Integer) -> (Double -> Double -> Double) -> V -> V -> V
num2 f _ (VI a) (VI b) = VI (f a b)
num2 _ g (VD a) (VD b) = VD (g a b)
num2 _ g (VI a) (VD b) = VD (g (fromInteger a) b)
num2 _ g (VD a) (VI b) = VD (g a (fromInteger b))
num2 _ _ _ _ = undef "arithmetic on a value that is not a number"

add, sub, mul :: V -> V -> V
add (VS a) (VS b) = VS (a ++ b)
add (VL a) (VL b) = VL (a ++ b)
add a b = num2 (+) (+) a b
sub = num2 (-) (-)
mul = num2 (*) (*)
neg, absV :: V -> V
neg (VI a) = VI (negate a)
neg (VD a) = VD (negate a)
neg _ = undef "arithmetic on a value that is not a number"
absV (VI a) = VI (abs a)
absV (VD a) = VD (abs a)
absV _ = undef "arithmetic on a value that is not a number"

whole2 :: (Integer -> Integer -> Integer) -> V -> V -> V
whole2 f (VI a) (VI b) | b /= 0 = VI (f a b)
whole2 _ _ _ = undef "a division that has no value"
fdiv, fmod, tdiv, remV :: V -> V -> V
fdiv = whole2 div
fmod = whole2 mod
tdiv = whole2 quot
remV = whole2 rem

rat :: Double -> Rational
rat d | isNaN d || isInfinite d = undef "not a finite number"
      | otherwise = toRational d

eqV, ltV, leV :: V -> V -> Bool
eqV (VI a) (VI b) = a == b
eqV (VD a) (VD b) = a == b
eqV (VI a) (VD b) = fromInteger a == rat b
eqV (VD a) (VI b) = rat a == fromInteger b
eqV (VB a) (VB b) = a == b
eqV (VS a) (VS b) = a == b
eqV (VL a) (VL b) = length a == length b && and (zipWith eqV a b)
eqV _ _ = undef "a comparison of values of different kinds"
ltV (VI a) (VI b) = a < b
ltV (VD a) (VD b) = a < b
ltV (VI a) (VD b) = fromInteger a < rat b
ltV (VD a) (VI b) = rat a < fromInteger b
ltV (VS a) (VS b) = a < b
ltV _ _ = undef "a comparison of values of different kinds"
leV (VI a) (VI b) = a <= b
leV (VD a) (VD b) = a <= b
leV (VI a) (VD b) = fromInteger a <= rat b
leV (VD a) (VI b) = rat a <= fromInteger b
leV (VS a) (VS b) = a <= b
leV _ _ = undef "a comparison of values of different kinds"

eq, ne, lt, le, gt, ge :: V -> V -> V
eq a b = VB (eqV a b)
ne a b = VB (not (eqV a b))
lt a b = VB (ltV a b)
le a b = VB (leV a b)
gt a b = VB (ltV b a)
ge a b = VB (leV b a)

number :: V -> V
number v@(VI _) = v
number v@(VD _) = v
number _ = undef "not a number"
min2, max2 :: V -> V -> V
min2 a b = if leV (number a) (number b) then a else b
max2 a b = if leV (number b) (number a) then a else b
minL, maxL :: V -> V
minL (VL (x : xs)) = L.foldl' min2 x xs
minL _ = undef "the least of nothing"
maxL (VL (x : xs)) = L.foldl' max2 x xs
maxL _ = undef "the greatest of nothing"

len :: V -> V
len (VS s) = VI (L.genericLength s)
len (VL xs) = VI (L.genericLength xs)
len _ = undef "the length of a value that has none"

at :: V -> V -> V
at (VL xs) (VI i) | i >= 0, (x : _) <- L.genericDrop i xs = x
at (VS s) (VI i) | i >= 0, (c : _) <- L.genericDrop i s = VS [c]
at _ _ = undef "an index out of range"

range :: V -> V -> [V]
range (VI a) (VI b)
  | b - a > 2000000 = undef "a quantifier over more than 2000000 integers"
  | otherwise = map VI [a .. b - 1]
range _ _ = undef "a range that is not of integers"
allR, anyR :: V -> V -> (V -> V) -> V
allR lo hi f = VB (all (truth . f) (range lo hi))
anyR lo hi f = VB (any (truth . f) (range lo hi))
items :: V -> [V]
items (VL xs) = xs
items (VS s) = map (\c -> VS [c]) s
items _ = undef "not a sequence"
each, some :: V -> (V -> V) -> V
each xs f = VB (all (truth . f) (items xs))
some xs f = VB (any (truth . f) (items xs))

-- one generated case: requires, the result, the ensures clauses, the arguments by name.
-- Everything is unevaluated until the loop below asks for it.
data Case = Case V V [V] [(String, V)]

cases :: Read a => (a -> Case) -> String -> [Case]
cases f s = map f (read s)

json :: String -> String
json s = "\"" ++ concatMap one (if length s > 300 then take 300 s ++ "..." else s) ++ "\""
  where
    one c
      | c == '"' || c == '\\' = ['\\', c]
      | c >= ' ' && c <= '~' = [c]
      | ord c <= 0xffff = "\\u" ++ replicate (4 - length (showHex (ord c) "")) '0' ++ showHex (ord c) ""
      | otherwise = "?"

data Outcome = Declined | Limit String | Failed String

firstLine :: String -> String
firstLine s = case lines s of
  (l : _) -> l
  [] -> ""

classify :: SomeException -> Outcome
classify e
  | Just StackOverflow <- fromException e = Limit "needed more than the 64 MB of stack the test program runs with"
  | Just HeapOverflow <- fromException e = Limit "needed more than the 1 GB of memory the test program runs with"
  | Just (ErrorCall msg) <- fromException e =
      let low = map toLower (dropWhile (== ' ') msg)
      in if L.isPrefixOf "invalid argument" low || L.isPrefixOf "precondition" low
           then Declined else Failed ("error: " ++ firstLine msg)
  | otherwise = case e of
      SomeException x -> Failed (show (typeOf x) ++ ": " ++ firstLine (show x))

perCall :: Int
perCall = 5000000

run :: Int -> Int -> [Case] -> IO ()
run wanted nEns = loop 0 0 (replicate nEns 0)
  where
    finish :: Int -> String -> [Int] -> IO ()
    finish ran failure held = do
      putStrLn ("{\"ran\": " ++ show ran ++ ", \"failure\": " ++ failure ++ ", \"held\": ["
                ++ L.intercalate ", " (map show held) ++ "]}")
      hFlush stdout
    failed :: Int -> Int -> String -> String
    failed i j text = "{\"case\": " ++ show i ++ ", \"clause\": " ++ show j ++ ", \"outcome\": " ++ json text ++ "}"
    stop :: String -> IO ()
    stop why = do
      hPutStrLn stderr ("not tested: " ++ why)
      exitWith (ExitFailure 1)
    clause :: V -> IO (Maybe Bool)
    clause v = do
      r <- try (timeout perCall (evaluate (truth v))) :: IO (Either SomeException (Maybe Bool))
      return (case r of
        Right (Just b) -> Just b
        _ -> Nothing)
    loop :: Int -> Int -> [Int] -> [Case] -> IO ()
    loop _ ran held [] = finish ran "null" held
    loop i ran held (Case pre res ens ins : rest)
      | ran >= wanted = finish ran "null" held
      | otherwise = do
          p <- clause pre
          if p /= Just True then loop (i + 1) ran held rest else do
            let shown = take 300 (L.intercalate ", " [n ++ " = " ++ showV v | (n, v) <- ins])
            hPutStrLn stderr ("ap-case " ++ show i ++ ": " ++ shown)
            r <- try (timeout perCall (evaluate (force res))) :: IO (Either SomeException (Maybe ()))
            case r of
              Right Nothing -> stop ("the call did not finish in 5 seconds on generated case " ++ show i ++ ": " ++ shown)
              Left e -> case classify e of
                Declined -> loop (i + 1) ran held rest
                Limit what -> stop ("the call " ++ what ++ ", on generated case " ++ show i ++ ": " ++ shown)
                Failed text -> finish ran (failed i (-1) text) held
              Right (Just ()) -> do
                outs <- mapM clause ens
                let held' = zipWith (\h o -> if o == Just True then h + 1 else h) held outs
                case [j | (j, Just False) <- zip [0 ..] outs] of
                  (j : _) -> finish ran (failed i j (showV res)) held'
                  [] -> loop (i + 1) (ran + 1) held' rest
"""


LANGUAGE = Haskell()
