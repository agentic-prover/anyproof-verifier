"""Solidity: the signature reader and the exact printing of contract clauses. No test runner.

There is no local program that runs a Solidity function on generated inputs (that needs an EVM),
so `harness` declines and AnyProof's own test core reports "not tested". Nothing here can end as
a pass. The functions of a file are checked by the compiler's own model checker instead
(toolplugins/solc_smtchecker.py), which uses the reader and the clause printer of this module.

What the reader returns. One entry per function that has a body: a free function under its own
name, a function of a contract or a library as `Contract.name`. Interface functions, functions
without a body, constructors, `receive`, `fallback` and modifiers are not entries. A function that
is not declared `pure` reads or writes the contract's storage or the chain; values of that state
cannot be made, so such a function gets one extra first parameter with a describing name and no
type, which every consumer reads as "not supported".

How a clause is printed (`Solidity.clause`). The clause language is about mathematical integers;
Solidity's integers have a fixed width, and its checked arithmetic reverts on overflow. So:
  - every integer parameter and the result are first converted, without loss, to the 256-bit type
    of their own signedness (`uint256(a)` or `int256(a)`); a constant is written in that type and
    must fit in it; a clause that mixes signed and unsigned values is not printed;
  - `+`, `-`, `*`, `/`, `%` are then Solidity's checked 256-bit operations. Where the mathematical
    value does not fit in 256 bits (or a divisor is zero) the Solidity expression reverts instead
    of having a value. The model checker reports exactly that as an overflow, underflow or
    division-by-zero target at the expression, and the tool plug-in gives no positive result when
    any such target in a clause is not proved safe. Only when all are safe is the printed
    expression the mathematical one;
  - unary minus is printed as `0 - x`: solc 0.9.0 does not report the overflow of unary minus;
  - floor division and floor modulo are printed for unsigned values only (there they are
    Solidity's `/` and `%`); `tdiv` and `rem` are Solidity's `/` and `%` on both;
  - `and`, `or`, `==>` and conditional expressions evaluate their operands lazily in both languages;
  - `old(x)` of a parameter is the parameter: parameters of the supported types are values.
Lengths, indexing and quantifiers are not printed.
"""
import ast
import re

from .. import langtest
from ..langtest import Unreadable

QUIET = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', re.S)
IDENT = r"[A-Za-z_$][\w$]*"
UNIT = re.compile(r"\b(abstract\s+)?(contract|library|interface)\s+(%s)\b[^{;]*\{" % IDENT)
DEF = re.compile(r"\b(?:(function|modifier)\s+(%s)|(constructor|receive|fallback)(?=\s*\())" % IDENT)
ENUM = re.compile(r"\benum\s+(%s)" % IDENT)
INT = re.compile(r"^(u?)int(\d*)$")
LOCATIONS = {"memory", "calldata", "storage"}
VISIBILITY = ("public", "external", "internal", "private")
MUTABILITY = ("pure", "view", "payable")
MAXU, MINS, MAXS = 2 ** 256 - 1, -(2 ** 255), 2 ** 255 - 1
STATE = "contract state"


def blank(text):
    """The text with comments and string literals replaced by spaces, every offset and line kept."""
    return QUIET.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def closing(text, at):
    """The offset after the bracket that closes the one at `at`, or -1."""
    depth = 0
    for k in range(at, len(text)):
        c = text[k]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return k + 1
    return -1


def pieces(text):
    out, depth, start = [], 0, 0
    for k, c in enumerate(text):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "," and depth == 0:
            out.append(text[start:k])
            start = k + 1
    out.append(text[start:])
    return [" ".join(p.split()) for p in out if p.strip()]


def fields(text):
    """[(type text, name or None)] of a parameter or return list."""
    out = []
    for piece in pieces(text):
        words = piece.split(" ")
        name = None
        if len(words) > 1 and re.fullmatch(IDENT, words[-1]) and words[-1] not in LOCATIONS | {"payable"} \
                and not piece.startswith(("function", "mapping")):
            name, words = words[-1], words[:-1]
        out.append((" ".join(words), name))
    return out


def int_type(t):
    """(signed, bits) of an integer type, or None."""
    m = INT.match((t or "").strip())
    if not m:
        return None
    bits = int(m.group(2) or 256)
    if bits % 8 or not 8 <= bits <= 256 or m.group(2).startswith("0"):
        return None
    return (m.group(1) == "", bits)


def units(quiet):
    """[{"kind", "name", "abstract", "open", "close"}]: contracts, libraries and interfaces; `close`
    is the offset of the closing brace."""
    out = []
    for m in UNIT.finditer(quiet):
        end = closing(quiet, m.end() - 1)
        if end > 0:
            out.append({"kind": m.group(2), "name": m.group(3), "abstract": bool(m.group(1)),
                        "open": m.start(), "close": end - 1})
    return out


def definitions(text):
    """Every function, modifier, constructor, receive and fallback definition of the file:
    [{"what", "name" (None for the unnamed ones), "start", "end", "line", ...}]. A function also
    has "params", "returns", "visibility", "mutability", "body" (False for a declaration) and
    "unit" (the contract, library or interface it is in, or None)."""
    quiet = blank(text)
    held = units(quiet)
    out = []
    for m in DEF.finditer(quiet):
        what = m.group(1) or m.group(3)
        i = m.end()
        while i < len(quiet) and quiet[i].isspace():
            i += 1
        params = None
        if quiet[i:i + 1] == "(":
            end = closing(quiet, i)
            if end < 0:
                continue
            params, i = quiet[i + 1:end - 1], end
        elif what != "modifier":
            continue
        # the header runs to the brace that opens the body, or to the semicolon of a declaration
        k, body = i, None
        while k < len(quiet):
            c = quiet[k]
            if c == "(":
                k = closing(quiet, k)
                if k < 0:
                    break
                continue
            if c in "{;":
                body = k
                break
            k += 1
        if body is None:
            continue
        end = closing(quiet, body) if quiet[body] == "{" else body + 1
        if end < 0:
            continue
        head = quiet[i:body]
        entry = {"what": what, "name": m.group(2), "start": m.start(), "end": end,
                 "line": quiet.count("\n", 0, m.start()) + 1, "body": quiet[body] == "{",
                 "unit": next((u for u in held if u["open"] < m.start() < u["close"]), None)}
        if what == "function":
            r = re.search(r"\breturns\s*\(", head)
            rets = []
            if r:
                rend = closing(head, r.end() - 1)
                rets = fields(head[r.end():rend - 1]) if rend > 0 else [(None, None)]
                head = head[:r.start()] + " " + (head[rend:] if rend > 0 else "")
            words = set(re.findall(IDENT, head))
            entry.update(params=fields(params), returns=rets,
                         visibility=next((v for v in VISIBILITY if v in words), None),
                         mutability=next((v for v in MUTABILITY if v in words), None))
        out.append(entry)
    return out


class Solidity(langtest.Language):
    name = "solidity"
    suffixes = (".sol",)
    needs = ()
    runs = False            # the reader serves the proof tools; there is no test runner
    file = "unit.sol"
    int_range = (-(2 ** 31), 2 ** 31 - 1)

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        out = []
        for d in definitions(text):
            unit = d["unit"]
            if d["what"] != "function" or not d["body"] or (unit and unit["kind"] == "interface"):
                continue
            params = [(p or "_", t if p else None) for t, p in d["params"]]
            if d["mutability"] != "pure":
                # the function's result depends on more than its arguments
                params = [("%s (a function that is not declared pure reads or writes storage or the chain)"
                           % STATE, None)] + params
            rets = d["returns"]
            out.append({"name": "%s.%s" % (unit["name"], d["name"]) if unit else d["name"], "line": d["line"],
                        "params": params, "ret": rets[0][0] if len(rets) == 1 else None,
                        "solidity": {"plain": d["name"], "start": d["start"], "end": d["end"], "returns": rets,
                                     "visibility": d["visibility"], "mutability": d["mutability"],
                                     "unit": unit and dict(unit)}})
        return out

    def kind(self, t):
        t = " ".join((t or "").split())
        if t == "bool":
            return "bool"
        return "int" if int_type(t) else None

    # --- the harness of the test core: there is none -------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        raise Unreadable("AnyProof has no test runner for Solidity (no EVM is run here); the method "
                         "solc-smtchecker checks pure functions")

    def command(self, path, work):
        raise Unreadable("AnyProof has no test runner for Solidity")

    # --- printing a clause exactly -------------------------------------------------------
    @staticmethod
    def typed(name, t):
        """(code, kind) of a parameter or the result as a clause sees it: kind is bool, u or s."""
        if " ".join((t or "").split()) == "bool":
            return name, "bool"
        it = int_type(t)
        if it is None:
            raise Unreadable("the type %s of %s" % (t, name))
        return ("int256(%s)" if it[0] else "uint256(%s)") % name, "s" if it[0] else "u"

    @staticmethod
    def lift(x, kind):
        """The printed operand `x` = (code, kind, value) in the integer kind `kind`."""
        if x[1] == kind:
            return x[0]
        if x[1] != "lit":
            raise Unreadable("a clause that mixes signed and unsigned integers, or integers and truth values")
        v = x[2]
        if kind == "u" and 0 <= v <= MAXU:
            return "uint256(%d)" % v
        if kind == "s" and MINS <= v <= MAXS:
            return "int256(%d)" % v
        raise Unreadable("the constant %d does not fit the 256-bit type of the value it is used with" % v)

    def together(self, items):
        """The integer operands in one common kind: (kind, codes), or ("lit", values)."""
        kinds = {x[1] for x in items}
        if "bool" in kinds:
            raise Unreadable("a truth value where a number is needed")
        if kinds == {"lit"}:
            return "lit", [x[2] for x in items]
        if {"u", "s"} <= kinds:
            raise Unreadable("a clause that mixes signed and unsigned integers")
        kind = "u" if "u" in kinds else "s"
        return kind, [self.lift(x, kind) for x in items]

    def clause(self, text, types, ret):
        """The clause as a Solidity expression of type bool over the names in `types` (name -> type)
        and `result` (of type `ret`, None when there is no result). Unreadable when it cannot be
        stated exactly."""
        code, kind, _ = self.pr(langtest.clause_tree(text), types, ret)
        if kind != "bool":
            raise Unreadable("a clause that is not a condition")
        return code

    def pr(self, n, types, ret):
        """(code, kind, value): kind is bool, u (unsigned 256 bits), s (signed 256 bits) or lit (an
        integer constant whose value is the third item)."""
        go = lambda x: self.pr(x, types, ret)

        def truth(x):
            code, kind, _ = go(x)
            if kind != "bool":
                raise Unreadable("a number where a condition is needed")
            return code

        def lit(v):
            return (None, "lit", v)

        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false", "bool", None)
            if type(n.value) is int:
                return lit(n.value)
            raise Unreadable("a constant that is not an integer or a truth value")
        if isinstance(n, ast.Name):
            if n.id == "result":
                if ret is None or "result" in types:
                    raise Unreadable("result, for a function without one result")
                return self.typed("result", ret) + (None,)
            if n.id in types:
                return self.typed(n.id, types[n.id]) + (None,)
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return ("(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(truth(v) for v in n.values),
                    "bool", None)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return ("(!%s)" % truth(n.operand), "bool", None)
            if isinstance(n.op, ast.USub):
                kind, (a,) = self.together([go(n.operand)])
                if kind == "lit":
                    return lit(-a)
                if kind == "u":
                    raise Unreadable("the negation of an unsigned value")
                return ("(int256(0) - %s)" % a, "s", None)
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            return self.arith({ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}[
                type(n.op)], go(n.left), go(n.right))
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if type(op) not in (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    raise Unreadable("the comparison %s" % type(op).__name__)
                sign = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}[type(op)]
                if a[1] == "bool" or b[1] == "bool":
                    if a[1] != b[1] or sign not in ("==", "!="):
                        raise Unreadable("a comparison of a truth value")
                    parts.append("(%s %s %s)" % (a[0], sign, b[0]))
                    continue
                kind, (x, y) = self.together([a, b])
                if kind == "lit":
                    held = {"==": x == y, "!=": x != y, "<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y}[sign]
                    parts.append("true" if held else "false")
                else:
                    parts.append("(%s %s %s)" % (x, sign, y))
            return ("(%s)" % " && ".join(parts), "bool", None)
        if isinstance(n, ast.IfExp):
            kind, (a, b) = self.branches(go(n.body), go(n.orelse))
            return ("(%s ? %s : %s)" % (truth(n.test), a, b), kind, None)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1 and isinstance(a[0], ast.Name) and a[0].id in types:
                return go(a[0])          # a parameter of a value type is not changed by the call
            if f == "implies" and len(a) == 2:
                return ("(!%s || %s)" % (truth(a[0]), truth(a[1])), "bool", None)
            if f == "abs" and len(a) == 1:
                kind, (x,) = self.together([go(a[0])])
                if kind == "lit":
                    return lit(abs(x))
                if kind == "u":
                    return (x, "u", None)
                return ("(%s < int256(0) ? (int256(0) - %s) : %s)" % (x, x, x), "s", None)
            if f in ("min", "max") and len(a) >= 2:
                kind, xs = self.together([go(x) for x in a])
                if kind == "lit":
                    return lit(min(xs) if f == "min" else max(xs))
                code = xs[0]
                for x in xs[1:]:
                    code = "(%s %s %s ? %s : %s)" % (code, "<=" if f == "min" else ">=", x, code, x)
                return (code, kind, None)
            if f in ("tdiv", "rem") and len(a) == 2:
                return self.arith(f, go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    def branches(self, a, b):
        if a[1] == "bool" or b[1] == "bool":
            if a[1] != b[1]:
                raise Unreadable("a conditional expression with a truth value and a number")
            return "bool", (a[0], b[0])
        kind, codes = self.together([a, b])
        if kind == "lit":
            raise Unreadable("a conditional expression between two constants")
        return kind, codes

    def arith(self, op, a, b):
        kind, (x, y) = self.together([a, b])
        if kind == "lit":
            if op in ("fdiv", "fmod", "tdiv", "rem"):
                if y == 0:
                    raise Unreadable("a division by the constant zero")
                q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
                return (None, "lit", {"fdiv": x // y, "fmod": x % y, "tdiv": q, "rem": x - q * y}[op])
            return (None, "lit", {"+": x + y, "-": x - y, "*": x * y}[op])
        if op in ("fdiv", "fmod") and kind != "u":
            raise Unreadable("floor division of signed values (Solidity's division rounds toward zero; "
                             "write tdiv or rem)")
        sign = {"fdiv": "/", "tdiv": "/", "fmod": "%", "rem": "%"}.get(op, op)
        return ("(%s %s %s)" % (x, sign, y), kind, None)


LANGUAGE = Solidity()
