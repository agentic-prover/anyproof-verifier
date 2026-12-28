"""Scala 3, tested against its contract (no proof method here).

The harness is the user's file unchanged, followed by two objects: `ApH` (helpers, one typed
forwarder `apCall` to the real function, one `apOne` that runs a case, and the cases as calls with
literals of exactly the declared parameter types) and `ApMain`.

Clauses are evaluated over a view of the values in which every `Int` and `Long` is a `BigInt` and
every List, Vector, Seq or Array is a new immutable List. Scala integers wrap silently; a clause
is about integers, so `result == a + b` is false where the function's `a + b` wrapped. A clause
whose evaluation throws (an index out of range, a division by zero) is not evaluated for that
case: it is neither a failure nor counted as held.

`scalac` compiles; the program is run with `java -cp` and the library jars that sit next to the
compiler, so nothing is downloaded and the `scala` launcher (scala-cli) is not needed.
"""
import ast
import glob
import os
import re

from ..langtest import Language, Unreadable

SCALARS = {"Int": "int", "Long": "int", "Boolean": "bool", "String": "str", "Double": "float"}
CONTAINERS = ("List", "Vector", "Seq", "Array")
CHUNK = 20          # cases per generated method: a JVM method holds at most 64 KB of code
WANTED = 200
# a function with one of these names would be hidden inside the harness object by a member of AnyRef
MEMBERS = {"equals", "hashCode", "toString", "clone", "finalize", "wait", "notify", "notifyAll", "getClass", "eq", "ne",
           "synchronized", "isInstanceOf", "asInstanceOf", "main"}
# names the harness relies on: a file that declares one of them is not run
RESERVED = (r"Int|Long|Boolean|String|Double|Float|Short|Byte|Char|List|Vector|Seq|Array|BigInt|BigDecimal|Any|AnyRef|Unit|"
            r"Option|Some|None|Nil|Console|System|Throwable|Math|StringBuilder|scala|java|"
            r"IndexOutOfBoundsException|ArithmeticException|NullPointerException|NoSuchElementException|MatchError|"
            r"ClassCastException|UnsupportedOperationException|StackOverflowError|NegativeArraySizeException|ArrayStoreException")


def mask(text):
    """`text` with the inside of comments, strings and character literals blanked, positions kept."""
    out, i, n = list(text), 0, len(text)

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "
    while i < n:
        two = text[i:i + 2]
        if two == "//":
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif two == "/*":
            depth, j = 1, i + 2             # Scala block comments nest
            while j < n and depth:
                if text[j:j + 2] == "/*":
                    depth, j = depth + 1, j + 2
                elif text[j:j + 2] == "*/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif text[i:i + 3] == '"""':
            j = text.find('"""', i + 3)
            j = n if j < 0 else j + 3
            while j < n and text[j] == '"':
                j += 1
            blank(i + 1, j - 1)
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] not in '"\n':
                j += 2 if text[j] == "\\" else 1
            blank(i + 1, j)
            i = j + 1
        elif text[i] == "'":
            m = re.match(r"'(?:\\u[0-9a-fA-F]{4}|\\.|[^'\\\n])'", text[i:])
            if m:
                blank(i + 1, i + m.end() - 1)
                i += m.end()
            else:
                i += 1
        else:
            i += 1
    return "".join(out)


def split_top(text):
    """The parts of a parameter list between commas that are not inside brackets."""
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]


def parse_type(t):
    """A declared type as a tree: a scalar name or (container, element tree). None when unknown."""
    t = re.sub(r"\s+", "", t or "")
    if t in SCALARS:
        return t
    m = re.match(r"^(List|Vector|Seq|Array)\[(.+)\]$", t)
    if m:
        inner = parse_type(m.group(2))
        return (m.group(1), inner) if inner else None
    return None


def type_text(tree):
    return tree if isinstance(tree, str) else "%s[%s]" % (tree[0], type_text(tree[1]))


def kind_of(tree):
    if tree is None:
        return None
    return SCALARS[tree] if isinstance(tree, str) else "list:" + kind_of(tree[1])


def string_literal(v):
    out = []
    for ch in v:
        if ch in '\\"':
            out.append("\\" + ch)
        elif ch in "\n\t\r\b":
            out.append({"\n": "\\n", "\t": "\\t", "\r": "\\r", "\b": "\\b"}[ch])
        elif 0x20 <= ord(ch) <= 0x7e:
            out.append(ch)
        else:
            raw = ch.encode("utf-16-be", "surrogatepass")
            out.extend("\\u%02x%02x" % (raw[k], raw[k + 1]) for k in range(0, len(raw), 2))
    return '"%s"' % "".join(out)


def float_literal(v):
    if v != v or v in (float("inf"), float("-inf")):
        raise Unreadable("a number that is not finite")
    return repr(v) if not repr(v).startswith("-") else "(%r)" % v


def value(v, tree):
    """The Scala expression that builds `v` with exactly the declared type."""
    if tree == "Int":
        return "%d" % v if v >= 0 else "(%d)" % v
    if tree == "Long":
        return "%dL" % v if v >= 0 else "(%dL)" % v
    if tree == "Boolean":
        return "true" if v else "false"
    if tree == "String":
        return string_literal(v)
    if tree == "Double":
        return float_literal(float(v))
    return "%s[%s](%s)" % (tree[0], type_text(tree[1]), ", ".join(value(x, tree[1]) for x in v))


def view(x, tree, depth=0):
    """The clause view of `x`: integers as BigInt, every sequence as a new immutable List."""
    if tree in ("Int", "Long"):
        return "BigInt(%s)" % x
    if isinstance(tree, str):
        return x
    e = "apE%d" % depth
    return "%s.toList.map(%s => %s)" % (x, e, view(e, tree[1], depth + 1))


PRELUDE = r"""
  var apRan: Int = 0
  var apFail: String = null
  private def apDec(x: Double): BigDecimal = {
    if (x.isNaN || x.isInfinite) throw new ArithmeticException("not a finite number")
    BigDecimal(x)
  }
  def apNorm(x: Any): Any = x match {
    case v: Byte => BigInt(v.toInt)
    case v: Short => BigInt(v.toInt)
    case v: Int => BigInt(v)
    case v: Long => BigInt(v)
    case v: Float => v.toDouble
    case v: Char => v.toString
    case v: Array[?] => v.toList.map(apNorm)
    case v: scala.collection.Seq[?] => v.toList.map(apNorm)
    case v => v
  }
  def apEq(a0: Any, b0: Any): Boolean = (apNorm(a0), apNorm(b0)) match {
    case (a: BigInt, b: BigInt) => a.bigInteger.compareTo(b.bigInteger) == 0
    case (a: Double, b: Double) => a == b
    case (a: BigInt, b: Double) => BigDecimal(a).compare(apDec(b)) == 0
    case (a: Double, b: BigInt) => apDec(a).compare(BigDecimal(b)) == 0
    case (a: List[?], b: List[?]) => a.length == b.length && a.zip(b).forall(apP => apEq(apP._1, apP._2))
    case (a, b) => a == b
  }
  def apLt(a: BigInt, b: BigInt): Boolean = a < b
  def apLt(a: Double, b: Double): Boolean = a < b
  def apLt(a: BigInt, b: Double): Boolean = BigDecimal(a) < apDec(b)
  def apLt(a: Double, b: BigInt): Boolean = apDec(a) < BigDecimal(b)
  def apLt(a: String, b: String): Boolean = a.compareTo(b) < 0
  def apLe(a: BigInt, b: BigInt): Boolean = a <= b
  def apLe(a: Double, b: Double): Boolean = a <= b
  def apLe(a: BigInt, b: Double): Boolean = BigDecimal(a) <= apDec(b)
  def apLe(a: Double, b: BigInt): Boolean = apDec(a) <= BigDecimal(b)
  def apLe(a: String, b: String): Boolean = a.compareTo(b) <= 0
  def apLen(x: String): BigInt = BigInt(x.length)
  def apLen(x: List[?]): BigInt = BigInt(x.length)
  private def apIdx(i: BigInt, n: Int): Int = {
    if (i < BigInt(0) || i >= BigInt(n)) throw new IndexOutOfBoundsException("clause index " + i)
    i.toInt
  }
  def apAt[T](x: List[T], i: BigInt): T = x(apIdx(i, x.length))
  def apAt(x: String, i: BigInt): String = x.charAt(apIdx(i, x.length)).toString
  def apAdd(a: BigInt, b: BigInt): BigInt = a + b
  def apAdd(a: Double, b: Double): Double = a + b
  def apAdd(a: BigInt, b: Double): Double = a.toDouble + b
  def apAdd(a: Double, b: BigInt): Double = a + b.toDouble
  def apAdd(a: String, b: String): String = a + b
  def apAdd[T](a: List[T], b: List[T]): List[T] = a ++ b
  def apSub(a: BigInt, b: BigInt): BigInt = a - b
  def apSub(a: Double, b: Double): Double = a - b
  def apSub(a: BigInt, b: Double): Double = a.toDouble - b
  def apSub(a: Double, b: BigInt): Double = a - b.toDouble
  def apMul(a: BigInt, b: BigInt): BigInt = a * b
  def apMul(a: Double, b: Double): Double = a * b
  def apMul(a: BigInt, b: Double): Double = a.toDouble * b
  def apMul(a: Double, b: BigInt): Double = a * b.toDouble
  def apNeg(a: BigInt): BigInt = -a
  def apNeg(a: Double): Double = -a
  def apAbs(a: BigInt): BigInt = a.abs
  def apAbs(a: Double): Double = scala.math.abs(a)
  def apMin(a: BigInt, b: BigInt): BigInt = if (a <= b) a else b
  def apMin(a: Double, b: Double): Double = scala.math.min(a, b)
  def apMin(a: List[BigInt]): BigInt = a.reduce((p, q) => if (p <= q) p else q)
  def apMax(a: BigInt, b: BigInt): BigInt = if (a >= b) a else b
  def apMax(a: Double, b: Double): Double = scala.math.max(a, b)
  def apMax(a: List[BigInt]): BigInt = a.reduce((p, q) => if (p >= q) p else q)
  def apTdiv(a: BigInt, b: BigInt): BigInt = a / b
  def apRem(a: BigInt, b: BigInt): BigInt = a % b
  def apFdiv(a: BigInt, b: BigInt): BigInt = {
    val q = a / b
    if ((a % b) != BigInt(0) && ((a < BigInt(0)) != (b < BigInt(0)))) q - BigInt(1) else q
  }
  def apFmod(a: BigInt, b: BigInt): BigInt = a - b * apFdiv(a, b)
  def apAll(lo: BigInt, hi: BigInt, f: BigInt => Boolean): Boolean = {
    var k = lo
    while (k < hi) { if (!f(k)) return false; k = k + BigInt(1) }
    true
  }
  def apAny(lo: BigInt, hi: BigInt, f: BigInt => Boolean): Boolean = {
    var k = lo
    while (k < hi) { if (f(k)) return true; k = k + BigInt(1) }
    false
  }
  def apRuntime(t: Throwable): Boolean = t match {
    case _: IndexOutOfBoundsException | _: ArithmeticException | _: NullPointerException |
         _: NoSuchElementException | _: MatchError | _: ClassCastException |
         _: UnsupportedOperationException | _: StackOverflowError |
         _: NegativeArraySizeException | _: ArrayStoreException => true
    case _ => false
  }
  def apJson(s0: String): String = {
    val s = if (s0.length > 300) s0.substring(0, 300) + "..." else s0
    val b = new StringBuilder("\"")
    var k = 0
    while (k < s.length) {
      val c = s.charAt(k)
      if (c == '"' || c == '\\') { b.append('\\'); b.append(c) }
      else if (c >= ' ' && c <= '~') b.append(c)
      else b.append(String.format("\\u%04x", Integer.valueOf(c.toInt)))
      k += 1
    }
    b.append('"')
    b.toString
  }
  def apShow(x0: Any): String = (if (x0.isInstanceOf[Char]) x0 else apNorm(x0)) match {
    case null => "null"
    case s: String => apJson(s)
    case l: List[?] => l.map(apShow).mkString("[", ", ", "]")
    case v => String.valueOf(v)
  }
  def apFailure(i: Int, clause: Int, outcome: String): String =
    "{\"case\": " + i + ", \"clause\": " + clause + ", \"outcome\": " + apJson(outcome) + "}"
"""

MODS = (r"(?:(?:private|protected|final|override|inline|transparent|infix|implicit|sealed|abstract|open|case|lazy|opaque)"
        r"(?:\[\w+\])?\s+|@\w+(?:\([^)\n]*\))?\s+)*")
HEAD = re.compile(r"^([ \t]*)(" + MODS + r")def\s+([A-Za-z_]\w*|`[^`\n]+`)[ \t]*(\[)?", re.M)
TAIL = re.compile(r"\s*(?::\s*((?:[^=\n]|=>)+?))?\s*=(?![=>])")
TEMPLATE = re.compile(r"^[ \t]*(" + MODS + r")(object|class|trait|enum|given|extension|package)\b[ \t]*([A-Za-z_]\w*)?")
STATE = re.compile(r"^[ \t]*" + MODS + r"var\s+[A-Za-z_]\w*", re.M)


def container(code, pos):
    """Where the declaration that starts on the line of `pos` sits: ("top",), ("object", name) for a
    public object at the top level, ("member", kind) for any other class, trait or object, or
    ("local",) inside a function body or anything else. Both the brace and the indentation syntax."""
    stack = []
    for k in range(pos):
        if code[k] == "{":
            stack.append(k)
        elif code[k] == "}" and stack:
            stack.pop()
    start = code.rfind("\n", 0, pos) + 1
    row = code[start:code.find("\n", start) if code.find("\n", start) >= 0 else len(code)]
    indent = len(row) - len(row.lstrip(" \t"))
    inner = stack[-1] if stack else -1
    floor = code.find("\n", inner) + 1 if inner >= 0 else 0       # lines after the line of the open brace
    lines = code[floor:start].split("\n") if start > floor else []
    above = None
    for prev in reversed(lines):
        if prev.strip() and len(prev) - len(prev.lstrip(" \t")) < indent:
            above = prev
            break

    def template(head, depth_ok):
        m = TEMPLATE.match(head)
        if not m or re.search(r"\b(?:def|val|var)\b", head[:m.start(2)]):
            return ("local",)
        public = not re.search(r"\b(?:private|protected)\b", m.group(1))
        at_left = not head[:1].isspace()
        if m.group(2) == "object" and m.group(3) and public and at_left and depth_ok:
            return ("object", m.group(3))
        return ("member", m.group(2))
    if above is not None:
        if above.rstrip().endswith(":"):
            return template(above, not stack)
        return ("local",)
    if inner < 0:
        return ("top",) if indent == 0 else ("local",)
    head_start = code.rfind("\n", 0, inner) + 1
    head = code[head_start:inner]
    while not head.strip() and head_start > 0:          # the brace on a line of its own
        prev_start = code.rfind("\n", 0, head_start - 1) + 1
        head, head_start = code[prev_start:head_start - 1], prev_start
    if re.search(r"=\s*$", head):
        return ("local",)
    return template(head, len(stack) == 1)


class Scala(Language):
    name = "scala"
    suffixes = (".scala",)
    needs = ("scalac", "java")
    file = "unit.scala"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # nothing that reaches outside the function, depends on the moment or on chance, keeps state
    # between calls, or could stand in for a name the harness relies on, is run on generated inputs
    refuse = (
        r"^[ \t]*import\s+(?!scala\.(?:math|collection)(?:\.\w+)*(?:\.(?:\*|_|\{[^}\n]*\}))?\s*$|"
        r"scala\.annotation\.tailrec\s*$)[^\n]*",
        r"\bjava\.(?:io|net|nio|time|sql|awt|security|util\.(?:Scanner|Date|Random|Timer|concurrent|prefs)|"
        r"lang\.(?:reflect|Process|Runtime|System|Thread|Class|invoke))",
        r"\bjavax\.\w+",
        r"\bscala\.(?:io|sys|concurrent|reflect|quoted|compiletime|util\.(?:Random|Using|Properties))\b",
        r"\bsys\s*\.", r"\bSystem\s*\.", r"\bRuntime\b", r"\bThread\b", r"\bFuture\b", r"\bRandom\b", r"\bAwait\b",
        r"\bProcessBuilder\b", r"\bProcess\s*\(", r"\bSource\s*\.", r"\bStdIn\b", r"\breadLine\b", r"\breadInt\b",
        r"\bClassLoader\b", r"\bClass\.forName\b", r"\bgetClass\b", r"\bclassOf\b", r"\bFile\s*\(",
        r"\.\s*(?:shuffle|nextInt|nanoTime|currentTimeMillis)\b",
        r"@main\b", r"\bextends\s+App\b", r"\bdef\s+main\s*\(",
        r"^println\b[^\n]*",                                    # a statement at the top level
        r"^(?:(?:private|protected|final|lazy)(?:\[\w+\])?\s+)*var\s+\w+",       # state at the top level
        r"^[ \t]*package\s+object\b", r"^[ \t]*package\s+[\w.]+\s*[:{]",
        r"\b(?:def|val|var|given|object|class|trait|enum|type)\s+[aA]p[A-Z]\w*",
        r"\b(?:def|val|var|given|object|class|trait|enum|type)\s+(?:%s)\b" % RESERVED,
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        code = mask(text)
        shared = None
        for m in STATE.finditer(code):
            where = container(code, m.start())
            if where[0] != "local":
                shared = "a `var` outside a function (state kept between calls)"
                break
        out = []
        for m in HEAD.finditer(code):
            at_def = code.rindex("def", m.start(), m.start(3))
            where = container(code, at_def)
            if where[0] == "local":
                continue
            fname = m.group(3)
            why = shared
            if where[0] == "member":
                why = "this (a member of a %s, not a function of the file or of a top-level object)" % where[1]
            elif m.group(4):
                why = why or "a type parameter"
            elif re.search(r"\b(?:implicit|infix|transparent|override|protected|abstract)\b", m.group(2)):
                why = why or "a function with the modifier %s" % m.group(2).strip()
            elif where[0] == "object" and re.search(r"\bprivate\b", m.group(2)):
                why = why or "a private member"
            elif fname in MEMBERS or fname.startswith("`"):
                why = why or "a function with the name %s" % fname
            # the parameter lists
            j, lists = m.end(), []
            if m.group(4):                      # skip the type parameters
                depth = 1
                while j < len(code) and depth:
                    depth += {"[": 1, "]": -1}.get(code[j], 0)
                    j += 1
            while True:
                k = j
                while k < len(code) and code[k] in " \t":
                    k += 1
                if k >= len(code) or code[k] != "(":
                    break
                depth, e = 1, k + 1
                while e < len(code) and depth:
                    depth += {"(": 1, ")": -1}.get(code[e], 0)
                    e += 1
                if depth:
                    break
                lists.append((k + 1, e - 1))
                j = e
            tail = TAIL.match(code, j)
            if not tail:
                continue                        # no body: an abstract member
            params = []
            for a, b in lists:
                inside, masked = text[a:b], code[a:b]
                if re.match(r"\s*(?:using|implicit)\b", masked):
                    why = why or "a using or implicit parameter"
                at = 0
                for part in split_top(masked):
                    at = masked.index(part, at)
                    raw = inside[at:at + len(part)]
                    at += len(part)
                    pm = re.match(r"^([A-Za-z_]\w*)\s*:\s*([^=]+)$", raw, re.S)
                    if not pm or "=>" in raw:   # a default value, a by-name or function parameter, a modifier
                        nm = re.match(r"^(?:@\w+(?:\([^)]*\))?\s+)*(?:(?:inline|using|implicit)\s+)*([A-Za-z_]\w*)", raw)
                        params.append((nm.group(1) if nm else raw.split(":")[0].strip(), None))
                        continue
                    pname, ptype = pm.group(1), pm.group(2).strip()
                    if pname == "result" or pname.startswith("old_") or re.match(r"^[aA]p[A-Z]", pname):
                        ptype = None            # the harness could not tell it from its own names
                    params.append((pname, ptype))
            if len(lists) > 1:
                why = why or "more than one parameter list"
            ret = (tail.group(1) or "").strip() or None
            out.append({"name": fname, "line": text.count("\n", 0, code.rindex("def", m.start(), m.start(3))) + 1, "params": params, "ret": ret,
                        "call": fname if where[0] == "top" else "%s.%s" % (where[1], fname) if where[0] == "object" else fname,
                        "parens": bool(lists), "_why": why})
        seen = {}
        for f in out:
            seen[f["name"]] = seen.get(f["name"], 0) + 1
        for f in out:
            why = f.pop("_why") or ("a function whose name is declared more than once" if seen[f["name"]] > 1 else None)
            if why:                             # refused by the core: no values can be made for it
                f["params"] = [(why, None)] + [(p, None) for p, _ in f["params"]]
        return out

    def kind(self, type_text_):
        return kind_of(parse_type(type_text_))

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        """A constant of a clause (case values are printed by `value`, with their declared type)."""
        if kind == "bool":
            return "true" if v else "false"
        if kind == "int":
            return 'BigInt("%d")' % v
        if kind == "float":
            return float_literal(v)
        if kind == "str":
            return string_literal(v)
        raise Unreadable("a constant of another kind")

    def length(self, x):
        return "apLen(%s)" % x

    def index(self, x, i):
        return "apAt(%s, %s)" % (x, i)

    def equal(self, a, b, negate=False):
        return "(%sapEq(%s, %s))" % ("!" if negate else "", a, b)

    def forall(self, var, lo, hi, body, every=True):
        return "ap%s(%s, %s, (%s: BigInt) => %s)" % ("All" if every else "Any", lo, hi, var, body)

    def each(self, var, xs, body, every=True):
        return "%s.%s(%s => %s)" % (xs, "forall" if every else "exists", var, body)

    def call(self, f, args):
        if f == "abs" and len(args) == 1:
            return "apAbs(%s)" % args[0]
        if f in ("min", "max") and args:
            name = "apMin" if f == "min" else "apMax"
            if len(args) == 1:
                return "%s(%s)" % (name, args[0])
            acc = args[0]
            for a in args[1:]:
                acc = "%s(%s, %s)" % (name, acc, a)
            return acc
        if f in ("fdiv", "fmod", "tdiv", "rem") and len(args) == 2:
            return "ap%s(%s, %s)" % (f.capitalize(), args[0], args[1])
        raise Unreadable("%s with %d arguments" % (f, len(args)))

    def ternary(self, c, a, b):
        return "(if (%s) %s else %s)" % (c, a, b)

    def expr(self, n, params, bound=(), old=False):
        go = lambda x: self.expr(x, params, bound, old)
        if isinstance(n, ast.Name) and n.id in bound and not re.match(r"^[A-Za-z_]\w*$", n.id):
            raise Unreadable("the name %s" % n.id)
        # exact arithmetic over BigInt: a clause is about integers, not about 32- or 64-bit words
        if isinstance(n, ast.BinOp) and type(n.op) in (ast.Add, ast.Sub, ast.Mult):
            return "ap%s(%s, %s)" % ({ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul"}[type(n.op)], go(n.left), go(n.right))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return "apNeg(%s)" % go(n.operand)
        if isinstance(n, ast.Compare) and all(type(op) in (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE) for op in n.ops):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    parts.append(self.equal(a, b, isinstance(op, ast.NotEq)))
                elif isinstance(op, ast.Lt):
                    parts.append("apLt(%s, %s)" % (a, b))
                elif isinstance(op, ast.LtE):
                    parts.append("apLe(%s, %s)" % (a, b))
                elif isinstance(op, ast.Gt):
                    parts.append("apLt(%s, %s)" % (b, a))
                else:
                    parts.append("apLe(%s, %s)" % (b, a))
            return "(%s)" % " && ".join(parts)
        return Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        args = ["apA%d" % i for i in range(len(names))]
        ret = parse_type(fn.get("ret")) if fn.get("ret") else None
        if ret is None and any(re.search(r"\bresult\b", c) for c in ensures):
            raise Unreadable("the result type %s is not one the clauses can read" % (
                fn.get("ret") or "(not declared)"))
        if not fn.get("parens") and names:
            raise Unreadable("the parameter list could not be read")
        sig = ", ".join("%s: %s" % (a, type_text(t)) for a, t in zip(args, trees))
        views = lambda prefix, pad: "".join("%sval %s%s = %s\n" % (pad, prefix, p, view(a, t))
                                            for p, a, t in zip(names, args, trees))
        checks = "".join(
            "          {\n"
            "            val apC: Option[Boolean] = try { Some(%s) } catch { case apT: Throwable => None }\n"
            "            if (apC == Some(true)) apHeld(%d) += 1\n"
            "            else if (apC == Some(false) && apFail == null) apFail = apFailure(apI, %d, apShow(apRaw))\n"
            "          }\n" % (c, j, j) for j, c in enumerate(ensures))
        # the only names in scope of this forwarder are its own: no parameter can hide the function
        forward = "  def apCall(%s) = %s%s\n" % (sig, fn["call"], "(%s)" % ", ".join(args) if fn.get("parens") else "")
        one = (
            "  def apOne(apI: Int%s): Unit = if (apFail == null && apRan < %d) {\n"
            "    val apPre: Boolean = try {\n%s"
            "      (%s)\n"
            "    } catch { case apT: Throwable => false }\n"
            "    if (apPre) {\n"
            # the entry values: new immutable lists, made before the call
            "%s"
            # a failure the runtime raised is a failure of the function; anything else it threw
            # (require: IllegalArgumentException) is its own decision: neither a failure nor a pass
            "      val apGot = try { Some(apCall(%s)) } catch {\n"
            "        case apT: Throwable => { if (apRuntime(apT)) apFail = apFailure(apI, -1, apT.toString); None }\n"
            "      }\n"
            "      if (apGot.nonEmpty) {\n"
            "        val apRaw = apGot.get\n"
            "        try {\n%s"
            "          val result = %s\n%s"
            "          if (apFail == null) apRan += 1\n"
            "        } catch { case apT: Throwable => () }\n"
            "      }\n"
            "    }\n"
            "  }\n" % ("".join(", " + s for s in sig.split(", ") if s), WANTED, views("", "      "),
                       " && ".join(requires) or "true", views("old_", "      "), ", ".join(args),
                       views("", "          "), view("apRaw", ret) if ret else "apRaw", checks))
        chunks, calls = [], []
        for start in range(0, len(cases), CHUNK):
            body = "".join("    apOne(%d%s)\n" % (i, "".join(", " + value(v, t) for v, t in zip(cases[i], trees)))
                           for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("  def apRun%d(): Unit = {\n%s  }\n" % (len(chunks), body))
            calls.append("    apRun%d()\n" % (len(chunks) - 1))
        go = (
            "  def apGo(): Unit = {\n"
            # what the function prints must not be read as the result line
            "    val apOut = java.lang.System.out\n"
            "    val apNull = new java.io.PrintStream(java.io.OutputStream.nullOutputStream())\n"
            "    java.lang.System.setOut(apNull)\n"
            "    Console.withOut(apNull) {\n%s"
            "    }\n"
            "    apOut.println(\"{\\\"ran\\\": \" + apRan + \", \\\"failure\\\": \" + (if (apFail == null) \"null\" else apFail)"
            " + \", \\\"held\\\": \" + apHeld.mkString(\"[\", \", \", \"]\") + \"}\")\n"
            "  }\n" % "".join("  " + c for c in calls))
        package = ".".join(re.findall(r"^package[ \t]+([\w.]+)[ \t]*$", mask(source), re.M))
        return ("%s\n\nobject ApH {\n%s  val apHeld: Array[Int] = new Array[Int](%d)\n%s%s%s%s}\n\n"
                "object ApMain {\n  def main(args: Array[String]): Unit = ApH.apGo()\n}\n// ap-main: %sApMain\n"
                % (source, PRELUDE, len(ensures), forward, one, "".join(chunks), go, package + "." if package else ""))

    @staticmethod
    def library():
        """The jars a compiled program needs, from the distribution that `scalac` belongs to."""
        from ..backends import find_tool
        tool = find_tool("scalac")
        if not tool:
            return []
        home = os.path.dirname(os.path.dirname(os.path.realpath(tool)))
        found = []
        for base in (home, os.path.join(home, "libexec")):
            for pattern in ("scala-library*.jar", "scala3-library_3*.jar"):
                found += sorted(glob.glob(os.path.join(base, "**", pattern), recursive=True))
            if found:
                break
        return found

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        jars = self.library()
        if not jars:
            return [(["sh", "-c", "echo 'not tested: the Scala library jars were not found next to scalac' >&2; exit 1"], 10)]
        with open(path, encoding="utf-8") as fh:
            main = re.findall(r"^// ap-main: ([\w.]+)$", fh.read(), re.M)[-1]
        return [([find_tool("scalac"), "-nowarn", "-d", real, os.path.join(real, os.path.basename(path))], 240),
                ([find_tool("java"), "-Xss8m", "-XX:TieredStopAtLevel=1", "-cp", os.pathsep.join([real] + jars), main], 60)]

    def environment(self, work):
        env = dict(os.environ)
        # nothing is downloaded and nothing is written outside the work folder
        cache = os.path.join(work, ".cache")
        env.update({"COURSIER_CACHE": os.path.join(cache, "coursier"), "COURSIER_MODE": "offline",
                    "SCALA_CLI_HOME": os.path.join(cache, "scala-cli"), "XDG_CACHE_HOME": cache,
                    "XDG_CONFIG_HOME": os.path.join(cache, "config"), "XDG_DATA_HOME": os.path.join(cache, "data")})
        from ..backends import find_tool
        java = find_tool("java")
        if java and not env.get("JAVA_HOME"):
            env["JAVA_HOME"] = os.path.dirname(os.path.dirname(os.path.realpath(java)))
        return env


LANGUAGE = Scala()
