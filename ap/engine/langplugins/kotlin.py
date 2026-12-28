"""Kotlin, tested against its contract (no proof method here).

The harness is the user's file unchanged, followed by helpers and a `main`. Each generated case is
a call `apOne(i, <literals of exactly the declared parameter types>)`, so no cast stands between
the printed input and the value the real function receives.

Clauses are evaluated over a view of the values in which every integer is a Long, every list or
array is a List, and every integer of a clause is a BigInteger, so nothing wraps there. A clause whose evaluation
throws is neither a failure nor a pass for that case: the case is then not counted in `ran`.
`ran` counts only the cases on which the real function returned and every printed `ensures`
clause evaluated to true.
"""
import ast
import os
import re

from ..langtest import Language, Unreadable

SCALARS = {"Int": "int", "Long": "int", "Boolean": "bool", "String": "str", "Double": "float"}
CONTAINERS = {"List": "kotlin.collections.listOf", "MutableList": "kotlin.collections.mutableListOf",
              "Array": "kotlin.arrayOf"}
CHUNK = 20          # cases per generated function: a JVM method holds at most 64 KB of code
WANTED = 200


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
            depth, j = 1, i + 2             # Kotlin block comments nest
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
        if ch in "(<[{":
            depth += 1
        elif ch in ")]}" or (ch == ">" and text[i - 1:i] != "-"):
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]


def parse_type(t):
    """A declared type as a tree: "Int", "IntArray", or (container, element tree). None when unknown."""
    t = re.sub(r"\s+", "", t or "")
    if t in SCALARS or t == "IntArray":
        return t
    m = re.match(r"^(List|MutableList|Array)<(.+)>$", t)
    if m:
        inner = parse_type(m.group(2))
        return (m.group(1), inner) if inner else None
    return None


def type_text(tree):
    return tree if isinstance(tree, str) else "%s<%s>" % (tree[0], type_text(tree[1]))


def kind_of(tree):
    if tree is None:
        return None
    if tree == "IntArray":
        return "list:int"
    if isinstance(tree, str):
        return SCALARS[tree]
    return "list:" + kind_of(tree[1])


def string_literal(v):
    out = []
    for ch in v:
        if ch in '\\"$':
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
    return repr(v) if v >= 0 and not str(v).startswith("-") else "(%r)" % v


def value(v, tree):
    """The Kotlin expression that builds `v` with exactly the declared type."""
    if tree == "Int":
        if v == -(2 ** 31):
            return "Int.MIN_VALUE"          # -2147483648 is read as a Long
        return "%d" % v if v >= 0 else "(%d)" % v
    if tree == "Long":
        if v == -(2 ** 63):
            return "Long.MIN_VALUE"
        return "%dL" % v if v >= 0 else "(%dL)" % v
    if tree == "Boolean":
        return "true" if v else "false"
    if tree == "String":
        return string_literal(v)
    if tree == "Double":
        return float_literal(float(v))
    if tree == "IntArray":
        return "kotlin.intArrayOf(%s)" % ", ".join(value(x, "Int") for x in v)
    return "%s<%s>(%s)" % (CONTAINERS[tree[0]], type_text(tree[1]), ", ".join(value(x, tree[1]) for x in v))


def view(x, tree, depth=0):
    """The expression giving the clause view of `x`: integers as BigInteger, lists and arrays as new Lists."""
    if tree in ("Int", "Long"):
        return "apInt(%s.toLong())" % x
    if isinstance(tree, str) and tree != "IntArray":
        return x
    e = "apE%d" % depth
    return "%s.map { %s -> %s }" % (x, e, view(e, "Int" if tree == "IntArray" else tree[1], depth + 1))


PRELUDE = r"""
private var apRan = 0
private var apFail: String? = null

private typealias ApI = java.math.BigInteger
private fun apInt(x: Long): ApI = ApI.valueOf(x)
private operator fun ApI.compareTo(b: Double): Int = java.math.BigDecimal(this).compareTo(apDec(b))
private operator fun Double.compareTo(b: ApI): Int = apDec(this).compareTo(java.math.BigDecimal(b))
private fun apSpan(lo: ApI, hi: ApI): Sequence<ApI> = generateSequence(lo) { it + ApI.ONE }.takeWhile { it < hi }
private fun apNorm(x: Any?): Any? = when (x) {
    is Byte -> apInt(x.toLong())
    is Short -> apInt(x.toLong())
    is Int -> apInt(x.toLong())
    is Long -> apInt(x)
    is Float -> x.toDouble()
    is Char -> x.toString()
    is IntArray -> x.map { apInt(it.toLong()) }
    is LongArray -> x.map { apInt(it) }
    is ShortArray -> x.map { apInt(it.toLong()) }
    is ByteArray -> x.map { apInt(it.toLong()) }
    is DoubleArray -> x.toList()
    is FloatArray -> x.map { it.toDouble() }
    is BooleanArray -> x.toList()
    is CharArray -> x.map { it.toString() }
    is Array<*> -> x.toList()
    else -> x
}
private fun apEq(a0: Any?, b0: Any?): Boolean {
    val a = apNorm(a0)
    val b = apNorm(b0)
    if (a is ApI && b is ApI) return a == b
    if (a is Double && b is Double) return a.toDouble() == b.toDouble()
    if (a is ApI && b is Double) return java.math.BigDecimal(a).compareTo(apDec(b)) == 0
    if (a is Double && b is ApI) return apDec(a).compareTo(java.math.BigDecimal(b)) == 0
    if (a is List<*> && b is List<*>) {
        if (a.size != b.size) return false
        for (apK in a.indices) { if (!apEq(a[apK], b[apK])) return false }
        return true
    }
    return a == b
}
private fun apDec(x: Double): java.math.BigDecimal {
    if (x.isNaN() || x.isInfinite()) throw ArithmeticException("not a finite number")
    return java.math.BigDecimal(x)
}
private fun apLen(x0: Any?): ApI {
    val x = apNorm(x0)
    return when (x) {
        is CharSequence -> apInt(x.length.toLong())
        is Collection<*> -> apInt(x.size.toLong())
        is Map<*, *> -> apInt(x.size.toLong())
        else -> throw IllegalStateException("no length")
    }
}
private fun apIdx(i: ApI, n: Int): Int {
    if (i.signum() < 0 || i >= apInt(n.toLong())) throw IndexOutOfBoundsException("clause index " + i)
    return i.toInt()
}
private fun <T> apAt(x: List<T>, i: ApI): T = x[apIdx(i, x.size)]
private fun apAt(x: String, i: ApI): String = x[apIdx(i, x.length)].toString()
private fun apAdd(a: ApI, b: ApI): ApI = a.add(b)
private fun apAdd(a: Double, b: Double): Double = a + b
private fun apAdd(a: ApI, b: Double): Double = a.toDouble() + b
private fun apAdd(a: Double, b: ApI): Double = a + b.toDouble()
private fun apAdd(a: String, b: String): String = a + b
private fun <T> apAdd(a: List<T>, b: List<T>): List<T> = a + b
private fun apSub(a: ApI, b: ApI): ApI = a.subtract(b)
private fun apSub(a: Double, b: Double): Double = a - b
private fun apSub(a: ApI, b: Double): Double = a.toDouble() - b
private fun apSub(a: Double, b: ApI): Double = a - b.toDouble()
private fun apMul(a: ApI, b: ApI): ApI = a.multiply(b)
private fun apMul(a: Double, b: Double): Double = a * b
private fun apMul(a: ApI, b: Double): Double = a.toDouble() * b
private fun apMul(a: Double, b: ApI): Double = a * b.toDouble()
private fun apNeg(a: ApI): ApI = a.negate()
private fun apNeg(a: Double): Double = -a
private fun apAbs(a: ApI): ApI = a.abs()
private fun apAbs(a: Double): Double = kotlin.math.abs(a)
private fun apMin(a: ApI, b: ApI): ApI = if (a <= b) a else b
private fun apMin(a: Double, b: Double): Double = kotlin.math.min(a, b)
private fun apMin(a: List<ApI>): ApI = a.reduce { p, q -> if (p <= q) p else q }
private fun apMax(a: ApI, b: ApI): ApI = if (a >= b) a else b
private fun apMax(a: Double, b: Double): Double = kotlin.math.max(a, b)
private fun apMax(a: List<ApI>): ApI = a.reduce { p, q -> if (p >= q) p else q }
private fun apFdiv(a: ApI, b: ApI): ApI {
    val qr = a.divideAndRemainder(b)            // a zero divisor throws: the clause has no value
    return if (qr[1].signum() != 0 && qr[1].signum() != b.signum()) qr[0].subtract(ApI.ONE) else qr[0]
}
private fun apFmod(a: ApI, b: ApI): ApI = a.subtract(b.multiply(apFdiv(a, b)))
private fun apTdiv(a: ApI, b: ApI): ApI = a.divide(b)
private fun apRem(a: ApI, b: ApI): ApI = a.rem(b)
private fun apRuntime(t: Throwable): Boolean =
    t is IndexOutOfBoundsException || t is ArithmeticException || t is NullPointerException ||
    t is NoSuchElementException || t is ClassCastException || t is StackOverflowError ||
    t is NegativeArraySizeException || t is ArrayStoreException || t is java.util.ConcurrentModificationException
private fun apJson(s: String): String {
    val b = StringBuilder("\"")
    for (c in (if (s.length > 300) s.substring(0, 300) + "..." else s)) {
        if (c == '"' || c == '\\') { b.append('\\'); b.append(c) }
        else if (c.code in 32..126) b.append(c)
        else { b.append("\\u"); b.append(c.code.toString(16).padStart(4, '0')) }
    }
    b.append('"')
    return b.toString()
}
private fun apShow(x0: Any?): String {
    val x = if (x0 is Char) x0 else apNorm(x0)
    return when (x) {
        null -> "null"
        is String -> apJson(x)
        is List<*> -> x.joinToString(", ", "[", "]") { apShow(it) }
        else -> x.toString()
    }
}
private fun apFailure(i: Int, clause: Int, outcome: String): String =
    "{\"case\": " + i + ", \"clause\": " + clause + ", \"outcome\": " + apJson(outcome) + "}"
"""


def taken(text, generated):
    """A name that the file declares at top level and the generated text uses, or None."""
    code = mask(text)
    if "`" in code or re.search(r"\b[aA]p[A-Z]|\bapcheck\b", text):
        return "a name of the test program"
    # names behind a full path are found whatever the file declares
    rest = re.sub(r"\b(?:java|kotlin)(?:\.\w+)+", " ", mask(generated))
    used = set(re.findall(r"[A-Za-z_]\w*", rest))
    # names that do not follow a dot (`0..n` is a range): a function that is no extension can only stand in for one of these
    bare = set(re.findall(r"(?:(?<![\w.])|(?<=\.\.))[A-Za-z_]\w*", re.sub(r"\.\s+", ".", rest)))
    depth, top = 0, []
    for ch in code:
        if ch == "}":
            depth -= 1
        top.append(ch if depth == 0 else "\n" if ch == "\n" else " ")
        if ch == "{":
            depth += 1
    flat = "".join(top)
    names = re.findall(r"\b(?:class|interface|object|typealias)\s+(\w+)", flat)
    plain = r"\bfun\s+(?:<[^<>()]*>\s*)?(\w+)\s*\("
    own = re.findall(plain, flat)
    names += re.findall(r"\bfun\b[^(]*?(\w+)\s*\(", re.sub(r"\bfun\s*\(", " ", re.sub(plain, " ", flat)))
    names += re.findall(r"\b(?:val|var)\b[^=:\n]*?(\w+)\s*(?:[:=\n]|\bby\b|\bget\b)", flat)
    # an extension on a function type, or a receiver with brackets: the name is the last word before `(`
    names += re.findall(r"\bfun\b[^={]*?\.\s*(\w+)\s*\(", re.sub(plain, " (", flat))
    return next((n for n in names if n in used), None) or next((n for n in own if n in bare), None)


class Kotlin(Language):
    name = "kotlin"
    suffixes = (".kt",)
    needs = ("kotlinc", "java")
    file = "unit.kt"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # nothing that reaches outside the function, depends on the moment or on chance, or could
    # stand in for a name the harness relies on, is run on generated inputs
    refuse = (
        r"^[ \t]*import\s+(?!kotlin\.(?:math|collections|text)\.[\w.*]+\s*$)[^\n]*",
        r"\bjava\.(?:io|net|nio|time|sql|awt|security|util\.(?:Scanner|Date|Random|Timer|concurrent|prefs)|"
        r"lang\.(?:reflect|Process|Runtime|System|Thread|Class|invoke))",
        r"\bkotlin\.(?:system|io|concurrent|random|reflect|time|jvm|native)\b", r"\bkotlinx\.",
        r"\bSystem\s*\.", r"\bRuntime\b", r"\bProcessBuilder\b", r"\bThread\b", r"\bFile\s*\(",
        r"\breadLine\b", r"\breadln\b", r"\bRandom\b", r"\.\s*(?:random|shuffled|shuffle)\s*\(",
        r"\bsuspend\b", r"\brunBlocking\b", r"\bGlobalScope\b", r"\bCoroutine\w*", r"\basync\s*[{(]", r"\blaunch\s*[{(]",
        r"\bexitProcess\b", r"::class\b", r"\bjavaClass\b", r"\bClass\.forName\b", r"\bClassLoader\b",
        r"^[ \t]*(?:\w+\s+)*fun\s+main\s*\(",
        r"\bfun\s+(?:<[^>]*>\s*)?ap[A-Z]\w*", r"\b(?:val|var)\s+ap[A-Z]\w*",
        # a top-level variable: the function's answer could depend on the calls made before
        r"^(?:(?:private|internal|public|lateinit)\s+)*var\s+\w+",
        # a declaration that takes the name of a type or function the harness uses
        r"\b(?:class|interface|object|typealias)\s+(?:Int|Long|Boolean|String|Double|List|MutableList|Array|IntArray|"
        r"Any|Unit|Math|Throwable|Collection|Map|CharSequence|StringBuilder|kotlin|java)\b",
        r"\b(?:val|var|fun)\s+(?:kotlin|java|Math)\b",
    )
    HEAD = re.compile(
        r"^([ \t]*)((?:(?:public|private|internal|protected|inline|tailrec|operator|infix|suspend|override|open|"
        r"final|external|actual|expect)\s+)*)fun\s+(<[^(]*?>\s*)?([A-Za-z_][\w<>,?\s.]*\.)?([A-Za-z_]\w*)\s*\(", re.M)
    TAIL = re.compile(r"\s*(?::\s*([^={]+?))?\s*(\{|=(?!=))")

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        code = mask(text)
        out = []
        for m in self.HEAD.finditer(code):
            depth, j = 1, m.end()
            while j < len(code) and depth:
                depth += {"(": 1, ")": -1}.get(code[j], 0)
                j += 1
            if depth:
                continue
            tail = self.TAIL.match(code, j)
            if not tail:
                continue                    # no body: an abstract or interface member
            inside = text[m.end():j - 1]
            masked_inside = code[m.end():j - 1]
            why = None
            if m.group(1) or code.count("{", 0, m.start()) != code.count("}", 0, m.start()):
                why = "this (a member or local function)"
            elif m.group(4):
                why = "this (an extension function)"
            elif m.group(3) or (tail.group(1) and re.search(r"\bwhere\b", tail.group(1))):
                why = "a type parameter"
            elif re.search(r"\b(?:suspend|operator|infix|external|expect|actual)\b", m.group(2)):
                why = "a function with the modifier %s" % m.group(2).strip()
            params = []
            # split on the masked text so that a comma inside a default string does not split
            cuts, at = [], 0
            for part in split_top(masked_inside):
                at = masked_inside.index(part, at)
                cuts.append(inside[at:at + len(part)])
                at += len(part)
            for part in cuts:
                pm = re.match(r"^([A-Za-z_]\w*)\s*:\s*([^=]+)$", part, re.S)
                if not pm:                  # a default value, vararg, an annotation or a modifier
                    nm = re.match(r"^(?:@\w+(?:\([^)]*\))?\s+)*(?:(?:vararg|noinline|crossinline)\s+)*([A-Za-z_]\w*)", part)
                    params.append((nm.group(1) if nm else part.split(":")[0].strip(), None))
                    continue
                pname, ptype = pm.group(1), pm.group(2).strip()
                if pname == "result" or pname.startswith("old_") or re.match(r"^ap[A-Z]", pname):
                    ptype = None            # the harness could not tell it from its own names
                params.append((pname, ptype))
            ret = (tail.group(1) or "").strip() or None
            out.append({"name": m.group(5), "line": text.count("\n", 0, m.start()) + 1, "params": params, "ret": ret,
                        "_why": why})
        seen = {}
        for f in out:
            seen[f["name"]] = seen.get(f["name"], 0) + 1
        for f in out:
            why = f.pop("_why") or ("an overloaded function" if seen[f["name"]] > 1 else None)
            if why:                         # refused by the core: no values can be made for it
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
            return "ApI(\"%d\")" % v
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
        return "apSpan(%s, %s).%s { %s -> %s }" % (lo, hi, "all" if every else "any", var, body)

    def each(self, var, xs, body, every=True):
        return "%s.%s { %s -> %s }" % (xs, "all" if every else "any", var, body)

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
        # exact arithmetic: a clause is about integers, not about 32- or 64-bit words
        if isinstance(n, ast.BinOp) and type(n.op) in (ast.Add, ast.Sub, ast.Mult):
            return "ap%s(%s, %s)" % ({ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul"}[type(n.op)],
                                     self.expr(n.left, params, bound, old), self.expr(n.right, params, bound, old))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return "apNeg(%s)" % self.expr(n.operand, params, bound, old)
        return Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        args = ["apA%d" % i for i in range(len(names))]
        ret = parse_type(fn.get("ret")) if fn.get("ret") else None
        sig = "".join(", %s: %s" % (a, type_text(t)) for a, t in zip(args, trees))
        views = lambda prefix, pad: "".join("%sval %s%s = %s\n" % (pad, prefix, p, view(a, t))
                                            for p, a, t in zip(names, args, trees))
        checks = "".join(
            "        run {\n"
            "            val apC: Boolean? = try { (%s) } catch (apT: Throwable) { null }\n"
            "            if (apC == null) apAll = false\n"
            "            else if (!apC && apFail == null) apFail = apFailure(apI, %d, apShow(apRaw))\n"
            "        }\n" % (c, j) for j, c in enumerate(ensures))
        one = (
            "private fun apOne(apI: Int%s) {\n"
            "    if (apFail != null || apRan >= %d) return\n"
            "    var apPre = false\n"
            "    try {\n%s"
            "        apPre = (%s)\n"
            "    } catch (apT: Throwable) { apPre = false }\n"
            "    if (!apPre) return\n"
            # the entry values, copied before the call
            "%s"
            "    val apRaw = try { %s(%s) } catch (apT: Throwable) {\n"
            # a failure the runtime raised is a failure of the function; anything else it threw is
            # its own decision: the case is then neither a failure nor counted as passed
            "        if (apRuntime(apT)) apFail = apFailure(apI, -1, apT.toString())\n"
            "        return\n"
            "    }\n"
            "    try {\n%s"
            "        val result = %s\n"
            "        var apAll = true\n%s"
            "        if (apFail == null && apAll) apRan++\n"
            "    } catch (apT: Throwable) { }\n"
            "}\n" % (sig, WANTED, views("", "        "), " && ".join(requires) or "true", views("old_", "    "),
                     fn["name"], ", ".join(args), views("", "        "),
                     view("apRaw", ret) if ret else "apRaw", checks))
        chunks, calls = [], []
        for start in range(0, len(cases), CHUNK):
            body = "".join("    apOne(%d%s)\n" % (i, "".join(", " + value(v, t) for v, t in zip(cases[i], trees)))
                           for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("private fun apRun%d() {\n%s}\n" % (len(chunks), body))
            calls.append("    apRun%d()\n" % (len(chunks) - 1))
        main = (
            "fun main() {\n"
            # what the function prints must not be read as the result line
            "    val apOut = java.lang.System.out\n"
            "    java.lang.System.setOut(java.io.PrintStream(java.io.OutputStream.nullOutputStream()))\n"
            "%s"
            "    apOut.println(\"{\\\"ran\\\": \" + apRan + \", \\\"failure\\\": \" + (apFail ?: \"null\") + \"}\")\n"
            "}\n" % "".join(calls))
        call = "%s(%s)" % (fn["name"], ", ".join(args))
        name = taken(source, "\n".join([PRELUDE, one.replace(call, "apTarget()"), "".join(chunks), main]))
        if name:            # the file's own `all` or `map` would be taken before the library's
            raise Unreadable("the file declares or uses %s, which the test program uses with another meaning" % name)
        return "%s\n%s\n%s\n%s\n%s" % (source, PRELUDE, one, "".join(chunks), main)

    def command(self, path, work):
        real = os.path.realpath(work)
        return [(["kotlinc", os.path.join(real, os.path.basename(path)), "-nowarn", "-include-runtime",
                  "-d", os.path.join(real, "unit.jar")], 180),
                (["java", "-Xss8m", "-jar", os.path.join(real, "unit.jar")], 60)]


LANGUAGE = Kotlin()
