"""Java: testing for what traced execution leaves open, and re-running a tool's counterexample.

Traced execution proves static methods over `int` and `long` (and arrays of them). A method it
cannot analyse (strings, collections, a loop it cannot close) is run here on generated inputs,
and a counterexample proposed by a tool is run here on the real method (`given=`).

What is run: a static, non-private method of a top-level class, with parameters of the types
int, long, boolean, double, String, their boxed forms, arrays `T[]` and `List<T>`/`ArrayList<T>`
of those (nested). The file is compiled unchanged next to a harness class in the same package
(`javac`, once), and all cases run in one JVM.

Clauses are evaluated over a view of the values in which every int and long is a `BigInteger`,
every array and List a new immutable list, a `char` a one-character string. `int` wraps
silently in Java; a clause is about integers, so `result == a + b` is false where the method's
`a + b` wrapped. The length and the index of a string count UTF-16 units, as `length()` and
`charAt` do. A clause whose evaluation has no value (an index out of range, a division by zero,
operands of the wrong kind, a `null`) is not evaluated on that case: neither failed nor held.

What a thrown exception means:
- IndexOutOfBounds (array, string, list), NullPointer, Arithmetic, ClassCast, NegativeArraySize,
  ArrayStore, NoSuchElement, ConcurrentModification, StackOverflowError and AssertionError (the
  JVM runs with -ea) are failures of the method on that input, whoever threw them.
- IllegalArgumentException, IllegalStateException and UnsupportedOperationException (with their
  subclasses, NumberFormatException among them) are told apart by the top frame of the stack
  trace: created in a class of the file itself, the method declined the input (the case counts
  neither as a failure nor as a pass); created in library code (`Integer.parseInt`, `List.of(..).add`),
  it is a failure.
- anything else the method throws (its own or a checked exception, OutOfMemoryError under the
  harness's 1 GB heap) is the method declining the input.
A failure is reported only if it happens again when the case is run a second time on fresh
copies of the input.

Not run: a file that uses files, the network, processes, the clock, randomness, threads,
reflection or native code, that has its own `main`, or that keeps state between calls (a static
field that is not a `final` constant of a primitive type or String, a static initializer).
"""
import ast
import os
import re

from ..langtest import Language, Unreadable

SCALARS = {"int": "int", "long": "int", "boolean": "bool", "double": "float", "String": "str",
           "Integer": "int", "Long": "int", "Boolean": "bool", "Double": "float"}
PRIMITIVE = ("int", "long", "boolean", "double")
BOX = {"int": "Integer", "long": "Long", "boolean": "Boolean", "double": "Double"}
CONSTANT_TYPES = {"int", "long", "short", "byte", "char", "boolean", "double", "float", "String", "Integer", "Long",
                  "Short", "Byte", "Character", "Boolean", "Double", "Float", "java.lang.String"}
RANGE = {"int": 31, "Integer": 31, "long": 63, "Long": 63}
CHUNK = 20          # cases per generated method: a JVM method holds at most 64 KB of code
WANTED = 200
SECONDS = 30        # the harness stops itself, saying on which input, before the core's limit
KEYWORDS = set("abstract assert boolean break byte case catch char class const continue default do double else enum "
               "extends final finally float for goto if implements import instanceof int interface long native new "
               "package private protected public return short static strictfp super switch synchronized this throw "
               "throws transient try void volatile while true false null var yield record".split())
# names of java.lang the harness relies on: a file that declares a type with one of them is not run
RESERVED = (r"Object|String|Integer|Long|Short|Byte|Double|Float|Boolean|Character|Number|Math|Throwable|Exception|Error|"
            r"RuntimeException|StackOverflowError|OutOfMemoryError|IndexOutOfBoundsException|ArithmeticException|"
            r"NullPointerException|ClassCastException|NegativeArraySizeException|ArrayStoreException|AssertionError|"
            r"IllegalArgumentException|IllegalStateException|UnsupportedOperationException|StringBuilder|CharSequence|"
            r"StackTraceElement|System|Thread|Runtime|Runnable|List|ArrayList|SuppressWarnings|Override")


def parse_type(text):
    """A declared type as a tree: a scalar name, ("arr", element) or ("list", class, element).
    None for a type no value is made for."""
    t = re.sub(r"\s+", "", text or "")
    t = re.sub(r"^java\.lang\.(?=(?:String|Integer|Long|Boolean|Double)\b)", "", t)
    if t in SCALARS:
        return t
    if t.endswith("[]"):
        inner = parse_type(t[:-2])
        # an array of a generic type cannot be created
        return ("arr", inner) if inner is not None and not has_list(inner) else None
    m = re.match(r"^(?:java\.util\.)?(List|ArrayList)<(.+)>$", t)
    if m:
        inner = parse_type(m.group(2))
        return ("list", m.group(1), inner) if inner is not None and inner not in PRIMITIVE else None
    return None


def has_list(tree):
    return not isinstance(tree, str) and (tree[0] == "list" or has_list(tree[-1]))


def type_text(tree):
    if isinstance(tree, str):
        return tree
    if tree[0] == "arr":
        return type_text(tree[1]) + "[]"
    return "java.util.%s<%s>" % (tree[1], type_text(tree[2]))


def kind_of(tree):
    if tree is None:
        return None
    return SCALARS[tree] if isinstance(tree, str) else "list:" + kind_of(tree[-1])


def string_literal(v):
    if not isinstance(v, str):
        raise Unreadable("a value that is not a string where a String is declared")
    out = []
    for ch in v:
        if ch in '\\"':
            out.append("\\" + ch)
        elif 0x20 <= ord(ch) <= 0x7e:
            out.append(ch)
        elif ord(ch) < 0x20:
            out.append("\\%03o" % ord(ch))      # never \\u000a: unicode escapes are read before the lexer runs
        else:
            raw = ch.encode("utf-16-be", "surrogatepass")
            out.extend("\\u%02x%02x" % (raw[k], raw[k + 1]) for k in range(0, len(raw), 2))
    return '"%s"' % "".join(out)


def float_literal(v):
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        raise Unreadable("a value that is not a number where a double is declared")
    v = float(v)
    if v != v:
        return "Double.NaN"
    if v in (float("inf"), float("-inf")):
        return "Double.POSITIVE_INFINITY" if v > 0 else "Double.NEGATIVE_INFINITY"
    return repr(v) if not repr(v).startswith("-") else "(%r)" % v


def value(v, tree):
    """The Java expression that builds `v` with exactly the declared type (boxed in an Object[])."""
    if tree in RANGE:
        if isinstance(v, bool) or not isinstance(v, int):
            raise Unreadable("a value that is not an integer where %s is declared" % tree)
        if not -(2 ** RANGE[tree]) <= v < 2 ** RANGE[tree]:
            raise Unreadable("the value %d is outside the range of %s" % (v, tree))
        text = "%d%s" % (v, "L" if RANGE[tree] == 63 else "")
        return text if v >= 0 else "(%s)" % text
    if tree in ("boolean", "Boolean"):
        if not isinstance(v, bool):
            raise Unreadable("a value that is not a boolean where %s is declared" % tree)
        return "true" if v else "false"
    if tree in ("double", "Double"):
        return float_literal(v)
    if tree == "String":
        return string_literal(v)
    if not isinstance(v, (list, tuple)):
        raise Unreadable("a value that is not a list where %s is declared" % type_text(tree))
    items = ", ".join(value(x, tree[-1]) for x in v)
    if tree[0] == "arr":
        return "new %s{%s}" % (type_text(tree), items)
    return "ApH.list(new Object[]{%s})" % items


HELPERS = r"""
final class ApNo extends RuntimeException {
    ApNo() { super(null, null, false, false); }
}

final class ApH {
    interface Fn { boolean ap(Object k); }
    static final ApNo NO = new ApNo();

    static java.util.ArrayList<Object> list(Object[] xs) {
        return new java.util.ArrayList<Object>(java.util.Arrays.asList(xs));
    }
    static java.math.BigInteger i(String s) { return new java.math.BigInteger(s); }
    static boolean b(Object x) { if (x instanceof Boolean) return ((Boolean) x).booleanValue(); throw NO; }

    // the clause view: integers without a width, sequences as new immutable lists
    static Object view(Object x) {
        if (x == null) return null;
        if (x instanceof Integer || x instanceof Long || x instanceof Short || x instanceof Byte)
            return java.math.BigInteger.valueOf(((Number) x).longValue());
        if (x instanceof Float) return Double.valueOf(((Float) x).doubleValue());
        if (x instanceof Character) return String.valueOf(x);
        if (x instanceof String || x instanceof Double || x instanceof Boolean || x instanceof java.math.BigInteger) return x;
        if (x instanceof CharSequence) return x.toString();
        java.util.ArrayList<Object> out = new java.util.ArrayList<Object>();
        if (x instanceof int[]) { for (int v : (int[]) x) out.add(view(v)); }
        else if (x instanceof long[]) { for (long v : (long[]) x) out.add(view(v)); }
        else if (x instanceof double[]) { for (double v : (double[]) x) out.add(view(v)); }
        else if (x instanceof boolean[]) { for (boolean v : (boolean[]) x) out.add(view(v)); }
        else if (x instanceof char[]) { for (char v : (char[]) x) out.add(view(v)); }
        else if (x instanceof short[]) { for (short v : (short[]) x) out.add(view(v)); }
        else if (x instanceof byte[]) { for (byte v : (byte[]) x) out.add(view(v)); }
        else if (x instanceof float[]) { for (float v : (float[]) x) out.add(view(v)); }
        else if (x instanceof Object[]) { for (Object v : (Object[]) x) out.add(view(v)); }
        else if (x instanceof java.util.List) { for (Object v : (java.util.List<?>) x) out.add(view(v)); }
        else return x;
        return java.util.Collections.unmodifiableList(out);
    }

    static boolean isI(Object x) { return x instanceof java.math.BigInteger; }
    static boolean isD(Object x) { return x instanceof Double; }
    static boolean isN(Object x) { return isI(x) || isD(x); }
    static java.math.BigInteger I(Object x) { if (isI(x)) return (java.math.BigInteger) x; throw NO; }
    static double d(Object x) {
        if (isI(x)) return ((java.math.BigInteger) x).doubleValue();
        if (isD(x)) return ((Double) x).doubleValue();
        throw NO;
    }
    static boolean nan(Object x) { return isD(x) && ((Double) x).isNaN(); }
    // -1, 0, 1 for two numbers or two strings (neither a NaN); integers are compared exactly with doubles
    static int cmp(Object a, Object b) {
        if (isI(a) && isI(b)) return I(a).compareTo(I(b));
        if (a instanceof String && b instanceof String) return Integer.signum(((String) a).compareTo((String) b));
        if (isD(a) && isD(b)) { double x = d(a), y = d(b); return x < y ? -1 : x > y ? 1 : 0; }
        if (isN(a) && isN(b)) {
            if (isD(a)) return -cmp(b, a);
            double y = d(b);
            if (Double.isInfinite(y)) return y > 0 ? -1 : 1;
            return new java.math.BigDecimal(I(a)).compareTo(new java.math.BigDecimal(y));
        }
        throw NO;
    }
    static boolean lt(Object a, Object b) {
        if (nan(a) || nan(b)) { if (isN(a) && isN(b)) return false; throw NO; }
        return cmp(a, b) < 0;
    }
    static boolean le(Object a, Object b) {
        if (nan(a) || nan(b)) { if (isN(a) && isN(b)) return false; throw NO; }
        return cmp(a, b) <= 0;
    }
    static boolean eq(Object a, Object b) {
        if (a == null || b == null) return a == b;
        if (isN(a) && isN(b)) return !nan(a) && !nan(b) && cmp(a, b) == 0;
        if (a instanceof java.util.List && b instanceof java.util.List) {
            java.util.List<?> x = (java.util.List<?>) a, y = (java.util.List<?>) b;
            if (x.size() != y.size()) return false;
            for (int k = 0; k < x.size(); k++) if (!eq(x.get(k), y.get(k))) return false;
            return true;
        }
        return a.equals(b);
    }
    static Object add(Object a, Object b) {
        if (isI(a) && isI(b)) return I(a).add(I(b));
        if (isN(a) && isN(b)) return Double.valueOf(d(a) + d(b));
        if (a instanceof String && b instanceof String) return (String) a + (String) b;
        if (a instanceof java.util.List && b instanceof java.util.List) {
            java.util.ArrayList<Object> out = new java.util.ArrayList<Object>((java.util.List<?>) a);
            out.addAll((java.util.List<?>) b);
            return java.util.Collections.unmodifiableList(out);
        }
        throw NO;
    }
    static Object sub(Object a, Object b) {
        if (isI(a) && isI(b)) return I(a).subtract(I(b));
        return Double.valueOf(d(a) - d(b));
    }
    static Object mul(Object a, Object b) {
        if (isI(a) && isI(b)) return I(a).multiply(I(b));
        return Double.valueOf(d(a) * d(b));
    }
    static Object neg(Object a) { if (isI(a)) return I(a).negate(); return Double.valueOf(-d(a)); }
    static Object abs(Object a) { if (isI(a)) return I(a).abs(); return Double.valueOf(Math.abs(d(a))); }
    static Object tdiv(Object a, Object b) { if (I(b).signum() == 0) throw NO; return I(a).divide(I(b)); }
    static Object rem(Object a, Object b) { if (I(b).signum() == 0) throw NO; return I(a).remainder(I(b)); }
    static Object fdiv(Object a, Object b) {
        if (isI(a) && isI(b)) {
            if (I(b).signum() == 0) throw NO;
            java.math.BigInteger[] qr = I(a).divideAndRemainder(I(b));
            return qr[1].signum() != 0 && qr[1].signum() != I(b).signum() ? qr[0].subtract(java.math.BigInteger.ONE) : qr[0];
        }
        if (d(b) == 0.0) throw NO;
        return Double.valueOf(Math.floor(d(a) / d(b)));
    }
    static Object fmod(Object a, Object b) { return sub(a, mul(b, fdiv(a, b))); }
    static Object pick(boolean least, Object[] xs) {
        java.util.List<?> all = xs.length == 1 && xs[0] instanceof java.util.List ? (java.util.List<?>) xs[0] : java.util.Arrays.asList(xs);
        if (all.isEmpty()) throw NO;
        Object best = all.get(0);
        if (nan(best)) throw NO;
        for (Object x : all) { if (nan(x)) throw NO; int c = cmp(x, best); if (least ? c < 0 : c > 0) best = x; }
        return best;
    }
    static Object len(Object x) {
        if (x instanceof String) return java.math.BigInteger.valueOf(((String) x).length());
        if (x instanceof java.util.List) return java.math.BigInteger.valueOf(((java.util.List<?>) x).size());
        throw NO;
    }
    static int at(Object i, int n) {
        java.math.BigInteger k = I(i);
        if (k.signum() < 0 || k.compareTo(java.math.BigInteger.valueOf(n)) >= 0) throw NO;
        return k.intValue();
    }
    static Object at(Object x, Object i) {
        if (x instanceof String) { String s = (String) x; return String.valueOf(s.charAt(at(i, s.length()))); }
        if (x instanceof java.util.List) { java.util.List<?> l = (java.util.List<?>) x; return l.get(at(i, l.size())); }
        throw NO;
    }
    static boolean all(Object lo, Object hi, boolean every, Fn f) {
        java.math.BigInteger a = I(lo), b = I(hi);
        if (b.subtract(a).compareTo(java.math.BigInteger.valueOf(1000000L)) > 0) throw NO;      // too many to try
        for (java.math.BigInteger k = a; k.compareTo(b) < 0; k = k.add(java.math.BigInteger.ONE))
            if (f.ap(k) != every) return !every;
        return every;
    }
    static boolean each(Object xs, boolean every, Fn f) {
        if (xs instanceof String) {
            String s = (String) xs;
            for (int k = 0; k < s.length(); k++) if (f.ap(String.valueOf(s.charAt(k))) != every) return !every;
            return every;
        }
        if (!(xs instanceof java.util.List)) throw NO;
        for (Object x : (java.util.List<?>) xs) if (f.ap(x) != every) return !every;
        return every;
    }
    static boolean in(Object a, Object xs) {
        if (xs instanceof String && a instanceof String) return ((String) xs).contains((String) a);
        if (!(xs instanceof java.util.List)) throw NO;
        for (Object x : (java.util.List<?>) xs) if (eq(a, x)) return true;
        return false;
    }

    static String json(String s0) {
        String s = s0.length() > 300 ? s0.substring(0, 300) + "..." : s0;
        StringBuilder out = new StringBuilder("\"");
        for (int k = 0; k < s.length(); k++) {
            char c = s.charAt(k);
            if (c == '"' || c == '\\') { out.append('\\'); out.append(c); }
            else if (c >= ' ' && c <= '~') out.append(c);
            else out.append(String.format("\\u%04x", Integer.valueOf((int) c)));
        }
        return out.append('"').toString();
    }
    static String show(Object raw) {
        try {
            Object x = raw instanceof Character ? raw : view(raw);
            if (x == null) return "null";
            if (x instanceof String) return json((String) x);
            if (x instanceof Character) return json(String.valueOf(x));
            if (x instanceof java.util.List) {
                StringBuilder out = new StringBuilder("[");
                for (Object v : (java.util.List<?>) x) { if (out.length() > 1) out.append(", "); out.append(show(v)); }
                return out.append("]").toString();
            }
            return String.valueOf(x);
        } catch (Throwable t) { return "a value that cannot be shown"; }
    }
    static String name(Throwable t) {
        try { return String.valueOf(t); } catch (Throwable u) { return t.getClass().getName(); }
    }
    // null when the method declined the input by what it threw, else the words of the failure
    static String judge(Throwable t, String[] own) {
        if (t instanceof StackOverflowError) return "throws java.lang.StackOverflowError (the calls nest too deeply)";
        if (t instanceof IndexOutOfBoundsException || t instanceof ArithmeticException || t instanceof NullPointerException
                || t instanceof ClassCastException || t instanceof NegativeArraySizeException || t instanceof ArrayStoreException
                || t instanceof java.util.NoSuchElementException || t instanceof java.util.ConcurrentModificationException
                || t instanceof AssertionError)
            return "throws " + name(t);
        if (t instanceof IllegalArgumentException || t instanceof IllegalStateException || t instanceof UnsupportedOperationException) {
            StackTraceElement[] st = t.getStackTrace();
            if (st == null || st.length == 0) return null;
            String c = st[0].getClassName();
            for (String o : own) if (c.equals(o) || c.startsWith(o + "$")) return null;         // its own decision
            return "throws " + name(t) + " (raised in " + c + "." + st[0].getMethodName() + ", not by the code of the file)";
        }
        return null;
    }
}
"""


class Java(Language):
    name = "java"
    proof_elsewhere = True
    suffixes = (".java",)
    needs = ("javac", "java")
    file = "unit.java.txt"          # split by `command` into the file as it is and the harness class
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    refuse = (
        r"\bjava\s*\.\s*(?:io|nio|net|sql|time|awt|security|rmi|applet)\b",
        r"\bjava\s*\.\s*lang\s*\.\s*(?:reflect|invoke|management|ref|instrument|Process\w*|Runtime|System|Thread\w*|Class\w*)\b",
        r"\bjava\s*\.\s*util\s*\.\s*(?:concurrent|Scanner|\w*Random\w*|Timer\w*|Date|Calendar|prefs|logging|UUID|ServiceLoader|jar|zip)\b",
        r"\bjavax\s*\.\s*\w+", r"\b(?:jdk|sun|com\.sun)\s*\.\s*\w+",
        r"\bSystem\s*\.\s*(?!arraycopy\b)\w*",
        r"\b(?:getStackTrace|StackWalker|StackTraceElement)\b",
        r"\b(?:Integer\s*\.\s*getInteger|Long\s*\.\s*getLong|Boolean\s*\.\s*getBoolean)\b",
        r"\bRuntime\b", r"\bThread\w*\b", r"\b\w*Random\b", r"\bMath\s*\.\s*random\b",
        r"\bClass\s*\.\s*forName\b", r"\bgetClass\s*\(", r"\.\s*class\b", r"\bClassLoader\b", r"\bMethodHandles?\b",
        r"\bProcess(?:Builder|Handle)?\b", r"\bScanner\b", r"\bUUID\b", r"\bDate\b", r"\bCalendar\b", r"\bTimer\b",
        r"\bnative\b", r"\bsynchronized\b", r"\bvolatile\b",
        r"\bvoid\s+main\s*\(",
        r"\b(?:class|interface|enum|record)\s+[aA]p[A-Z]\w*",
        r"\b(?:class|interface|enum|record)\s+(?:%s)\b" % RESERVED,
    )

    # --- reading the source ------------------------------------------------------------
    @staticmethod
    def layout(text):
        """(package, names of the top-level types, name of the public one or None, why nothing is run or None)."""
        from .. import front_ts
        from ..backends import java_layout
        root = front_ts.parser("java").parse(text.encode()).root_node
        package = java_layout(text)[0]
        kinds = ("class_declaration", "interface_declaration", "enum_declaration", "record_declaration",
                 "annotation_type_declaration")
        tops, public, state = [], None, None
        for c in root.named_children:
            if c.type in kinds and c.child_by_field_name("name") is not None:
                name = front_ts.tx(c.child_by_field_name("name"))
                tops.append(name)
                mods = " ".join(front_ts.tx(m) for m in c.children if m.type == "modifiers").split()
                if "public" in mods:
                    public = name
        stack = [root]
        while stack and state is None:
            n = stack.pop()
            if n.type == "static_initializer":
                state = "a static initializer (state kept between calls)"
            elif n.type == "field_declaration":
                mods = " ".join(front_ts.tx(m) for m in n.children if m.type == "modifiers").split()
                kind = re.sub(r"\s+", "", front_ts.tx(n.child_by_field_name("type")))
                plain = kind in CONSTANT_TYPES and all(
                    d.child_by_field_name("dimensions") is None for d in n.named_children if d.type == "variable_declarator")
                if "static" in mods and not ("final" in mods and plain):
                    state = "a static field that can change (state kept between calls)"
            stack.extend(n.children)
        return package, tops, public, state

    def functions(self, text):
        from .. import front_ts
        F, tx = front_ts.F, front_ts.tx
        root = front_ts.parser("java").parse(text.encode()).root_node
        state = self.layout(text)[3]
        out = []

        def walk(nodes, chain):
            # the same methods, in the same order, as the reader that traced execution uses
            for n in nodes:
                if n.type == "class_declaration":
                    walk(front_ts.named(F(n, "body")), chain + [tx(F(n, "name"))])
                    continue
                if n.type != "method_declaration" or F(n, "body") is None:
                    continue
                mods = " ".join(tx(m) for m in n.children if m.type == "modifiers")
                mods = re.sub(r"@\w+(?:\([^)]*\))?", " ", mods).split()
                why = state
                if len(chain) != 1:
                    why = why or "this (a method of a nested class, not of a top-level class)"
                elif "static" not in mods:
                    why = why or "this (an instance method: there is no object to call it on)"
                elif "private" in mods:
                    why = why or "a private method"
                elif F(n, "type_parameters") is not None:
                    why = why or "a type parameter"
                params = []
                for p in front_ts.named(F(n, "parameters")):
                    if p.type != "formal_parameter" or F(p, "dimensions") is not None:
                        last = [c for c in p.named_children if c.type in ("identifier", "variable_declarator")]
                        pname = tx(last[-1]).split("[")[0].strip() if last else tx(p)
                        params.append((pname, None))            # a variable number of arguments, `int xs[]`, a receiver
                        continue
                    pname = tx(F(p, "name"))
                    ptype = tx(F(p, "type"))
                    if pname == "result" or pname.startswith("old_") or re.match(r"^[aA]p[A-Z]", pname):
                        ptype = None        # the harness could not tell it from its own names
                    params.append((pname, ptype))
                out.append({"name": tx(F(n, "name")), "line": front_ts.line(n), "params": params,
                            "ret": tx(F(n, "type")) if F(n, "type") is not None else None,
                            "call": "%s.%s" % (chain[0], tx(F(n, "name"))), "_why": why})
        walk(root.named_children, [])
        seen = {}
        for f in out:
            seen[f["name"]] = seen.get(f["name"], 0) + 1
        for f in out:
            why = f.pop("_why") or ("a method whose name is declared more than once" if seen[f["name"]] > 1 else None)
            if why:                             # refused by the core: no values can be made for it
                f["params"] = [(why, None)] + [(p, None) for p, _ in f["params"]]
        return out

    def kind(self, type_text_):
        return kind_of(parse_type(type_text_))

    # --- printing clauses: every value is an Object, every operation is decided when it runs ----
    def literal(self, v, kind):
        if kind == "bool":
            return "true" if v else "false"
        if kind == "int":
            return 'ApH.i("%d")' % v
        if kind == "float":
            if v != v or v in (float("inf"), float("-inf")):
                raise Unreadable("a number that is not finite")
            return "Double.valueOf(%r)" % v
        if kind == "str":
            return string_literal(v)
        raise Unreadable("a constant of another kind")

    def obj(self, n, params, bound, old):
        go = lambda x: self.obj(x, params, bound, old)
        cond = lambda x: "ApH.b(%s)" % go(x)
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
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(cond(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % cond(n.operand)
            if isinstance(n.op, ast.USub):
                return "ApH.neg(%s)" % go(n.operand)
            if isinstance(n.op, ast.UAdd):
                return go(n.operand)
        if isinstance(n, ast.BinOp):
            op = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}.get(type(n.op))
            if op:
                return "ApH.%s(%s, %s)" % (op, go(n.left), go(n.right))
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                form = {ast.Eq: "ApH.eq(%s, %s)", ast.NotEq: "(!ApH.eq(%s, %s))", ast.Lt: "ApH.lt(%s, %s)",
                        ast.LtE: "ApH.le(%s, %s)", ast.In: "ApH.in(%s, %s)", ast.NotIn: "(!ApH.in(%s, %s))"}.get(type(op))
                if form:
                    parts.append(form % (a, b))
                elif isinstance(op, ast.Gt):
                    parts.append("ApH.lt(%s, %s)" % (b, a))
                elif isinstance(op, ast.GtE):
                    parts.append("ApH.le(%s, %s)" % (b, a))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            return "ApH.at(%s, %s)" % (go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return "(%s ? (Object) %s : (Object) %s)" % (cond(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                return "ApH.len(%s)" % go(a[0])
            if f == "old" and len(a) == 1:
                return self.obj(a[0], params, bound, True)
            if f == "implies" and len(a) == 2:
                return "(!%s || %s)" % (cond(a[0]), cond(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                var = self.variable(a[0].id, params, bound)
                body = self.obj(a[3], params, bound + (var,), old)
                return "ApH.all(%s, %s, %s, %s -> ApH.b(%s))" % (go(a[1]), go(a[2]), "true" if f == "forall" else "false", var, body)
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                var = self.variable(g.target.id, params, bound)
                body = self.obj(a[0].elt, params, bound + (var,), old)
                every = "true" if f == "all" else "false"
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return "ApH.all(%s, %s, %s, %s -> ApH.b(%s))" % (lo, go(g.iter.args[-1]), every, var, body)
                return "ApH.each(%s, %s, %s -> ApH.b(%s))" % (go(g.iter), every, var, body)
            if f == "abs" and len(a) == 1:
                return "ApH.abs(%s)" % go(a[0])
            if f in ("min", "max") and a:
                return "ApH.pick(%s, new Object[]{%s})" % ("true" if f == "min" else "false", ", ".join(go(x) for x in a))
            if f in ("tdiv", "rem", "fdiv", "fmod") and len(a) == 2:
                return "ApH.%s(%s, %s)" % (f, go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    @staticmethod
    def variable(name, params, bound):
        # a lambda parameter may not have the name of a variable around it
        if (not re.match(r"^[A-Za-z_]\w*$", name) or name in KEYWORDS or name in params or name in bound or name == "result"
                or name == "_" or name.startswith("old_") or re.match(r"^[aA]p[A-Z]", name)):
            raise Unreadable("the bound name %s" % name)
        return name

    def expr(self, n, params, bound=(), old=False):
        return "ApH.b(%s)" % self.obj(n, params, tuple(bound), old)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        package, tops, public, _ = self.layout(source)
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        void = (fn.get("ret") or "void") == "void"
        if void and any(re.search(r"\bresult\b", re.sub(r'"(?:[^"\\]|\\.)*"', '""', c)) for c in ensures):
            raise Unreadable("the method returns nothing, and a clause is about `result`")
        args = ["apA%d" % i for i in range(len(names))]
        n = len(ensures)
        take = "".join("        final %s %s = (%s) apC[%d];\n" % (type_text(t), a, type_text(t) if not isinstance(t, str) else BOX.get(t, t), i)
                       for i, (a, t) in enumerate(zip(args, trees)))
        views = lambda prefix, pad: "".join("%sfinal Object %s%s = ApH.view(%s);\n" % (pad, prefix, p, a)
                                            for p, a in zip(names, args))
        call = "%s(%s)" % (fn["call"], ", ".join(args))
        checks = "".join(
            "            try { if (%s) apHeldNow[%d] = 1; else if (apBad < 0) apBad = %d; } catch (Throwable apT) { }\n" % (c, j, j)
            for j, c in enumerate(ensures))
        own = ", ".join('"%s%s"' % (package + "." if package else "", t) for t in tops)
        one = (
            "    // one case: 0 the requires clauses do not hold, 1 the method returned and no clause failed,\n"
            "    // 2 the method declined the input, 3 it failed (apClause, apOutcome)\n"
            "    @SuppressWarnings(\"unchecked\")\n"
            "    static int apOne(int apI) {\n"
            "        final Object[] apC = apCase(apI);\n" + take +
            "        boolean apPre;\n"
            "        try {\n" + views("", "            ") +
            "            apPre = " + (" && ".join(requires) or "true") + ";\n"
            "        } catch (Throwable apT) { apPre = false; }\n"
            "        if (!apPre) return 0;\n"
            # the entry values: new immutable lists, made before the call
            + views("old_", "        ") +
            "        java.util.Arrays.fill(apHeldNow, 0);\n"
            "        Object apRaw = null;\n"
            "        try { " + ("%s;" % call if void else "apRaw = %s;" % call) + " }\n"
            "        catch (Throwable apT) {\n"
            "            String apWhy = ApH.judge(apT, new String[]{" + own + "});\n"
            "            if (apWhy == null) return 2;\n"
            "            apClause = -1; apOutcome = apWhy; return 3;\n"
            "        }\n"
            "        int apBad = -1;\n"
            "        try {\n" + views("", "            ") +
            "            final Object result = ApH.view(apRaw);\n" + checks +
            "        } catch (Throwable apT) { }\n"
            "        if (apBad >= 0) { apClause = apBad; apOutcome = ApH.show(apRaw); return 3; }\n"
            "        return 1;\n"
            "    }\n")
        chunks, picks = [], []
        for start in range(0, len(cases), CHUNK):
            rows = "".join("            case %d: return new Object[]{%s};\n" % (
                i, ", ".join(value(v, t) for v, t in zip(cases[i], trees))) for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("    static Object[] apCases%d(int apI) {\n        switch (apI) {\n%s            default: return null;\n"
                          "        }\n    }\n" % (len(chunks), rows))
            picks.append("            case %d: return apCases%d(apI);\n" % (len(chunks) - 1, len(chunks) - 1))
        pick = ("    static Object[] apCase(int apI) {\n        switch (apI / %d) {\n%s            default: return null;\n"
                "        }\n    }\n" % (CHUNK, "".join(picks)))
        main = (
            "    static final int[] apHeld = new int[%d];\n"
            "    static final int[] apHeldNow = new int[%d];\n"
            "    static int apClause = -1;\n"
            "    static String apOutcome = \"\";\n"
            "    static volatile int apNow = -1;\n"
            "    public static void main(String[] apArgs) {\n"
            "        final java.io.PrintStream apOut = System.out;\n"
            # what the method prints must not be read as the result line
            "        System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));\n"
            "        Thread apWatch = new Thread(() -> {\n"
            "            try { Thread.sleep(%dL); } catch (InterruptedException apE) { return; }\n"
            "            String apShown = \"\";\n"
            "            try { apShown = \" \" + ApH.show(apCase(apNow)); } catch (Throwable apT) { }\n"
            "            System.err.println(\"not tested: the method did not return within %d seconds; it was running on\" + apShown);\n"
            "            Runtime.getRuntime().halt(1);\n"
            "        });\n"
            "        apWatch.setDaemon(true);\n"
            "        apWatch.start();\n"
            "        int apRan = 0, apDeclined = 0;\n"
            "        for (int apI = 0; apI < %d && apRan < %d; apI++) {\n"
            "            apNow = apI;\n"
            "            int apR = apOne(apI);\n"
            "            if (apR == 1) { apRan++; for (int apJ = 0; apJ < %d; apJ++) apHeld[apJ] += apHeldNow[apJ]; }\n"
            "            else if (apR == 2) apDeclined++;\n"
            "            else if (apR == 3) {\n"
            "                int apWas = apClause;\n"
            # a failure counts only if the same case fails the same way again, on fresh copies of the input
            "                if (apOne(apI) == 3 && apClause == apWas) {\n"
            "                    apOut.println(\"{\\\"ran\\\": \" + (apRan + 1) + \", \\\"failure\\\": {\\\"case\\\": \" + apI + \", \\\"clause\\\": \" + apClause"
            " + \", \\\"outcome\\\": \" + ApH.json(apOutcome) + \"}}\");\n"
            "                    apOut.flush();\n"
            "                    Runtime.getRuntime().halt(0);\n"
            "                }\n"
            "            }\n"
            "        }\n"
            "        if (apRan == 0 && apDeclined > 0) {\n"
            "            apOut.println(\"{\\\"skipped\\\": \\\"the method declined every generated input that satisfies the requires clauses (\""
            " + apDeclined + \"), by throwing\\\"}\");\n"
            "        } else {\n"
            "            StringBuilder apS = new StringBuilder(\"{\\\"ran\\\": \" + apRan + \", \\\"failure\\\": null, \\\"held\\\": [\");\n"
            "            for (int apJ = 0; apJ < %d; apJ++) apS.append(apJ > 0 ? \", \" : \"\").append(apHeld[apJ]);\n"
            "            apOut.println(apS.append(\"]}\"));\n"
            "        }\n"
            "        apOut.flush();\n"
            "        Runtime.getRuntime().halt(0);\n"
            "    }\n" % (n, n, fn.get("seconds", SECONDS) * 1000, fn.get("seconds", SECONDS), len(cases), WANTED, n, n))
        unit = "%s.java" % public if public else "ApUnit.java"
        body = ("%s\n%s\npublic final class ApMain {\n%s%s%s%s}\n"
                % ("package %s;\n" % package if package else "", HELPERS, main, one, pick, "".join(chunks)))
        head = "// ap-split file=%s main=%sApMain chars=%d\n" % (unit, package + "." if package else "", len(source))
        return head + source + "\n" + body

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
        head, rest = text.split("\n", 1)
        m = re.match(r"^// ap-split file=(\S+) main=(\S+) chars=(\d+)$", head)
        size = int(m.group(3))
        files = {m.group(1): rest[:size], "ApMain.java": rest[size + 1:]}
        for name, body in files.items():
            with open(os.path.join(real, name), "w", encoding="utf-8") as fh:
                fh.write(body)
        return [([find_tool("javac"), "-nowarn", "-Xlint:none", "-proc:none", "-encoding", "UTF-8", "-d", real]
                 + [os.path.join(real, name) for name in files], 180),
                ([find_tool("java"), "-Xss8m", "-Xmx1g", "-XX:TieredStopAtLevel=1", "-XX:+UseSerialGC",
                  "-XX:-OmitStackTraceInFastThrow", "-ea", "-cp", real, m.group(2)], SECONDS + 20)]

    def environment(self, work):
        env = dict(os.environ)
        for name in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS", "CLASSPATH"):
            env.pop(name, None)     # nothing from outside changes how the harness runs
        return env


LANGUAGE = Java()
