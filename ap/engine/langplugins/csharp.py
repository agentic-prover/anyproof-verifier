"""C#, tested against its contract (no proof method here).

What is compiled. Two files: the user's file unchanged (`unit.cs`) and a harness file of its own
(`ap_harness.cs`, everything in the namespace `ApHarnessNs`, every library name written from
`global::System`). The Roslyn compiler of the installed .NET SDK is run directly
(`dotnet exec <sdk>/Roslyn/bincore/csc.dll`) against the SDK's reference assemblies, optimised,
unchecked arithmetic (the language default), and the result is run with `dotnet exec`. No project
file, no restore, no package cache, no compiler server: about half a second per function instead
of the several seconds of `dotnet build`. A file that does not compile alone is compiled once
more with the three `global using` lines an SDK project adds by default (System,
System.Collections.Generic, System.Linq).

What is called. Only a `static` method of a top-level, non-generic class, struct or record that is
`public` or `internal`, by its full name. Each generated case is a call
`ApOne(i, <literals of exactly the declared parameter types>)`.

How a clause is evaluated. Not on the C# values: every integer becomes a `BigInteger`, every
array, list or other sequence a fresh list of such values, a `char` a one-character string. So
`+ - *` in a clause are exact where the method's own `int` arithmetic wraps, and `result == a + b`
is false at wraparound. A clause whose evaluation throws (an index outside a list, a division by
zero, values of kinds that do not compare) is neither true nor false for that case: it is not
counted as held. `ran` counts the cases on which the method returned and no clause was false;
`held` counts, per clause, the cases on which it evaluated to true, so that the core reports a
clause that was never evaluated as not evaluated.

What counts as a failure. A false `ensures` clause, or an exception of the runtime in the method:
IndexOutOfRangeException, NullReferenceException, ArithmeticException (DivideByZeroException,
OverflowException), InvalidCastException, ArrayTypeMismatchException, KeyNotFoundException;
InvalidOperationException and ArgumentOutOfRangeException when library code threw them (`First()`
on an empty sequence, `list[i]` outside a List, `Substring` outside a string); and a stack
overflow, which ends the process: the case that was being called is read from the harness's log.
Any other exception, an ArgumentException in particular, and an InvalidOperationException or
ArgumentOutOfRangeException that the file's own code threw (or `ThrowIfNegative` and the like), is
the method declining the input: the case is neither a failure nor counted.
"""
import ast
import json
import os
import re
import sys

from ..langtest import Language, Unreadable

SCALARS = {"int": "int", "long": "int", "bool": "bool", "string": "str", "double": "float"}
SYSTEM = {"Int32": "int", "Int64": "long", "Boolean": "bool", "String": "string", "Double": "double"}
SEQUENCES = ("List", "IList", "IReadOnlyList", "IEnumerable", "ICollection", "IReadOnlyCollection")
LIST = "global::System.Collections.Generic.List"
MODIFIERS = {"public", "private", "protected", "internal", "static", "unsafe", "extern", "async", "new", "virtual",
             "override", "sealed", "abstract", "partial", "readonly", "file", "required"}
NOT_A_NAME = {"if", "while", "for", "foreach", "switch", "catch", "using", "lock", "return", "new", "typeof", "sizeof",
              "nameof", "default", "checked", "unchecked", "when", "fixed", "await", "throw", "base", "this", "operator",
              "int", "long", "bool", "string", "double", "float", "char", "byte", "short", "object", "decimal", "uint",
              "ulong", "sbyte", "ushort", "void", "get", "set", "init", "add", "remove", "else", "do", "try", "finally",
              "static", "public", "private", "internal", "protected", "delegate", "stackalloc", "is", "as", "in", "out",
              "ref", "var", "yield", "case", "goto", "class", "struct", "record", "interface", "enum", "namespace"}
NOT_A_TYPE = {"return", "new", "await", "throw", "else", "yield", "case", "goto", "delegate", "operator", "implicit",
              "explicit", "event", "using", "namespace", "class", "struct", "interface", "record", "enum", "is", "as",
              "in", "out", "ref", "const", "var", "do", "try", "finally", "typeof", "default", "checked", "unchecked",
              "get", "set", "init", "where", "not", "and", "or", "when", "lock", "if", "while", "for", "foreach"}
SPLIT = "//ap-harness-split-7f3a9c41\n"
REFERENCES = ("System.Runtime", "System.Collections", "System.Linq", "System.Runtime.Numerics", "System.Console",
              "System.Memory", "System.Text.RegularExpressions", "System.Collections.Immutable", "System.ObjectModel",
              "System.Runtime.Extensions")
USINGS = "global using global::System;\nglobal using global::System.Collections.Generic;\nglobal using global::System.Linq;\n"
CHUNK = 50          # cases per generated method, to keep each one quick to compile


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
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            blank(i, j)
            i = j
        elif text[i] == '"' or (text[i] in "@$" and re.match(r'[@$]{1,3}"', text[i:i + 4])):
            lead = re.match(r'[@$]*', text[i:i + 3]).group(0)
            q = i + len(lead)
            if text[q:q + 3] == '"""':                      # a raw string: ends at as many quotes as it began with
                k = q
                while k < n and text[k] == '"':
                    k += 1
                fence = text[q:k]
                j = text.find(fence, k)
                j = n if j < 0 else j + len(fence)
                while j < n and text[j] == '"':
                    j += 1
            elif "@" in lead:                               # verbatim: "" is a quote, no backslash escapes
                j = q + 1
                while j < n:
                    if text[j] == '"':
                        if text[j + 1:j + 2] == '"':
                            j += 2
                            continue
                        break
                    j += 1
                j += 1
            else:
                j = q + 1
                while j < n and text[j] not in '"\n':
                    j += 2 if text[j] == "\\" else 1
                j += 1
            blank(i, j)
            i = j
        elif text[i] == "'":
            m = re.match(r"'(?:\\[xuU][0-9a-fA-F]{1,8}|\\.|[^'\\\n])'", text[i:])
            if m:
                blank(i, i + m.end())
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
        elif ch in ")]}>":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append((start, i))
            start = i + 1
    parts.append((start, len(text)))
    return [(a, b) for a, b in parts if text[a:b].strip()]


def parse_type(t):
    """A declared type as a tree: "int", ("Array", tree) or (sequence name, tree). None when unknown."""
    t = re.sub(r"\s+", "", t or "")
    if t.startswith("global::"):
        t = t[8:]
    if t.startswith("System.") and t[7:] in SYSTEM:
        t = SYSTEM[t[7:]]
    if t in SCALARS:
        return t
    if t.endswith("[]"):
        inner = parse_type(t[:-2])
        return ("Array", inner) if inner else None
    m = re.match(r"^(?:System\.Collections\.Generic\.)?(%s)<(.+)>$" % "|".join(SEQUENCES), t)
    if m:
        inner = parse_type(m.group(2))
        return (m.group(1), inner) if inner else None
    return None


def type_text(tree, made=False):
    """The type as the harness writes it; `made` gives the class an interface type is built with."""
    if isinstance(tree, str):
        return tree
    if tree[0] == "Array":
        return type_text(tree[1]) + "[]"
    name = LIST if made or tree[0] == "List" else "global::System.Collections.Generic." + tree[0]
    return "%s<%s>" % (name, type_text(tree[1]))


def kind_of(tree):
    if tree is None:
        return None
    return SCALARS[tree] if isinstance(tree, str) else "list:" + kind_of(tree[1])


def string_literal(v):
    out = []
    for ch in v:
        if ch in '\\"':
            out.append("\\" + ch)
        elif 0x20 <= ord(ch) <= 0x7e:
            out.append(ch)
        else:
            raw = ch.encode("utf-16-be", "surrogatepass")
            out.extend("\\u%02x%02x" % (raw[k], raw[k + 1]) for k in range(0, len(raw), 2))
    return '"%s"' % "".join(out)


def float_literal(v):
    if v != v or v in (float("inf"), float("-inf")):
        raise Unreadable("a number that is not finite")
    text = repr(float(v))
    return text if not text.startswith("-") else "(%s)" % text


def value(v, tree):
    """The C# expression that builds `v` with exactly the declared type."""
    if tree == "int":
        return "%d" % v if v >= 0 else "(%d)" % v
    if tree == "long":
        return "%dL" % v if v >= 0 else "(%dL)" % v
    if tree == "bool":
        return "true" if v else "false"
    if tree == "string":
        return string_literal(v)
    if tree == "double":
        return float_literal(v)
    return "new %s { %s }" % (type_text(tree, True), ", ".join(value(x, tree[1]) for x in v))


PRELUDE = r"""
        static int ApRan = 0;
        static string ApFail = null;
        static global::System.IO.StreamWriter ApLog;
        static readonly global::System.Globalization.CultureInfo ApInv = global::System.Globalization.CultureInfo.InvariantCulture;

        // the clause view of a value: integers exact, sequences as fresh lists
        static object ApV(object x)
        {
            if (x == null) return null;
            if (x is bool || x is string || x is double || x is ApBig) return x;
            if (x is int) return (ApBig)(int)x;
            if (x is long) return (ApBig)(long)x;
            if (x is short) return (ApBig)(short)x;
            if (x is byte) return (ApBig)(byte)x;
            if (x is sbyte) return (ApBig)(sbyte)x;
            if (x is ushort) return (ApBig)(ushort)x;
            if (x is uint) return (ApBig)(uint)x;
            if (x is ulong) return (ApBig)(ulong)x;
            if (x is float) return (double)(float)x;
            if (x is char) return ((char)x).ToString();
            if (x is global::System.Collections.IEnumerable)
            {
                ApList l = new ApList();
                foreach (object y in (global::System.Collections.IEnumerable)x)
                {
                    if (l.Count >= 2000000) throw new ApBad("a sequence too long to compare");
                    l.Add(ApV(y));
                }
                return l;
            }
            return x;
        }
        static bool ApB(object x)
        {
            if (x is bool) return (bool)x;
            throw new ApBad("not a truth value");
        }
        static ApBig ApInt(object x)
        {
            if (x is ApBig) return (ApBig)x;
            throw new ApBad("not an integer");
        }
        static bool ApNum(object x) { return x is ApBig || x is double; }
        static double ApD(object x) { return x is double ? (double)x : (double)(ApBig)x; }
        static object ApArith(char op, object a, object b)
        {
            if (a is ApBig && b is ApBig)
            {
                ApBig x = (ApBig)a, y = (ApBig)b;
                return op == '+' ? x + y : op == '-' ? x - y : x * y;
            }
            if (ApNum(a) && ApNum(b))
            {
                double p = ApD(a), q = ApD(b);
                return op == '+' ? p + q : op == '-' ? p - q : p * q;
            }
            if (op == '+' && a is string && b is string) return (string)a + (string)b;
            if (op == '+' && a is ApList && b is ApList)
            {
                ApList l = new ApList((ApList)a);
                l.AddRange((ApList)b);
                return l;
            }
            throw new ApBad("arithmetic on values that are not numbers");
        }
        static object ApNeg(object a)
        {
            if (a is ApBig) return -(ApBig)a;
            if (a is double) return -(double)a;
            throw new ApBad("not a number");
        }
        // -1, 0, 1, or null when the two do not compare (a NaN): then < <= > >= are all false
        static int? ApCmp(object a, object b)
        {
            if (a is ApBig && b is ApBig) return ((ApBig)a).CompareTo((ApBig)b);
            if (a is double && b is double)
            {
                double p = (double)a, q = (double)b;
                if (double.IsNaN(p) || double.IsNaN(q)) return null;
                return p < q ? -1 : p > q ? 1 : 0;
            }
            if (a is ApBig && b is double) return ApMixed((ApBig)a, (double)b);
            if (a is double && b is ApBig) { int? c = ApMixed((ApBig)b, (double)a); return c == null ? c : -c; }
            if (a is string && b is string)
            {
                int c = string.CompareOrdinal((string)a, (string)b);
                return c < 0 ? -1 : c > 0 ? 1 : 0;
            }
            throw new ApBad("values that have no order");
        }
        static int? ApMixed(ApBig a, double d)
        {
            if (double.IsNaN(d)) return null;
            if (double.IsPositiveInfinity(d)) return -1;
            if (double.IsNegativeInfinity(d)) return 1;
            double f = global::System.Math.Floor(d);
            ApBig whole = (ApBig)f;
            if (a > whole) return 1;
            if (a < whole) return -1;
            return f == d ? 0 : -1;
        }
        static bool ApEq(object a, object b)
        {
            if (a == null || b == null) return a == null && b == null;
            if (ApNum(a) && ApNum(b)) { int? c = ApCmp(a, b); return c != null && c == 0; }
            if ((a is bool && ApNum(b)) || (b is bool && ApNum(a))) throw new ApBad("a truth value compared with a number");
            if (a is bool && b is bool) return (bool)a == (bool)b;
            if (a is string && b is string) return string.Equals((string)a, (string)b, global::System.StringComparison.Ordinal);
            if (a is ApList && b is ApList)
            {
                ApList x = (ApList)a, y = (ApList)b;
                if (x.Count != y.Count) return false;
                for (int k = 0; k < x.Count; k++) { if (!ApEq(x[k], y[k])) return false; }
                return true;
            }
            if (a is ApBig || a is double || a is bool || a is string || a is ApList) return false;
            if (b is ApBig || b is double || b is bool || b is string || b is ApList) return false;
            return a.Equals(b);
        }
        static object ApLen(object x)
        {
            if (x is string) return (ApBig)((string)x).Length;
            if (x is ApList) return (ApBig)((ApList)x).Count;
            throw new ApBad("no length");
        }
        static object ApAt(object x, object i)
        {
            ApBig k = ApInt(i);
            if (x is ApList)
            {
                ApList l = (ApList)x;
                if (k < 0 || k >= l.Count) throw new ApBad("a clause index outside the list");
                return l[(int)k];
            }
            if (x is string)
            {
                string s = (string)x;
                if (k < 0 || k >= s.Length) throw new ApBad("a clause index outside the string");
                return s[(int)k].ToString();
            }
            throw new ApBad("not indexable");
        }
        static bool ApAll(object lo0, object hi0, ApFn f, bool every)
        {
            ApBig lo = ApInt(lo0), hi = ApInt(hi0);
            if (hi - lo > 5000000) throw new ApBad("a range too long to go through");
            for (ApBig k = lo; k < hi; k++)
            {
                if (f(k) != every) return !every;
            }
            return every;
        }
        static bool ApEach(object xs, ApFn f, bool every)
        {
            if (xs is string)
            {
                foreach (char c in (string)xs) { if (f(c.ToString()) != every) return !every; }
                return every;
            }
            if (!(xs is ApList)) throw new ApBad("not a sequence");
            foreach (object y in (ApList)xs) { if (f(y) != every) return !every; }
            return every;
        }
        static object ApAbs(object a)
        {
            if (a is ApBig) return ApBig.Abs((ApBig)a);
            if (a is double) return global::System.Math.Abs((double)a);
            throw new ApBad("not a number");
        }
        static object ApPick(bool least, object[] items)
        {
            ApList l = items.Length == 1 && items[0] is ApList ? (ApList)items[0] : new ApList(items);
            if (l.Count == 0) throw new ApBad("the least or greatest of nothing");
            object best = l[0];
            foreach (object y in l)
            {
                int? c = ApCmp(y, best);
                if (c == null) throw new ApBad("values that have no order");
                if (least ? c < 0 : c > 0) best = y;
            }
            return best;
        }
        static object ApMin(params object[] items) { return ApPick(true, items); }
        static object ApMax(params object[] items) { return ApPick(false, items); }
        static object ApTdiv(object a, object b) { return ApBig.Divide(ApInt(a), ApInt(b)); }
        static object ApRem(object a, object b) { return ApBig.Remainder(ApInt(a), ApInt(b)); }
        static object ApFdiv(object a, object b)
        {
            ApBig x = ApInt(a), y = ApInt(b), r;
            ApBig q = ApBig.DivRem(x, y, out r);
            if (!r.IsZero && ((r.Sign < 0) != (y.Sign < 0))) q -= 1;
            return q;
        }
        static object ApFmod(object a, object b)
        {
            ApBig x = ApInt(a), y = ApInt(b);
            ApBig r = ApBig.Remainder(x, y);
            if (!r.IsZero && ((r.Sign < 0) != (y.Sign < 0))) r += y;
            return r;
        }

        // an exception the runtime or the library raised is a failure of the method; one the
        // file's own code threw is the method declining the input
        static bool ApRuntime(ApExc e)
        {
            if (e is global::System.IndexOutOfRangeException || e is global::System.NullReferenceException ||
                e is global::System.ArithmeticException || e is global::System.InvalidCastException ||
                e is global::System.ArrayTypeMismatchException ||
                e is global::System.Collections.Generic.KeyNotFoundException) return true;
            if (e is global::System.ArgumentOutOfRangeException) return ApLibrary(e);
            if (e is global::System.ArgumentException) return false;
            if (e is global::System.InvalidOperationException) return ApLibrary(e);
            return false;
        }
        static bool ApLibrary(ApExc e)
        {
            try
            {
                global::System.Reflection.MethodBase m = e.TargetSite;
                if (m == null || m.DeclaringType == null) return false;
                global::System.Type t = m.DeclaringType;
                if (t.Assembly == typeof(ApHarness).Assembly) return false;
                // ArgumentNullException.ThrowIfNull and the like: called by the file's own code to decline
                if (typeof(ApExc).IsAssignableFrom(t)) return false;
                return true;
            }
            catch (ApExc) { return false; }
        }
        static string ApDescribe(ApExc e)
        {
            string s = e.GetType().FullName;
            try { string m = e.Message; if (m != null) s = s + ": " + m.Split('\n')[0].Trim(); } catch (ApExc) { }
            return s;
        }
        static string ApJson(string s)
        {
            global::System.Text.StringBuilder b = new global::System.Text.StringBuilder("\"");
            if (s.Length > 300) s = s.Substring(0, 300) + "...";
            foreach (char c in s)
            {
                if (c == '"' || c == '\\') { b.Append('\\'); b.Append(c); }
                else if (c >= 32 && c <= 126) b.Append(c);
                else { b.Append("\\u"); b.Append(((int)c).ToString("x4", ApInv)); }
            }
            b.Append('"');
            return b.ToString();
        }
        static string ApShow(object v)
        {
            if (v == null) return "null";
            if (v is bool) return (bool)v ? "true" : "false";
            if (v is ApBig) return ((ApBig)v).ToString(ApInv);
            if (v is double)
            {
                double d = (double)v;
                if (double.IsNaN(d)) return "NaN";
                if (double.IsInfinity(d)) return d > 0 ? "Infinity" : "-Infinity";
                string t = d.ToString("R", ApInv);
                return t.IndexOf('.') < 0 && t.IndexOf('E') < 0 ? t + ".0" : t;
            }
            if (v is string) return ApJson((string)v);
            if (v is ApList)
            {
                global::System.Text.StringBuilder b = new global::System.Text.StringBuilder("[");
                ApList l = (ApList)v;
                for (int k = 0; k < l.Count && b.Length < 400; k++) { if (k > 0) b.Append(", "); b.Append(ApShow(l[k])); }
                b.Append(']');
                return b.ToString();
            }
            try { return "" + v; } catch (ApExc) { return "a value that cannot be printed"; }
        }
        static string ApFailure(int i, int clause, string outcome)
        {
            return "{\"case\": " + i.ToString(ApInv) + ", \"clause\": " + clause.ToString(ApInv) + ", \"outcome\": " + ApJson(outcome) + "}";
        }
"""

# compiles the two files; a second time with the default `global using` lines if the first fails
BUILD = r'''
import os, subprocess, sys
dotnet, csc, ref, work = sys.argv[1:5]
def stop(why):
    sys.stderr.write("not tested: %s\n" % why)
    sys.exit(1)
if not (dotnet and csc and ref):
    stop("the C# compiler (Roslyn/bincore/csc.dll) or the reference assemblies of the .NET SDK were not found")
refs = ["-r:" + os.path.join(ref, n + ".dll") for n in sys.argv[5:] if os.path.isfile(os.path.join(ref, n + ".dll"))]
base = [dotnet, "exec", csc, "-nologo", "-noconfig", "-nostdlib", "-nosdkpath", "-warn:0", "-optimize+", "-debug-",
        "-target:exe", "-main:ApHarnessNs.ApHarness", "-out:" + os.path.join(work, "unit.dll")] + refs + [
        os.path.join(work, "unit.cs"), os.path.join(work, "ap_harness.cs")]
first = None
for extra in ([], [os.path.join(work, "ap_usings.cs")]):
    try:
        r = subprocess.run(base + extra, capture_output=True, text=True, timeout=60, cwd=work, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        stop("the C# compiler did not finish in 60 seconds")
    if r.returncode == 0:
        sys.exit(0)
    first = first or r
said = (first.stdout + "\n" + first.stderr).replace(work + os.sep, "")
rows = [x for x in said.split("\n") if "error" in x]
sys.stderr.write("\n".join(rows[:5] or [said.strip()[-300:]]) + "\n")
sys.exit(1)
'''

# runs the compiled harness; a stack overflow ends the process, so the case is read from its log
RUN = r'''
import json, os, subprocess, sys
dotnet, work = sys.argv[1:3]
def stop(why):
    sys.stderr.write("not tested: %s\n" % why)
    sys.exit(1)
try:
    r = subprocess.run([dotnet, "exec", "--runtimeconfig", os.path.join(work, "unit.runtimeconfig.json"),
                        os.path.join(work, "unit.dll")], capture_output=True, timeout=60, cwd=work, stdin=subprocess.DEVNULL)
except subprocess.TimeoutExpired:
    stop("the test program did not finish in 60 seconds (a call may not end)")
out, err = r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")
if r.returncode == 0:
    sys.stdout.write(out)
    sys.exit(0)
marks = [x.strip() for x in err.split("\n") if x.startswith("ap-in ") or x.strip() == "ap-out"]
if marks and marks[-1].startswith("ap-in ") and "Stack overflow" in err:
    print(json.dumps({"ran": len(marks), "failure": {"case": int(marks[-1].split()[1]), "clause": -1,
          "outcome": "stack overflow in the call: the runtime ended the process (main thread, default stack size)"}}))
    sys.exit(0)
last = [x for x in err.strip().split("\n") if x.strip() and not x.startswith("ap-")]
stop("the test program ended abnormally (exit status %d)%s" % (r.returncode, ": " + last[0].strip()[:160] if last else ""))
'''


def _numbers(name):
    return tuple(int(x) for x in re.findall(r"\d+", name)[:4])


def sdk(dotnet):
    """(csc.dll, folder of reference assemblies, target name, framework version) of the SDK that
    `dotnet` belongs to; None for what was not found."""
    if not dotnet:
        return None, None, None, None
    root = os.path.dirname(os.path.realpath(dotnet))

    def versions(*parts):
        d = os.path.join(root, *parts)
        return sorted((x for x in os.listdir(d) if re.match(r"^\d+\.\d+\.\d+", x)), key=_numbers) if os.path.isdir(d) else []
    csc = None
    for v in reversed(versions("sdk")):
        cand = os.path.join(root, "sdk", v, "Roslyn", "bincore", "csc.dll")
        if os.path.isfile(cand):
            csc = cand
            break
    runtimes = {_numbers(v)[:2] for v in versions("shared", "Microsoft.NETCore.App")}
    for v in reversed(versions("packs", "Microsoft.NETCore.App.Ref")):
        major = _numbers(v)[:2]
        ref = os.path.join(root, "packs", "Microsoft.NETCore.App.Ref", v, "ref", "net%d.%d" % major)
        if major in runtimes and os.path.isfile(os.path.join(ref, "System.Runtime.dll")):
            return csc, ref, "net%d.%d" % major, "%d.%d.0" % major
    return csc, None, None, None


class CSharp(Language):
    name = "csharp"
    suffixes = (".cs",)
    needs = ("dotnet",)
    file = "unit.cs"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # Nothing that reaches outside the method, depends on the moment or on chance, or could stand
    # in for a name the harness relies on, is run on generated inputs. The patterns are applied to
    # the whole text, comments included: a refusal too many is safe.
    refuse = (
        r"\bSystem\s*\.\s*(?:IO|Net|Diagnostics|Reflection|Threading|Runtime|Security|Timers|Data|Xml|Web|Windows|"
        r"Drawing|Management|Configuration|CodeDom|Resources|Formats|Text\s*\.\s*Json|Environment|AppDomain|"
        r"Activator|GC|AppContext|Random|DateTime|Console\s*\.\s*(?!Write(?:Line)?\s*\())\w*",
        r"\bMicrosoft\s*\.\s*\w+",
        r"\bConsole\s*\.\s*(?!Write(?:Line)?\s*\()\w+",
        r"\bEnvironment\b", r"\bAppDomain\b", r"\bAppContext\b", r"\bActivator\b", r"\bGC\s*\.", r"\bDebugger\b",
        r"\bFile(?:Info|Stream)?\s*[.(]", r"\bDirectory(?:Info)?\s*[.(]", r"\bPath\s*\.", r"\bStream(?:Reader|Writer)\b",
        r"\bProcess(?:StartInfo)?\b", r"\bHttpClient\b", r"\bWebClient\b", r"\bSocket\b", r"\bTcp(?:Client|Listener)\b",
        r"\bDateTime\w*", r"\bTimeProvider\b", r"\bStopwatch\b", r"\bTimeZoneInfo\b",
        r"\bRandom\w*", r"\bGuid\s*\.\s*NewGuid", r"\.\s*GetHashCode\s*\(", r"\.\s*Shuffle\s*\(",
        r"\bThread\w*", r"\bTask\b", r"\bValueTask\b", r"\bParallel\b", r"\bTimer\b", r"\basync\b", r"\bawait\b",
        r"\bunsafe\b", r"\bDllImport\b", r"\bLibraryImport\b", r"\bextern\b", r"\bstackalloc\b", r"\bfixed\s*\(",
        r"\bMarshal\b", r"\bMemoryMarshal\b", r"\bUnsafe\b", r"\bGCHandle\b", r"\bIntPtr\b", r"\bdynamic\b",
        r"\btypeof\s*\(", r"\.\s*GetType\s*\(", r"\bType\s*\.\s*GetType\b", r"\bAssembly\b", r"\bMethodInfo\b",
        r"\bModuleInitializer\b", r"\bInterceptsLocation\b", r"\bUnsafeAccessor\b",
        r"\bstatic\s+(?:async\s+)?(?:void|int|System\.Int32|Task(?:\s*<\s*int\s*>)?)\s+Main\s*\(",
        r"\bglobal\s+using\b", r"\bextern\s+alias\b", r"\bnamespace\s+(?:System|Microsoft)\b", r"^[ \t]*#\s*(?:r|load|line)\b",
        r"\bApHarness\w*",
        # a static variable: the method's answer could depend on the calls made before. Constants
        # and `static readonly` values of a plain type are let through; a static readonly array
        # or collection is not, since what it holds can change
        r"^[ \t]*(?:\[[^\]\n]*\][ \t]*)*(?:(?:public|private|internal|protected|volatile|new)\s+)*static\s+"
        r"(?:(?:public|private|internal|protected|volatile|new)\s+)*"
        r"(?!readonly\s+(?:int|long|bool|string|double|char|float|decimal|uint|ulong|short|byte)\s+@?\w+\s*[=;]|"
        r"class\b|struct\b|record\b|partial\b|void\b|const\b|event\b|implicit\b|explicit\b|extern\b|unsafe\b|"
        r"async\b|abstract\b|sealed\b)"
        r"[A-Za-z_][\w.<>\[\],? \t]*?[ \t]+@?[A-Za-z_]\w*[ \t]*(?:=(?![=>])|;|\{[^}\n]*\b(?:set|init)\b)",
    )
    HEAD = re.compile(
        r"^([ \t]*)((?:\[[^\]\n]*\][ \t]*)*)([A-Za-z_][^\n;{}()=]*?[\w>\]?])\s+(@?[A-Za-z_]\w*)\s*(<[^<>()\n]*>)?\s*\(", re.M)
    TAIL = re.compile(r"\s*(where\b[^{;=]*)?\s*(\{|=>)")
    TYPE = re.compile(r"\b(?:record\s+)?(class|struct|interface)\s+(@?[A-Za-z_]\w*)\s*(<)?|\b(record)\s+(@?[A-Za-z_]\w*)\s*(<)?")
    SPACE = re.compile(r"\bnamespace\s+([\w.\s]+?)\s*$")
    FILE_SPACE = re.compile(r"^[ \t]*namespace\s+([\w.]+)\s*;", re.M)

    # --- reading the source ------------------------------------------------------------
    def scopes(self, code, upto):
        """What encloses the offset `upto`: [("namespace", name) | ("type", word, name, generic) | ("other",)]."""
        stack, last = [], 0
        for m in re.finditer(r"[{};]", code[:upto]):
            c = m.group(0)
            if c == "{":
                head = code[last:m.start()]
                space, kind = self.SPACE.search(head), None
                for kind in self.TYPE.finditer(head):
                    break
                if kind and not re.search(r"\bnew\s*$|\bwhere\b[^{]*:\s*$", head[:kind.start()]):
                    word, name, generic = (kind.group(1), kind.group(2), kind.group(3)) if kind.group(1) else (
                        kind.group(4), kind.group(5), kind.group(6))
                    stack.append(("type", word, name, bool(generic)))
                elif space and "(" not in head:
                    stack.append(("namespace", "".join(space.group(1).split())))
                else:
                    stack.append(("other",))
            elif c == "}" and stack:
                stack.pop()
            last = m.end()
        return stack

    def functions(self, text):
        code = mask(text)
        outer = self.FILE_SPACE.search(code)
        out = []
        for m in self.HEAD.finditer(code):
            name = m.group(4)
            if name in NOT_A_NAME:
                continue
            words, rest = [], m.group(3).strip()
            while True:
                w = re.match(r"^([a-z]+)\s+", rest)
                if not w or w.group(1) not in MODIFIERS:
                    break
                words.append(w.group(1))
                rest = rest[w.end():]
            if rest in MODIFIERS or not rest or set(re.findall(r"[A-Za-z_]\w*", rest)) & NOT_A_TYPE:
                continue                    # a constructor, an operator, a declaration of another kind
            stack = self.scopes(code, m.start())
            if any(s[0] == "other" for s in stack) or not any(s[0] == "type" for s in stack):
                continue                    # a local function, or not in a type at all
            depth, j = 1, m.end()
            while j < len(code) and depth:
                depth += {"(": 1, ")": -1}.get(code[j], 0)
                j += 1
            if depth:
                continue
            tail = self.TAIL.match(code, j)
            if not tail:
                continue                    # no body: abstract, an interface member, a delegate
            types = [s for s in stack if s[0] == "type"]
            spaces = ([outer.group(1)] if outer else []) + [s[1] for s in stack if s[0] == "namespace"]
            why = None
            if len(types) > 1 or stack[-1][0] != "type":
                why = "this (a method of a nested type)"
            elif types[0][1] == "interface":
                why = "this (a method of an interface)"
            elif types[0][3]:
                why = "this (a method of a generic type: a type parameter)"
            elif m.group(5) or tail.group(1):
                why = "this (a method with a type parameter)"
            elif "static" not in words:
                why = "this (an instance method)"
            elif set(words) & {"unsafe", "extern", "async", "abstract", "partial"}:
                why = "this (a method with the modifier %s)" % sorted(set(words) & {"unsafe", "extern", "async", "abstract", "partial"})[0]
            elif not ("public" in words or ("internal" in words and "private" not in words)):
                why = "this (a method that is not public or internal: the test program cannot call it)"
            elif name == types[0][2] or name.startswith("@") or types[0][2].startswith("@"):
                why = "this (a name the test program cannot use)"
            params = []
            inside, masked = text[m.end():j - 1], code[m.end():j - 1]
            for a, b in split_top(masked):
                part = re.sub(r"^\s*(?:\[[^\]]*\]\s*)*", "", masked[a:b]).strip()
                pm = re.match(r"^(.+?)\s+(@?[A-Za-z_]\w*)$", part, re.S)
                if "=" in part or not pm or re.match(r"^(?:ref|out|in|params|this|scoped|readonly)\b", part):
                    # a default value, ref, out, in, params, an extension receiver
                    nm = re.search(r"(@?[A-Za-z_]\w*)\s*(?:=.*)?$", part.split("=")[0].strip() if "=" in part else part, re.S)
                    params.append((nm.group(1) if nm else inside[a:b].strip(), None))
                    continue
                ptype, pname = pm.group(1).strip(), pm.group(2)
                if pname == "result" or pname.startswith("@") or re.match(r"^(?:ap_|Ap[A-Z])", pname):
                    ptype = None            # the clause language or the harness could not name it
                params.append((pname, ptype))
            out.append({"name": name, "line": text.count("\n", 0, m.start()) + 1, "params": params,
                        "ret": "".join(rest.split()) or None, "_why": why,
                        "csharp": {"call": "global::" + ".".join(spaces + [types[0][2], name])}})
        seen = {}
        for f in out:
            seen[f["name"]] = seen.get(f["name"], 0) + 1
        for f in out:
            why = f.pop("_why") or ("this (an overloaded method, or one name in two types)" if seen[f["name"]] > 1 else None)
            if why:                         # refused by the core: no values can be made for it
                f["params"] = [(why, None)] + f["params"]
        return out

    def kind(self, type_text_):
        return kind_of(parse_type(type_text_))

    # --- printing clauses --------------------------------------------------------------
    def literal(self, v, kind):
        """A constant of a clause (case values are printed by `value`, with their declared type)."""
        if kind == "bool":
            return "true" if v else "false"
        if kind == "int":
            if -(2 ** 63) < v < 2 ** 63:
                return "((ApBig)%dL)" % v if v >= 0 else "((ApBig)(%dL))" % v
            return 'ApBig.Parse("%d", ApInv)' % v
        if kind == "float":
            return float_literal(v)
        if kind == "str":
            return string_literal(v)
        raise Unreadable("a constant of another kind")

    def expr(self, n, params, bound=(), old=False):
        """The clause as C# over the clause view (see the module text): every value is an `object`
        handled by the Ap helpers, every condition is taken through ApB."""
        go = lambda x, b=bound, o=old: self.expr(x, params, b, o)
        truth = lambda x, b=bound, o=old: "ApB(%s)" % self.expr(x, params, b, o)

        def fresh(var):
            inner = bound + (var,)
            return inner, "ap_b%d_%s" % (len(inner) - 1, var)

        def loop(var, lo, hi, body, every):
            inner, name = fresh(var)
            return "ApAll(%s, %s, (object %s) => %s, %s)" % (lo, hi, name, truth(body, inner), "true" if every else "false")
        if isinstance(n, ast.Constant):
            if type(n.value) in (bool, int, str, float):
                return self.literal(n.value, {bool: "bool", int: "int", str: "str", float: "float"}[type(n.value)])
            raise Unreadable("a constant of another kind")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return "ap_b%d_%s" % (len(bound) - 1 - bound[::-1].index(n.id), n.id)
            if n.id == "result":
                return "ap_result"
            if n.id in params:
                return ("ap_o_%s" if old else "ap_p_%s") % n.id
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(truth(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % truth(n.operand)
            if isinstance(n.op, ast.USub):
                return "ApNeg(%s)" % go(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = go(n.left), go(n.right)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "ApArith('%s', %s, %s)" % ({ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], a, b)
            if isinstance(n.op, ast.FloorDiv):
                return "ApFdiv(%s, %s)" % (a, b)
            if isinstance(n.op, ast.Mod):
                return "ApFmod(%s, %s)" % (a, b)
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    parts.append("(%sApEq(%s, %s))" % ("!" if isinstance(op, ast.NotEq) else "", a, b))
                elif type(op) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    parts.append("(ApCmp(%s, %s) %s 0)" % (a, b, {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}[type(op)]))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.Subscript):
            return "ApAt(%s, %s)" % (go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return "(%s ? (object)%s : (object)%s)" % (truth(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                return "ApLen(%s)" % go(a[0])
            if f == "old" and len(a) == 1:
                return self.expr(a[0], params, bound, True)
            if f == "implies" and len(a) == 2:
                return "(!%s || %s)" % (truth(a[0]), truth(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return loop(a[0].id, go(a[1]), go(a[2]), a[3], f == "forall")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return loop(g.target.id, lo, go(g.iter.args[-1]), a[0].elt, f == "all")
                inner, name = fresh(g.target.id)
                return "ApEach(%s, (object %s) => %s, %s)" % (go(g.iter), name, truth(a[0].elt, inner), "true" if f == "all" else "false")
            if f == "abs" and len(a) == 1:
                return "ApAbs(%s)" % go(a[0])
            if f in ("min", "max") and a:
                return "Ap%s(%s)" % (f.capitalize(), ", ".join("(object)%s" % go(x) for x in a))
            if f in ("tdiv", "rem") and len(a) == 2:
                return "Ap%s(%s, %s)" % (f.capitalize(), go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        args = ["ap_a%d" % i for i in range(len(names))]
        wanted = max(1, len(cases) // 6)
        void = fn.get("ret") in (None, "void")
        call = "%s(%s)" % (fn["csharp"]["call"], ", ".join(args))
        sig = "".join(", %s %s" % (type_text(t), a) for a, t in zip(args, trees))
        checks = "".join(
            "            {\n"
            "                bool? ap_c;\n"
            "                try { ap_c = ApB(%s); } catch (ApExc) { ap_c = null; }\n"
            "                if (ap_c == null) { }\n"
            "                else if (ap_c == true) ApHeld[%d]++;\n"
            "                else if (ApFail == null) ApFail = ApFailure(ap_i, %d, ApShow(ap_result));\n"
            "            }\n" % (c, j, j) for j, c in enumerate(ensures))
        one = (
            "        static void ApOne(int ap_i%s)\n"
            "        {\n"
            "            if (ApFail != null || ApRan >= %d) return;\n"
            "            object ap_result = null;\n"
            # the entry values, copied before the call
            "%s"
            "            try\n"
            "            {\n%s"
            "                if (!(%s)) return;\n"
            "            }\n"
            "            catch (ApExc) { return; }\n"
            "            ApLog.Write(\"ap-in \" + ap_i.ToString(ApInv) + \"\\n\");\n"
            "            try\n"
            "            {\n"
            "                %s\n"
            "            }\n"
            "            catch (ApExc ap_e)\n"
            "            {\n"
            "                ApLog.Write(\"ap-out\\n\");\n"
            "                if (ApRuntime(ap_e)) ApFail = ApFailure(ap_i, -1, ApDescribe(ap_e));\n"
            "                return;\n"
            "            }\n"
            "            ApLog.Write(\"ap-out\\n\");\n"
            "            try\n"
            "            {\n%s"
            "            }\n"
            "            catch (ApExc) { return; }\n"
            "%s"
            "            if (ApFail == null) ApRan++;\n"
            "        }\n" % (
                sig, wanted,
                "".join("            object ap_o_%s = null, ap_p_%s = null;\n" % (p, p) for p in names),
                "".join("                ap_o_%s = ApV(%s); ap_p_%s = ap_o_%s;\n" % (p, a, p, p) for p, a in zip(names, args)),
                " && ".join("ApB(%s)" % c for c in requires) or "true",
                # a sequence the method returns is gone through here, inside the call
                ("%s;" % call) if void else ("ap_result = ApV((object)%s);" % call),
                "".join("                ap_p_%s = ApV(%s);\n" % (p, a) for p, a in zip(names, args)),
                checks))
        chunks, calls = [], []
        for start in range(0, len(cases), CHUNK):
            body = "".join("            ApOne(%d%s);\n" % (i, "".join(", " + value(v, t) for v, t in zip(cases[i], trees)))
                           for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("        static void ApRun%d()\n        {\n%s        }\n" % (len(chunks), body))
            calls.append("            ApRun%d();\n" % (len(chunks) - 1))
        main = (
            "        static int Main()\n"
            "        {\n"
            # what the method prints must not be read as the result line or as the log
            "            global::System.IO.StreamWriter ap_out = new global::System.IO.StreamWriter(global::System.Console.OpenStandardOutput());\n"
            "            ApLog = new global::System.IO.StreamWriter(global::System.Console.OpenStandardError());\n"
            "            ApLog.AutoFlush = true;\n"
            "            global::System.Console.SetOut(global::System.IO.TextWriter.Null);\n"
            "            global::System.Console.SetError(global::System.IO.TextWriter.Null);\n"
            "            global::System.Console.SetIn(global::System.IO.TextReader.Null);\n"
            "%s"
            "            ap_out.Write(\"{\\\"ran\\\": \" + ApRan.ToString(ApInv) + \", \\\"failure\\\": \" + (ApFail ?? \"null\") + "
            "\", \\\"held\\\": [\" + string.Join(\", \", ApHeld) + \"]}\\n\");\n"
            "            ap_out.Flush();\n"
            "            return 0;\n"
            "        }\n" % "".join(calls))
        body = ("namespace ApHarnessNs\n{\n"
                "    using ApBig = global::System.Numerics.BigInteger;\n"
                "    using ApList = global::System.Collections.Generic.List<object>;\n"
                "    using ApExc = global::System.Exception;\n"
                "    using ApBad = global::System.InvalidOperationException;\n"
                "    using ApFn = global::System.Func<object, bool>;\n\n"
                "    internal static class ApHarness\n    {\n"
                "        static readonly long[] ApHeld = new long[%d];\n%s\n%s\n%s\n%s    }\n}\n"
                % (len(ensures), PRELUDE, one, "".join(chunks), main))
        return source + ("" if source.endswith("\n") else "\n") + SPLIT + body

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        with open(path, encoding="utf-8") as fh:
            source, _, body = fh.read().rpartition(SPLIT)
        dotnet = find_tool("dotnet")
        csc, ref, target, version = sdk(dotnet)
        for name, text in (("unit.cs", source), ("ap_harness.cs", body), ("ap_usings.cs", USINGS),
                           ("unit.runtimeconfig.json", json.dumps({"runtimeOptions": {
                               "tfm": target or "", "framework": {"name": "Microsoft.NETCore.App", "version": version or ""},
                               # memory is limited (a call may ask for a huge array on a shared machine),
                               # and the culture is fixed so that a run does not depend on the machine's
                               "configProperties": {"System.GC.HeapHardLimit": 2 ** 31, "System.GC.Concurrent": False,
                                                    "System.GC.Server": False, "System.Globalization.Invariant": True}}}))):
            with open(os.path.join(real, name), "w", encoding="utf-8") as fh:
                fh.write(text)
        return [([sys.executable, "-I", "-c", BUILD, dotnet or "", csc or "", ref or "", real] + list(REFERENCES), 150),
                ([sys.executable, "-I", "-c", RUN, dotnet or "", real], 80)]

    def environment(self, work):
        from ..backends import find_tool
        env = dict(os.environ)
        dotnet = find_tool("dotnet")
        # the tools' own folders: nothing is written to the home folder
        base = os.environ.get("ANYPROOF_TOOLS")
        state = os.path.join(base, "dotnet") if base else ""
        if not (state and os.path.isdir(state) and os.access(state, os.W_OK)):
            state = os.path.realpath(work)
        env.update({"DOTNET_CLI_HOME": os.path.join(state, "home"), "NUGET_PACKAGES": os.path.join(state, "nuget"),
                    "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1", "DOTNET_MULTILEVEL_LOOKUP": "0",
                    "DOTNET_EnableDiagnostics": "0", "DOTNET_SKIP_FIRST_TIME_EXPERIENCE": "1"})
        if dotnet:
            env["DOTNET_ROOT"] = os.path.dirname(os.path.realpath(dotnet))
        for name in ("DOTNET_STARTUP_HOOKS", "DOTNET_ADDITIONAL_DEPS", "DOTNET_SHARED_STORE", "DOTNET_gcServer",
                     "DOTNET_GCHeapHardLimit", "CORECLR_ENABLE_PROFILING", "DOTNET_ROLL_FORWARD"):
            env.pop(name, None)
        return env


LANGUAGE = CSharp()
