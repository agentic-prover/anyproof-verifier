"""Dart 3, tested against its contract (no proof method here).

The harness is the user's file unchanged (one import of `dart:async` under a prefix is put on its
first line, so line numbers stay), followed by helpers, one typed forwarder `apCall` to the real
function, `apOne` that runs a case, the cases as calls with literals of exactly the declared
parameter types, and `main`. One file, no packages: `dart run unit.dart` (the VM starts in about
0.3 s; `dart compile exe` of the same file takes about 0.9 s before it runs).

Clauses are evaluated over a view of the values in which every `int` is a `BigInt` and every List
is a new unmodifiable list. A Dart `int` is 64 bits and wraps silently; a clause is about
integers, so `result == a + b` is false where the function's `a + b` wrapped. A clause whose
evaluation throws (an index out of range, a division by zero, values of kinds that cannot be
compared) is not evaluated for that case: it is neither a failure nor counted as held.

What the function throws:
- StateError, TypeError (a failed cast, `!` on null), NoSuchMethodError, UnsupportedError (which
  `~/` by zero raises as IntegerDivisionByZeroException), StackOverflowError,
  ConcurrentModificationError, OutOfMemoryError, AssertionError, a late-initialisation error:
  failures.
- RangeError (a subclass of ArgumentError): a failure when library code threw it (`xs[i]`,
  `sublist`, `substring`), the function declining the input when the function's own code threw
  it. The two are told apart by the stack trace: frames of the error classes' own constructors
  and `check...` helpers (`RangeError.checkNotNegative`) are skipped, and the first frame left is
  either in the file under test (own code) or in a `dart:` library.
- any other ArgumentError, and everything else (FormatException, a thrown value of the file's own
  type): the function declining the input, neither a failure nor a pass.
"""
import ast
import os
import re

from ..langtest import Language, Unreadable

SCALARS = {"int": "int", "bool": "bool", "String": "str", "double": "float"}
CHUNK = 50          # cases per generated function
WANTED = 200
# names of dart:core that the harness relies on: a file that declares one of them is not run
RESERVED = {"int", "double", "bool", "num", "String", "List", "BigInt", "Object", "print", "identical", "StringBuffer",
            "Error", "ArgumentError", "RangeError", "StateError", "TypeError", "NoSuchMethodError", "UnsupportedError",
            "StackOverflowError", "ConcurrentModificationError", "OutOfMemoryError", "AssertionError", "StackTrace",
            "Function", "Iterable", "FormatException", "RegExp", "Never", "result"}
NOT_DECLARATIONS = (r"const|typedef|import|export|part|library|class|abstract|mixin|enum|extension|sealed|base|interface|"
                    r"external|return|throw|else|case|default|await|yield")
TYPE = r"[A-Za-z_][\w.]*(?:<[^;={}()\n]*>)?\??"
CONSTANT = r"""(?:-?[ \t]*[\d.][\w.+-]*|true|false|r?'[^'\n]*'|r?"[^"\n]*"|const\b[^;]*)"""


def mask(text):
    """`text` with the inside of comments and strings blanked, positions kept."""
    out, n = list(text), len(text)

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    def string_end(i):
        """The position after the string that opens at `i`; `${...}` may hold strings of its own."""
        raw = i > 0 and text[i - 1] == "r" and not (i > 1 and (text[i - 2].isalnum() or text[i - 2] in "_$"))
        q = text[i]
        triple = text[i:i + 3] == q * 3
        close = q * 3 if triple else q
        j = i + len(close)
        while j < n:
            if text.startswith(close, j):
                return j + len(close)
            c = text[j]
            if not triple and c == "\n":
                return j
            if not raw and c == "\\":
                j += 2
            elif not raw and c == "$" and text[j + 1:j + 2] == "{":
                depth, j = 1, j + 2
                while j < n and depth:
                    c = text[j]
                    if c in "'\"":
                        j = string_end(j)
                        continue
                    depth += {"{": 1, "}": -1}.get(c, 0)
                    j += 1
            else:
                j += 1
        return n
    i = 0
    while i < n:
        two = text[i:i + 2]
        if two == "//":
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif two == "/*":
            depth, j = 1, i + 2             # Dart block comments nest
            while j < n and depth:
                if text[j:j + 2] == "/*":
                    depth, j = depth + 1, j + 2
                elif text[j:j + 2] == "*/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif text[i] in "'\"":
            j = string_end(i)
            blank(i + 1, j - 1)
            i = max(j, i + 1)
        else:
            i += 1
    return "".join(out)


def declarations(code, start, end):
    """The declarations between `start` and `end` of masked code, which must be the top level or
    the inside of one class body: (first, head end, end, what ends the head: "{", "=>", "=", ";")."""
    i = start
    while True:
        while i < end and code[i].isspace():
            i += 1
        if i >= end:
            return
        a, depth, h, term = i, 0, None, None
        while i < end:
            ch = code[i]
            if ch in "([{":
                if ch == "{" and depth == 0 and h is None:
                    h, term = i, "{"
                depth += 1
            elif ch in ")]}":
                depth -= 1
                if depth < 0 or (ch == "}" and depth == 0 and term == "{"):
                    i += 1
                    break
            elif depth == 0 and ch == ";":
                if h is None:
                    h, term = i, ";"
                i += 1
                break
            elif depth == 0 and ch == "=" and h is None:
                if code[i + 1:i + 2] == ">":
                    h, term = i, "=>"
                elif code[i + 1:i + 2] != "=" and code[i - 1:i] not in ("=", "!", "<", ">"):
                    h, term = i, "="
            i += 1
        yield a, (i if h is None else h), i, term


def after_annotations(code, a, h):
    """The position in [a, h) after `@name` and `@name(...)` annotations."""
    while True:
        m = re.compile(r"\s*@[\w.]+").match(code, a, h)
        if not m:
            return a
        a = m.end()
        k = a
        while k < h and code[k] in " \t":
            k += 1
        if k < h and code[k] == "(":
            depth, k = 1, k + 1
            while k < h and depth:
                depth += {"(": 1, ")": -1}.get(code[k], 0)
                k += 1
            a = k
        while a < h and code[a].isspace():
            a += 1


def split_top(text):
    """(offset, part) of a parameter list between commas that are not inside brackets."""
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text + ","):
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        elif ch == "," and depth == 0:
            part = text[start:i]
            if part.strip():
                parts.append((start + len(part) - len(part.lstrip()), part.strip()))
            start = i + 1
    return parts


def parse_type(t):
    """A declared type as a tree: a scalar name or ("List", element tree). None when unknown."""
    t = re.sub(r"\s+", "", t or "")
    if t in SCALARS:
        return t
    m = re.match(r"^List<(.+)>$", t)
    if m:
        inner = parse_type(m.group(1))
        return ("List", inner) if inner else None
    return None


def type_text(tree):
    return tree if isinstance(tree, str) else "List<%s>" % type_text(tree[1])


def kind_of(tree):
    if tree is None:
        return None
    return SCALARS[tree] if isinstance(tree, str) else "list:" + kind_of(tree[1])


def string_literal(v):
    out = []
    for ch in v:
        if ch in '\\"$':
            out.append("\\" + ch)
        elif 0x20 <= ord(ch) <= 0x7e:
            out.append(ch)
        else:
            out.append("\\u{%x}" % ord(ch))
    return '"%s"' % "".join(out)


def float_literal(v):
    if v != v or v in (float("inf"), float("-inf")):
        raise Unreadable("a number that is not finite")
    return repr(v) if not repr(v).startswith("-") else "(%r)" % v


def value(v, tree):
    """The Dart expression that builds `v` with exactly the declared type."""
    if tree == "int":
        if isinstance(v, bool) or not isinstance(v, int) or not -2 ** 63 <= v < 2 ** 63:
            raise Unreadable("a value that is not a 64-bit integer")
        return "%d" % v if v >= 0 else "(%d)" % v
    if tree == "bool":
        return "true" if v else "false"
    if tree == "String":
        return string_literal(v)
    if tree == "double":
        return float_literal(float(v))
    return "<%s>[%s]" % (type_text(tree[1]), ", ".join(value(x, tree[1]) for x in v))


PRELUDE = r"""
int apRan = 0;
String? apFail;
Never apNo(String apWhy) => throw FormatException(apWhy);      // the clause has no value on this input
dynamic apI(String apText) => BigInt.parse(apText);
dynamic apView(dynamic x) {
  if (x is int) return BigInt.from(x);
  if (x is List) return List<dynamic>.unmodifiable(x.map(apView));
  return x;
}
int apMix(BigInt a, double d) {
  if (d.isNaN) apNo("not a number");
  if (d == double.infinity) return -1;
  if (d == double.negativeInfinity) return 1;
  final double f = d.floorToDouble();
  final int c = a.compareTo(BigInt.from(f));
  if (c != 0) return c;
  return d > f ? -1 : 0;
}
int apCmp(dynamic a, dynamic b) {
  if (a is BigInt && b is BigInt) return a.compareTo(b);
  if (a is BigInt && b is double) return apMix(a, b);
  if (a is double && b is BigInt) return -apMix(b, a);
  if (a is String && b is String) return a.compareTo(b);
  apNo("values that have no order");
}
bool apEq(dynamic a, dynamic b) {
  if (a is BigInt && b is BigInt) return a == b;
  if (a is double && b is double) return a == b;
  if (a is BigInt && b is double) return !b.isNaN && apMix(a, b) == 0;
  if (a is double && b is BigInt) return !a.isNaN && apMix(b, a) == 0;
  if (a is String && b is String) return a == b;
  if (a is bool && b is bool) return a == b;
  if (a is List && b is List) {
    if (a.length != b.length) return false;
    for (int k = 0; k < a.length; k++) {
      if (!apEq(a[k], b[k])) return false;
    }
    return true;
  }
  apNo("values of different kinds");
}
bool apLt(dynamic a, dynamic b) => (a is double && b is double) ? a < b : apCmp(a, b) < 0;
bool apLe(dynamic a, dynamic b) => (a is double && b is double) ? a <= b : apCmp(a, b) <= 0;
dynamic apLen(dynamic x) {
  if (x is String) return BigInt.from(x.length);
  if (x is List) return BigInt.from(x.length);
  apNo("no length");
}
dynamic apAt(dynamic x, dynamic i) {
  if (i is! BigInt || !(x is String || x is List)) apNo("no index");
  if (i.isNegative || i >= BigInt.from(x.length as int)) apNo("clause index");
  return x[i.toInt()];
}
double apD(dynamic a) => a is BigInt ? a.toDouble() : (a is double ? a : apNo("not a number"));
dynamic apAdd(dynamic a, dynamic b) {
  if (a is BigInt && b is BigInt) return a + b;
  if (a is String && b is String) return a + b;
  if (a is List && b is List) return <dynamic>[...a, ...b];
  return apD(a) + apD(b);
}
dynamic apSub(dynamic a, dynamic b) => (a is BigInt && b is BigInt) ? a - b : apD(a) - apD(b);
dynamic apMul(dynamic a, dynamic b) => (a is BigInt && b is BigInt) ? a * b : apD(a) * apD(b);
dynamic apNeg(dynamic a) => a is BigInt ? -a : -apD(a);
dynamic apAbs(dynamic a) => a is BigInt ? a.abs() : apD(a).abs();
dynamic apMin(dynamic a, dynamic b) => apLe(a, b) ? a : b;
dynamic apMax(dynamic a, dynamic b) => apLe(b, a) ? a : b;
dynamic apMinOf(dynamic a) => (a is List && a.isNotEmpty) ? a.reduce(apMin) : apNo("nothing to take the least of");
dynamic apMaxOf(dynamic a) => (a is List && a.isNotEmpty) ? a.reduce(apMax) : apNo("nothing to take the greatest of");
BigInt apB(dynamic a) => a is BigInt ? a : apNo("not an integer");
dynamic apTdiv(dynamic a, dynamic b) => apB(a) ~/ apB(b);
dynamic apRem(dynamic a, dynamic b) => apB(a).remainder(apB(b));
dynamic apFdiv(dynamic a0, dynamic b0) {
  final BigInt a = apB(a0), b = apB(b0);
  final BigInt q = a ~/ b, r = a.remainder(b);
  return (r != BigInt.zero && (r.isNegative != b.isNegative)) ? q - BigInt.one : q;
}
dynamic apFmod(dynamic a, dynamic b) => apB(a) - apB(b) * (apFdiv(a, b) as BigInt);
bool apRange(dynamic lo, dynamic hi, Function(dynamic) f, bool every) {
  for (BigInt k = apB(lo); k < apB(hi); k += BigInt.one) {
    if ((f(k) as bool) != every) return !every;
  }
  return every;
}
bool apEach(dynamic xs, Function(dynamic) f, bool every) {
  if (xs is! List) apNo("not a list");
  for (final dynamic x in xs) {
    if ((f(x) as bool) != every) return !every;
  }
  return every;
}
bool apOwn(StackTrace s) {
  // who threw: frames of the error classes themselves (constructors, RangeError.checkNotNegative
  // and the like) are skipped; the first frame left is the file under test or a dart: library
  for (final String row in s.toString().split("\n")) {
    final RegExpMatch? m = RegExp(r"^#\d+\s+(.+) \(([^()]*)\)\s*$").firstMatch(row);
    if (m == null) continue;
    final String name = m.group(1)!.replaceFirst("new ", "");
    if (name.startsWith("RangeError.") || name.startsWith("ArgumentError.") || name.startsWith("IndexError.")) continue;
    return m.group(2)!.startsWith("file:");
  }
  return false;
}
String? apRuntime(Object e, StackTrace s) {
  // a failure of the function, or null when the function declined the input
  String kind;
  if (e is ArgumentError) {
    if (e is! RangeError || apOwn(s)) return null;
    kind = "RangeError";
  } else if (e is StackOverflowError) {
    kind = "StackOverflowError";
  } else if (e is OutOfMemoryError) {
    kind = "OutOfMemoryError";
  } else if (e is StateError) {
    kind = "StateError";
  } else if (e is TypeError) {
    kind = "TypeError";
  } else if (e is NoSuchMethodError) {
    kind = "NoSuchMethodError";
  } else if (e is ConcurrentModificationError) {
    kind = "ConcurrentModificationError";
  } else if (e is UnsupportedError) {
    kind = e.runtimeType.toString() == "IntegerDivisionByZeroException" ? "IntegerDivisionByZeroException" : "UnsupportedError";
  } else if (e is AssertionError) {
    kind = "AssertionError";
  } else if (e is Error && e.runtimeType.toString().contains("LateError")) {
    kind = "LateInitializationError";
  } else {
    return null;
  }
  String text = kind;
  try { text = e.toString(); } catch (apE) { }
  return text.startsWith(kind) ? text : kind + ": " + text;
}
String apJson(String s0) {
  final String s = s0.length > 300 ? s0.substring(0, 300) + "..." : s0;
  final StringBuffer b = StringBuffer('"');
  for (final int c in s.codeUnits) {
    if (c == 34 || c == 92) {
      b.write("\\");
      b.writeCharCode(c);
    } else if (c >= 32 && c <= 126) {
      b.writeCharCode(c);
    } else {
      b.write("\\u" + c.toRadixString(16).padLeft(4, "0"));
    }
  }
  b.write('"');
  return b.toString();
}
String apShow(dynamic x) {
  if (x == null) return "null";
  if (x is String) return apJson(x);
  if (x is List) return "[" + x.map(apShow).join(", ") + "]";
  return x.toString();
}
String apFailure(int i, int clause, String outcome) =>
    '{"case": ' + i.toString() + ', "clause": ' + clause.toString() + ', "outcome": ' + apJson(outcome) + '}';
"""

CLASSY = re.compile(r"(?:(?:abstract|base|final|sealed|interface|mixin)\s+)*(class|mixin|enum|extension\s+type|extension|typedef)\b"
                    r"\s*(?:const\s+)?([A-Za-z_$][\w$]*)?")
DIRECTIVE = re.compile(r"(import|export|part|library)\b")
STATE = "a variable outside a function that is not a constant (state kept between calls)"


def constant_variable(code, a, h, b, term):
    """Whether the variable declared in code[a:b] can never change: `const`, or `final` with a
    literal or `const` value."""
    head = code[a:h]
    if re.match(r"(?:static\s+)?const\b", head):
        return True
    if term == "=" and re.match(r"(?:static\s+)?final\b", head) and not re.match(r"(?:static\s+)?late\b", head):
        return bool(re.match(r"^\s*%s\s*;?\s*$" % CONSTANT, code[h + 1:b], re.S))
    return False


def read_function(code, a, h, owner=None):
    """The function whose head is code[a:h], as a dict with "_why" (a reason it cannot be called by
    the harness, or None); None when this is not a function to report (a constructor, an operator)."""
    head = code[a:h]
    getter = re.search(r"\bget\s+([A-Za-z_$][\w$]*)\s*(?:async\*?|sync\*)?\s*$", head)
    if getter:
        return {"name": getter.group(1), "params": [], "ret": None, "_why": "this (a getter, not a function)"}
    groups, depth, start = [], 0, None
    for i, ch in enumerate(head):
        if ch in "([{":
            if ch == "(" and depth == 0:
                start = i
            depth += 1
        elif ch in ")]}":
            depth -= 1
            if ch == ")" and depth == 0 and start is not None:
                groups.append((start, i))
                start = None
    if not groups:
        return None
    ga, gb = groups[-1]
    suffix = head[gb + 1:].strip()
    pre = head[:ga].rstrip()
    why = None
    if pre.endswith(">"):                       # the function's own type parameters
        depth, k = 0, len(pre) - 1
        while k >= 0:
            depth += {">": 1, "<": -1}.get(pre[k], 0)
            if depth == 0:
                break
            k -= 1
        if k <= 0:
            return None
        pre = pre[:k].rstrip()
        why = "a type parameter"
    m = re.search(r"([A-Za-z_$][\w$]*)$", pre)
    if not m:
        return None
    name, before = m.group(1), pre[:m.start()].rstrip()
    if before.endswith(".") or re.search(r"\boperator$", before) or name == "operator" or name == owner:
        return None
    words = before.split()
    if "factory" in words or (owner and words[:1] == ["const"]):
        return None
    while words and words[0] in ("static", "external", "final", "covariant"):
        words.pop(0)
    ret = " ".join(words) or None
    if ret == "set" or (ret or "").endswith(" set"):
        return {"name": name, "params": [], "ret": None, "_why": "this (a setter, not a function)"}
    if suffix:
        why = why or "an async or generator function"
    if ret and "?" in ret:
        why = why or "a nullable result type %s (T? is not supported in this version)" % re.sub(r"\s+", "", ret)
    if name in RESERVED or re.match(r"^ap[A-Z_]", name) or name == "main":
        why = why or "a function with the name %s" % name
    params = []
    for at, part in split_top(head[ga + 1:gb]):
        if part[0] in "{[":
            why = why or "an optional or named parameter"
            for _, inner in split_top(part[1:-1]):
                nm = re.search(r"([A-Za-z_$][\w$]*)\s*(?:=.*)?$", inner, re.S)
                params.append((nm.group(1) if nm else inner, None))
            continue
        pm = re.match(r"^(?:(?:final|covariant|required)\s+)*(.+?)\s+([A-Za-z_$][\w$]*)$", part, re.S)
        if not pm or "(" in part or "=" in part or pm.group(1) in ("var", "final", "covariant", "required"):
            nm = re.search(r"([A-Za-z_$][\w$]*)\s*(?:\(.*\))?\s*$", part, re.S)
            params.append(("%s (no simple declared type)" % (nm.group(1) if nm else part), None))
            continue
        ptype, pname = re.sub(r"\s+", "", pm.group(1)), pm.group(2)
        if "?" in ptype:
            params.append(("%s (the nullable type %s: T? is not supported in this version)" % (pname, ptype), None))
        elif pname == "result" or pname.startswith("old_") or re.match(r"^ap[A-Z_]", pname) or pname in RESERVED:
            params.append(("%s (a name the test program uses itself)" % pname, None))
        else:
            params.append((pname, ptype))
    return {"name": name, "params": params, "ret": ret, "_why": why}


class Dart(Language):
    name = "dart"
    suffixes = (".dart",)
    needs = ("dart",)
    file = "unit.dart"
    # the generator's integers are 32-bit; the language's are 64-bit (see the wraparound tests)
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # nothing that reaches outside the function, depends on the moment or on chance, keeps state
    # between calls, or could stand in for a name the harness relies on, is run on generated inputs
    refuse = (
        r"^[ \t]*import\s+(?!['\"]dart:(?:math|collection)['\"])[^\n;]*",
        r"^[ \t]*(?:export|part)\s+[^\n;]*",
        r"\bdart:(?!math\b|collection\b|core\b)\w+",
        r"\bDateTime\b", r"\bRandom\b", r"\bStopwatch\b", r"\basync\b", r"\bawait\b", r"\bFuture\b", r"\bFutureOr\b",
        r"\bStream\b", r"\bsync\*", r"\bTimer\b", r"\bIsolate\b", r"\bZone\b", r"\bPlatform\b", r"\bProcess\b",
        r"\bFile\b", r"\bDirectory\b", r"\bSocket\b", r"\bHttpClient\b", r"\bstdin\b", r"\bstdout\b", r"\bstderr\b",
        r"\bexit\s*\(", r"\bexternal\b", r"\bnoSuchMethod\b", r"\bFunction\.apply\b", r"\bidentityHashCode\b",
        r"\bExpando\b", r"\bWeakReference\b", r"\bFinalizer\b", r"\.shuffle\s*\(",
        r"\b(?:String|bool|int)\.(?:fromEnvironment|hasEnvironment)\b", r"\bStackTrace\.current\b", r"@pragma\b",
        r"^[ \t]*//[ \t]*@dart[ \t]*=",
        r"^[ \t]*(?:(?:void|int|dynamic)[ \t]+)?main[ \t]*\([^\n]*",                                   # its own main
        # state at the top level: a variable that is not `const` and not `final` with a constant value
        r"^(?!(?:%s|final)\b)(?:late[ \t]+)?(?:var|%s)[ \t]+[A-Za-z_]\w*[ \t]*(?:;|=(?![=>]))" % (NOT_DECLARATIONS, TYPE),
        r"^(?:late[ \t]+)?final[ \t]+(?:%s[ \t]+)?[A-Za-z_]\w*[ \t]*(?:;|=(?![=>])(?![ \t]*%s[ \t]*;))" % (TYPE, CONSTANT),
        r"^late[ \t]+final\b[^\n;]*",
        r"\bap(?:[A-Z]\w*|_async)\b",
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        code = mask(text)
        out, shared = [], None

        def add(f, a, call):
            f["line"] = text.count("\n", 0, a) + 1
            f["call"] = call
            out.append(f)
        for a0, h, b, term in declarations(code, 0, len(code)):
            a = after_annotations(code, a0, h)
            head = code[a:h]
            if DIRECTIVE.match(head):
                continue
            cm = CLASSY.match(head)
            if cm:
                kind, owner = re.sub(r"\s+", " ", cm.group(1)), cm.group(2)
                if kind == "extension" and owner == "on":
                    owner = None
                if owner in RESERVED:
                    shared = shared or "a declaration of the name %s, which the test program relies on" % owner
                if term != "{" or kind == "typedef":
                    continue
                for c0, ch, cb, cterm in declarations(code, h + 1, b - 1):
                    c = after_annotations(code, c0, ch)
                    static = re.match(r"static\b", code[c:ch])
                    function = cterm in ("{", "=>") and ("(" in code[c:ch] or re.search(r"\bget\s+[\w$]+\s*$", code[c:ch]))
                    if function:
                        f = read_function(code, c, ch, owner)
                        if f is None:
                            continue
                        if not static or not owner:
                            f["_why"] = "this (a member of %s %s, not a function of the file or a static function)" % (
                                "an" if kind[0] in "e" else "a", kind)
                        add(f, c, "%s.%s" % (owner, f["name"]) if static and owner else f["name"])
                    elif static and cterm in ("=", ";") and not constant_variable(code, c, ch, cb, cterm):
                        shared = shared or STATE
                continue
            if term in ("{", "=>"):
                f = read_function(code, a, h)
                if f is not None:
                    add(f, a, f["name"])
                continue
            if term == ";" and "(" in head:
                continue                            # a function without a body
            if term in ("=", ";"):                  # a variable
                nm = re.search(r"([A-Za-z_$][\w$]*)\s*$", head)
                if nm and nm.group(1) in RESERVED:
                    shared = shared or "a declaration of the name %s, which the test program relies on" % nm.group(1)
                if not constant_variable(code, a, h, b, term):
                    shared = shared or STATE
        seen = {}
        for f in out:
            seen[f["name"]] = seen.get(f["name"], 0) + 1
        for f in out:
            why = f.pop("_why")
            if why is None or not why.startswith("this ("):
                why = shared or why
            why = why or ("a function whose name is declared more than once" if seen[f["name"]] > 1 else None)
            if why:                                 # refused by the core: no values can be made for it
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
            return 'apI("%d")' % v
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
        return "apRange(%s, %s, (dynamic %s) => %s, %s)" % (lo, hi, var, body, "true" if every else "false")

    def each(self, var, xs, body, every=True):
        return "apEach(%s, (dynamic %s) => %s, %s)" % (xs, var, body, "true" if every else "false")

    def call(self, f, args):
        if f == "abs" and len(args) == 1:
            return "apAbs(%s)" % args[0]
        if f in ("min", "max") and args:
            name = "apMin" if f == "min" else "apMax"
            if len(args) == 1:
                return "%sOf(%s)" % (name, args[0])
            acc = args[0]
            for a in args[1:]:
                acc = "%s(%s, %s)" % (name, acc, a)
            return acc
        if f in ("fdiv", "fmod", "tdiv", "rem") and len(args) == 2:
            return "ap%s(%s, %s)" % (f.capitalize(), args[0], args[1])
        raise Unreadable("%s with %d arguments" % (f, len(args)))

    def expr(self, n, params, bound=(), old=False):
        go = lambda x: self.expr(x, params, bound, old)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("forall", "exists") and n.args and isinstance(
                n.args[0], ast.Name) and not self.bindable(n.args[0].id, params):
            raise Unreadable("the name %s" % n.args[0].id)
        if isinstance(n, ast.GeneratorExp) or (isinstance(n, ast.Call) and n.args and isinstance(n.args[0], ast.GeneratorExp)):
            g = n if isinstance(n, ast.GeneratorExp) else n.args[0]
            for c in g.generators:
                if isinstance(c.target, ast.Name) and not self.bindable(c.target.id, params):
                    raise Unreadable("the name %s" % c.target.id)
        # exact arithmetic over BigInt: a clause is about integers, not about 64-bit words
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

    @staticmethod
    def bindable(name, params):
        """A quantified name must not hide a name the printed clause uses."""
        return bool(re.match(r"^[A-Za-z_]\w*$", name)) and not re.match(r"^(?:ap[A-Z_]|old_)", name) and name not in (
            "result", "true", "false", "null", "dynamic") and name not in params

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        trees = [parse_type(t) for _, t in fn["params"]]
        args = ["apA%d" % i for i in range(len(names))]
        ret = parse_type(fn.get("ret")) if fn.get("ret") else None
        if ret is None and any(re.search(r"\bresult\b", c) for c in ensures):
            raise Unreadable("the result type %s is not one the clauses can read" % (fn.get("ret") or "(not declared)"))
        sig = "".join(", %s %s" % (type_text(t), a) for a, t in zip(args, trees))
        checks = "".join(
            "  try {\n"
            "    if (%s) {\n"
            "      apHeld[%d]++;\n"
            "    } else if (apFail == null) {\n"
            "      apFail = apFailure(apI_, %d, apShow(apRaw));\n"
            "    }\n"
            "  } catch (apE) { }\n" % (c, j, j) for j, c in enumerate(ensures))
        code = mask(source)
        # the only names in scope of this forwarder are its own: no parameter can hide the function
        forward = "dynamic apCall(%s) => %s(%s);\n" % (sig[2:], fn["call"], ", ".join(args))
        if re.sub(r"\s+", "", fn.get("ret") or "") == "void":
            forward = "dynamic apCall(%s) { %s(%s); return null; }\n" % (sig[2:], fn["call"], ", ".join(args))
        one = (
            "void apOne(int apI_%s) {\n"
            "  if (apFail != null || apRan >= %d) return;\n"
            # the entry values: new unmodifiable lists, made before the call
            "%s"
            "  bool apPre = false;\n"
            "  {\n%s"
            "    try { apPre = (%s) as bool; } catch (apE) { apPre = false; }\n"
            "  }\n"
            "  if (!apPre) return;\n"
            "  dynamic apRaw;\n"
            "  try {\n"
            "    apRaw = apCall(%s);\n"
            "  } catch (apE, apS) {\n"
            # a failure the runtime raised is a failure of the function; anything else it threw
            # is its own decision: neither a failure nor a pass
            "    final String? apWhy = apRuntime(apE, apS);\n"
            "    if (apWhy != null) apFail = apFailure(apI_, -1, apWhy);\n"
            "    return;\n"
            "  }\n"
            "%s"
            "  dynamic result;\n"
            "  try { result = apView(apRaw); } catch (apE) { return; }\n"
            "%s"
            "  if (apFail == null) apRan++;\n"
            "}\n" % (sig, WANTED,
                     "".join("  final dynamic old_%s = apView(%s);\n" % (p, a) for p, a in zip(names, args)),
                     "".join("    final dynamic %s = old_%s;\n" % (p, p) for p in names),
                     " && ".join(requires) or "true", ", ".join(args),
                     "".join("  final dynamic %s = apView(%s);\n" % (p, a) for p, a in zip(names, args)), checks))
        chunks, calls = [], []
        for start in range(0, len(cases), CHUNK):
            body = "".join("  apOne(%d%s);\n" % (i, "".join(", " + value(v, t) for v, t in zip(cases[i], trees)))
                           for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("void apRun%d() {\n%s}\n" % (len(chunks), body))
            calls.append("    apRun%d();\n" % (len(chunks) - 1))
        main = (
            "void main() {\n"
            # what the function prints must not be read as the result line
            "  ap_async.runZoned(() {\n%s"
            "  }, zoneSpecification: ap_async.ZoneSpecification(print: (apS, apP, apZ, apL) { }));\n"
            "  print('{\"ran\": ' + apRan.toString() + ', \"failure\": ' + (apFail ?? 'null') + ', \"held\": [' + "
            "apHeld.join(', ') + ']}');\n"
            "}\n" % "".join(calls))
        # the harness's import goes where a directive may stand: after `library`, before the rest
        at = 0
        for a0, h, b, term in declarations(code, 0, len(code)):
            a = after_annotations(code, a0, h)
            if re.match(r"library\b", code[a:h]):
                at = b
            break
        return ("%s import 'dart:async' as ap_async; %s\n\n%s\nfinal List<int> apHeld = List<int>.filled(%d, 0);\n%s%s%s%s"
                % (source[:at], source[at:], PRELUDE, len(ensures), forward, one, "".join(chunks), main))

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        for d in ("home", "pub", "cache"):
            os.makedirs(os.path.join(real, d), exist_ok=True)
        # the VM compiles the one file as it starts; no package resolution, nothing downloaded
        return [([find_tool("dart") or "dart", "--suppress-analytics", "run", os.path.join(real, os.path.basename(path))], 30)]

    def environment(self, work):
        env = dict(os.environ)
        # nothing is reported, downloaded, or written outside the work folder
        real = os.path.realpath(work)
        home, cache = os.path.join(real, "home"), os.path.join(real, "cache")
        env.update({"HOME": home, "USERPROFILE": home, "APPDATA": home, "LOCALAPPDATA": home,
                    "PUB_CACHE": os.path.join(real, "pub"), "PUB_ENVIRONMENT": "anyproof", "DART_DISABLE_ANALYTICS": "1",
                    "FLUTTER_SUPPRESS_ANALYTICS": "true", "XDG_CONFIG_HOME": os.path.join(cache, "config"),
                    "XDG_CACHE_HOME": cache, "XDG_DATA_HOME": os.path.join(cache, "data")})
        for name in ("DART_VM_OPTIONS", "DART_FLAGS"):
            env.pop(name, None)
        return env


LANGUAGE = Dart()
