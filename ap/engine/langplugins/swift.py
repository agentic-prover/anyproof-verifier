"""Swift: a function is tested against its contract, never proved.

What is particular to Swift, and how it is handled here:

* Swift traps where other languages throw: integer overflow, an index out of range, division by
  zero and unwrapping nil stop the process and cannot be caught. The harness therefore writes a
  marker to file descriptor 3 before each phase of each case ("R" before the requires clauses are
  evaluated, "C" before the real function is called, "E" before the ensures clauses), and the run
  step is a shell line that reads the last marker when the program died of a signal:
    - died after "C": the real function trapped on that case. It is reported as a failure of the
      function on that input (clause -1).
    - died after "R" or "E": a clause trapped, not the function. Nothing is concluded: the shell
      line exits non-zero, which the core reports as "not tested".
  Markers and the final result go to descriptor 3, not standard output, so nothing the tested code
  prints can be mistaken for them.

* The compile is of two files. `command` splits the harness text into `source.swift` (the user's
  source, byte for byte) and `main.swift` (the harness). Imports are per file in Swift, so the
  harness can import the C library (for `write`, `alarm`, `exit`) without making it available to
  the tested source, which may not import anything. Top-level statements in the tested source
  are a compile error in a file that is not main.swift, so a file with its own top-level code
  ends as "not tested" and is never run.

* `Int` is 64 bits. Generated integers stay in the 32-bit range (`int_range`), so that a sum or
  product of two inputs cannot overflow by accident; a function that multiplies three or more
  large inputs can still trap, and that is then a real failure on inputs its requires allowed.

* Clauses: indexing, division and modulo are printed as helpers that throw when the value is
  not defined (index out of range, division by zero). A requires clause that throws excludes the
  case; an ensures clause that throws ends the run as "not tested" (it was neither true nor
  false). `s[i]` on a String is the i-th Character as a one-character String (`Array(s)[i]`);
  `len(s)` and `s.count` count Characters. Plain `+ - *` are Swift's own and trap on overflow:
  the markers turn that into "not tested".

* Refused (not run on generated inputs): every `import`; anything that reads the outside world
  or is not repeatable (random numbers, readLine, CommandLine, clocks, tasks, unsafe pointers,
  Foundation's file, process, network, date and thread types); `fatalError`, `precondition` and
  `assert` (a deliberate trap could not be told from an accidental one); `extension` and
  operator definitions (they could change the meaning of the printed clauses); top-level `var`
  (state kept between calls would make a failure depend on earlier cases); names starting with
  `ap_` (the harness's own). Generic, throwing, async, private and static functions, and
  parameters that are inout, variadic, defaulted or of any other type, are not supported.
"""
import ast
import os
import re
import struct

from .. import langtest
from ..langtest import Unreadable

SEPARATOR = "// ---- ap harness: everything below this line is generated (b7e1c5f02d) ----"
SECONDS = 20        # the harness stops itself after this long
RUNS = 200

# -Onone: fast to compile, and every overflow and bounds check stays on. The first error is what is
# reported (the last line of swiftc's output is a source excerpt).
BUILD = r"""
swiftc -Onone -suppress-warnings -module-name unit source.swift main.swift -o "$1" >ap_build 2>&1 && exit 0
(grep -m 1 "error:" ap_build || tail -n 1 ap_build) | cut -c1-140 >&2
exit 1
"""

RUN = r"""
"$1" 3>ap_marks >/dev/null 2>ap_err
rc=$?
last=$(tail -n 1 ap_marks 2>/dev/null)
case "$last" in
"D "*)
    if [ "$rc" -eq 0 ]; then printf '%s\n' "${last#D }"; exit 0; fi ;;
"C "*)
    case "$rc" in
    132|133|134|138|139)
        set -- $last
        why="the program trapped (overflow, index out of range or division by zero)"
        if grep -q "Index out of range" ap_err; then why="the program trapped: index out of range"
        elif grep -q "Division by zero" ap_err; then why="the program trapped: division by zero"
        elif grep -q "Unexpectedly found nil" ap_err; then why="the program trapped: nil was unwrapped"
        elif grep -q "Fatal error" ap_err; then why="the program trapped: a runtime check of the language failed"
        elif [ "$rc" -eq 138 ] || [ "$rc" -eq 139 ]; then why="the program crashed (stack exhausted by recursion, or an invalid memory access)"
        elif [ "$rc" -eq 132 ] || [ "$rc" -eq 133 ]; then why="the program trapped (integer overflow or another runtime check)"
        fi
        printf '{"ran": %d, "failure": {"case": %d, "clause": -1, "outcome": "%s"}}\n' "$3" "$2" "$why"
        exit 0 ;;
    esac ;;
esac
if [ "$rc" -eq 142 ]; then echo "the test program did not finish in SECONDS seconds" >&2; exit 1; fi
if [ "$rc" -eq 1 ] && grep -q "^ap: " ap_err; then grep "^ap: " ap_err | tail -n 1 | cut -c5- >&2; exit 1; fi
case "$last" in
"R "*) echo "a requires clause trapped while it was evaluated (overflow), so nothing is concluded" >&2 ;;
"E "*) echo "an ensures clause trapped while it was evaluated (overflow), so nothing is concluded" >&2 ;;
*) echo "the test program ended with status $rc and no result" >&2 ;;
esac
exit 1
""".replace("SECONDS", str(SECONDS))

PRELUDE = r"""
#if canImport(Darwin)
import Darwin
#elseif canImport(Glibc)
import Glibc
#elseif canImport(Musl)
import Musl
#endif

struct ApUndefined: Swift.Error {}

func ap_mark(_ s: Swift.String) {
    var t = s + "\n"
    t.withUTF8 { p in _ = write(3, p.baseAddress, p.count) }
}
// The generated cases arrive as text (numbers separated by spaces), not as array literals: a large
// nested array literal takes swiftc a minute to compile. Every column is decoded and then encoded
// again, and the run stops unless that gives back the same text, so the values the function is
// called with are exactly the ones that are reported.
struct ApTokens {
    var all: [Swift.Substring]
    var at = 0
    mutating func next() -> Swift.Int {
        at += 1
        return Swift.Int(all[at - 1])!
    }
}
protocol ApValue {
    static func apRead(_ t: inout ApTokens) -> Self
    func apWrite(_ o: inout [Swift.String])
}
extension Swift.Int: ApValue {
    static func apRead(_ t: inout ApTokens) -> Swift.Int { return t.next() }
    func apWrite(_ o: inout [Swift.String]) { o.append(Swift.String(self)) }
}
extension Swift.Bool: ApValue {
    static func apRead(_ t: inout ApTokens) -> Swift.Bool { return t.next() == 1 }
    func apWrite(_ o: inout [Swift.String]) { o.append(self ? "1" : "0") }
}
extension Swift.Double: ApValue {
    static func apRead(_ t: inout ApTokens) -> Swift.Double { return Swift.Double(bitPattern: Swift.UInt64(bitPattern: Swift.Int64(t.next()))) }
    func apWrite(_ o: inout [Swift.String]) { o.append(Swift.String(Swift.Int64(bitPattern: self.bitPattern))) }
}
extension Swift.String: ApValue {
    static func apRead(_ t: inout ApTokens) -> Swift.String {
        var s = Swift.String.UnicodeScalarView()
        for _ in 0..<t.next() { s.append(Swift.Unicode.Scalar(Swift.UInt32(t.next()))!) }
        return Swift.String(s)
    }
    func apWrite(_ o: inout [Swift.String]) {
        o.append(Swift.String(self.unicodeScalars.count))
        for u in self.unicodeScalars { o.append(Swift.String(u.value)) }
    }
}
extension Swift.Array: ApValue where Element: ApValue {
    static func apRead(_ t: inout ApTokens) -> [Element] {
        var a: [Element] = []
        for _ in 0..<t.next() { a.append(Element.apRead(&t)) }
        return a
    }
    func apWrite(_ o: inout [Swift.String]) {
        o.append(Swift.String(self.count))
        for x in self { x.apWrite(&o) }
    }
}
func ap_column<T: ApValue>(_ text: Swift.String, _ n: Swift.Int) -> [T] {
    var t = ApTokens(all: text.split(separator: " "))
    var a: [T] = []
    for _ in 0..<n { a.append(T.apRead(&t)) }
    var o: [Swift.String] = []
    for x in a { x.apWrite(&o) }
    if t.at != t.all.count || o.joined(separator: " ") != text {
        fputs("ap: the generated inputs were not read back exactly, so nothing was run\n", stderr)
        exit(1)
    }
    return a
}
func ap_at<T>(_ a: [T], _ i: Swift.Int) throws -> T {
    guard i >= 0 && i < a.count else { throw ApUndefined() }
    return a[i]
}
func ap_at(_ s: Swift.String, _ i: Swift.Int) throws -> Swift.String {
    let a = Swift.Array(s)
    guard i >= 0 && i < a.count else { throw ApUndefined() }
    return Swift.String(a[i])
}
func ap_all(_ lo: Swift.Int, _ hi: Swift.Int, _ f: (Swift.Int) throws -> Swift.Bool) rethrows -> Swift.Bool {
    var k = lo
    while k < hi { if !(try f(k)) { return false }; k += 1 }
    return true
}
func ap_any(_ lo: Swift.Int, _ hi: Swift.Int, _ f: (Swift.Int) throws -> Swift.Bool) rethrows -> Swift.Bool {
    var k = lo
    while k < hi { if try f(k) { return true }; k += 1 }
    return false
}
func ap_tdiv(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int {
    guard b != 0 else { throw ApUndefined() }
    let (q, o) = a.dividedReportingOverflow(by: b)
    guard !o else { throw ApUndefined() }
    return q
}
func ap_rem(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int {
    guard b != 0 else { throw ApUndefined() }
    let (r, o) = a.remainderReportingOverflow(dividingBy: b)
    return o ? 0 : r
}
func ap_fdiv(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int {
    let q = try ap_tdiv(a, b), r = try ap_rem(a, b)
    return (r != 0 && ((r < 0) != (b < 0))) ? q - 1 : q
}
func ap_fmod(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int {
    let r = try ap_rem(a, b)
    return (r != 0 && ((r < 0) != (b < 0))) ? r + b : r
}
func ap_abs(_ a: Swift.Int) throws -> Swift.Int {
    guard a != Swift.Int.min else { throw ApUndefined() }
    return a < 0 ? -a : a
}
func ap_abs(_ a: Swift.Double) -> Swift.Double { return a.magnitude }
func ap_min<T: Swift.Comparable>(_ a: T, _ b: T, _ rest: T...) -> T {
    var m = b < a ? b : a
    for x in rest where x < m { m = x }
    return m
}
func ap_max<T: Swift.Comparable>(_ a: T, _ b: T, _ rest: T...) -> T {
    var m = b > a ? b : a
    for x in rest where x > m { m = x }
    return m
}
func ap_min<T: Swift.Comparable>(_ a: [T]) throws -> T {
    guard var m = a.first else { throw ApUndefined() }
    for x in a where x < m { m = x }
    return m
}
func ap_max<T: Swift.Comparable>(_ a: [T]) throws -> T {
    guard var m = a.first else { throw ApUndefined() }
    for x in a where x > m { m = x }
    return m
}
func ap_json<T>(_ v: T) -> Swift.String {
    var o = "\""
    var n = 0
    for u in Swift.String(reflecting: v).unicodeScalars {
        n += 1
        if n > 300 { o += "..."; break }
        if u == "\"" { o += "\\\"" } else if u == "\\" { o += "\\\\" } else if u.value >= 0x20 && u.value < 0x7f {
            o.unicodeScalars.append(u)
        } else {
            var units: [Swift.UInt32] = [u.value]
            if u.value > 0xffff {
                let w = u.value - 0x10000
                units = [0xd800 + (w >> 10), 0xdc00 + (w & 0x3ff)]
            }
            for w in units {
                let h = Swift.String(w, radix: 16)
                o += "\\u" + Swift.String(repeating: "0", count: 4 - h.count) + h
            }
        }
    }
    return o + "\""
}
"""


def split_top(text, sep=","):
    """`text` cut at the separators that are not inside brackets."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in "([<":
            depth += 1
        elif c in ")]>" and not (c == ">" and text[i - 1:i] == "-"):
            depth -= 1
        elif c == sep and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return parts


class Swift(langtest.Language):
    name = "swift"
    suffixes = (".swift",)
    needs = ("swiftc",)
    file = "unit.swift"
    # Int is 64 bits; inputs are kept to 32 bits so that adding or multiplying two of them cannot trap
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    refuse = (
        r"^\s*(?:@\w+\s+)*import\b.*",                       # nothing is imported: the standard library only
        r"\bFileManager\b", r"\bProcess\b", r"\bProcessInfo\b", r"\bURLSession\b", r"\bDate\s*\(", r"(?i)random",
        r"\breadLine\b", r"\bDispatchQueue\b", r"\bThread\b", r"\bCommandLine\b", r"\bUnsafe\w*", r"\bunsafe\w+",
        r"\bTask\b", r"\bawait\b", r"\b\w*Clock\b", r"\bshuffled?\b", r"\bwithExtendedLifetime\b", r"\bManaged\w*",
        r"\b(?:fatalError|precondition|preconditionFailure|assert|assertionFailure)\s*\(",   # deliberate traps
        r"\bextension\b", r"\bfunc\s*[^\w\s`(]+", r"\b(?:prefix|infix|postfix)\s+operator\b",  # could change what a clause means
        r"\b(?:struct|class|enum|typealias|actor|protocol)\s+(?:Swift|Int|Bool|String|Double|Array)\b",
        r"^(?:(?:public|internal|private|fileprivate|nonisolated\(unsafe\)|@\w+)[ \t]+)*var\b",   # state between calls
        r"\bap_\w*", r"^print\s*\(", r"@main\b",
    )
    HEAD = re.compile(r"^((?:(?:public|internal|private|fileprivate|open|final|static|class|mutating|nonisolated|"
                      r"@\w+(?:\([^)\n]*\))?)[ \t]+)*)func[ \t]+([A-Za-z_]\w*)[ \t]*(?=[<(])", re.M)
    TAIL = re.compile(r"\s*(async\b)?\s*(throws\b(?:\s*\([^)]*\))?|rethrows\b)?\s*(?:->\s*(.+?))?\s*(where\b.*)?\s*", re.S)
    KINDS = {"Int": "int", "Bool": "bool", "String": "str", "Double": "float"}
    TYPES = {"int": "Swift.Int", "bool": "Swift.Bool", "str": "Swift.String", "float": "Swift.Double"}

    # --- reading the source ------------------------------------------------------------
    @staticmethod
    def closing(text, at):
        """The index of the bracket that closes the one at `at`, or -1."""
        pairs = {"(": ")", "<": ">"}
        opening, depth = text[at], 0
        for i in range(at, len(text)):
            c = text[i]
            if c == opening:
                depth += 1
            elif c == pairs[opening] and not (c == ">" and text[i - 1] == "-"):
                depth -= 1
                if depth == 0:
                    return i
            elif c in "{}" and opening == "<":
                return -1
        return -1

    def functions(self, text):
        """Top-level functions: `func` at the start of a line. `labels` holds, per parameter, the
        argument label a call must write (None for `_`); `unsupported` says why a function is not
        tested, and then every parameter type is None so that the core refuses it."""
        out = []
        for m in self.HEAD.finditer(text):
            why = None
            if re.search(r"\b(private|fileprivate|static|class|mutating)\b", m.group(1)):
                why = "the function is not visible to a test"
            at = m.end()
            if text[at] == "<":
                why = "a generic function"
                end = self.closing(text, at)
                if end < 0:
                    continue
                at = end + 1
                while text[at:at + 1] in (" ", "\t"):
                    at += 1
                if text[at:at + 1] != "(":
                    continue
            end = self.closing(text, at)
            brace = text.find("{", end) if end >= 0 else -1
            if end < 0 or brace < 0:
                continue
            tail = self.TAIL.fullmatch(text[end + 1:brace])
            if tail is None:
                continue                # not a function with a body here (a protocol requirement, say)
            if tail.group(1):
                why = why or "an async function"
            if tail.group(2):
                why = why or "a function that throws"
            if tail.group(4):
                why = why or "a generic function"
            params, labels = [], []
            for part in [p.strip() for p in split_top(text[at + 1:end]) if p.strip()]:
                left, colon, kind = part.partition(":")
                words = left.split()
                if not colon or len(words) not in (1, 2) or not all(re.fullmatch(r"[A-Za-z_]\w*", w) for w in words):
                    params.append((left.strip() or part, None))
                    labels.append(None)
                    continue
                params.append((words[-1], kind.strip()))
                labels.append(None if words[0] == "_" else words[0])
            if why:
                params = [(p, None) for p, _ in params] or [("(%s)" % why, None)]
            out.append({"name": m.group(2), "line": text.count("\n", 0, m.start()) + 1, "params": params,
                        "ret": (tail.group(3) or "").strip() or None, "labels": labels, "unsupported": why})
        return out

    def kind(self, t):
        t = t.strip()
        if t.startswith("Swift."):
            t = t[6:]
        if t in self.KINDS:
            return self.KINDS[t]
        m = re.match(r"^\[(.+)\]$", t, re.S) or re.match(r"^Array\s*<(.+)>$", t, re.S)
        if m and len(split_top(m.group(1), ":")) == 1 and len(split_top(m.group(1))) == 1:
            if m.group(1).count("[") != m.group(1).count("]"):
                return None
            inner = self.kind(m.group(1))
            return "list:" + inner if inner else None
        return None

    def swift_type(self, kind):
        return "[%s]" % self.swift_type(kind[5:]) if kind.startswith("list:") else self.TYPES[kind]

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        if kind == "str":
            out = []
            for c in v:
                if 0xD800 <= ord(c) <= 0xDFFF:
                    raise Unreadable("a string that is not valid Unicode")
                out.append("\\" + c if c in '\\"' else c if 0x20 <= ord(c) < 0x7f else "\\u{%x}" % ord(c))
            return '"%s"' % "".join(out)
        if kind == "float" and (v != v or v in (float("inf"), float("-inf"))):
            raise Unreadable("a number that is not finite")
        return langtest.Language.literal(self, v, kind)

    def length(self, x):
        return "%s.count" % x

    def index(self, x, i):
        # never Swift's own subscript: that traps out of range, and does not exist for String
        return "ap_at(%s, %s)" % (x, i)

    def forall(self, var, lo, hi, body, every=True):
        return "ap_%s(%s, %s, { %s in try (%s) })" % ("all" if every else "any", lo, hi, var, body)

    def each(self, var, xs, body, every=True):
        return "%s.%s{ %s in try (%s) })" % (xs, "allSatisfy(" if every else "contains(where: ", var, body)

    def call(self, f, args):
        if f == "abs" and len(args) == 1:
            return "ap_abs(%s)" % args[0]
        if f in ("min", "max") and args:
            return "ap_%s(%s)" % (f, ", ".join(args))
        if f in ("fdiv", "fmod", "tdiv", "rem") and len(args) == 2:
            return "ap_%s(%s, %s)" % (f, args[0], args[1])
        raise Unreadable("%s with %d arguments" % (f, len(args)))

    def expr(self, n, params, bound=(), old=False):
        if isinstance(n, ast.Attribute) and n.attr in ("count", "isEmpty"):       # Swift's own spelling
            return "%s.%s" % (self.expr(n.value, params, bound, old), n.attr)
        if isinstance(n, ast.Constant) and isinstance(n.value, str) and re.search(r" not | and | or |True|False|len\(|==>", n.value):
            # the core rewrites ! && || true false .length in the whole clause text, string literals
            # included, before it is parsed: a literal that shows one of the rewritten forms may not
            # be the text that was written, so it is not printed (a wrong literal gives a false failure)
            raise Unreadable("a string literal that may have been changed when the clause was read")
        return langtest.Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    def tokens(self, v, kind):
        """A generated value as the numbers that `ap_column` in the harness reads back."""
        if kind == "bool":
            return ["1" if v else "0"]
        if kind == "int":
            return [str(v)]
        if kind == "float":
            return [str(struct.unpack("<q", struct.pack("<d", v))[0])]
        if kind == "str":
            return [str(len(v))] + [str(ord(c)) for c in v]
        return [str(len(v))] + [t for x in v for t in self.tokens(x, kind[5:])]

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        labels = fn.get("labels") or [None] * len(params)
        columns = "".join("let ap_c%d: [%s] = ap_column(\"%s\", %d)\n" % (
            i, self.swift_type(k), " ".join(t for case in cases for t in self.tokens(case[i], k)), len(cases))
            for i, k in enumerate(kinds))
        take = "".join("        let %s = ap_c%d[ap_k]; let %s = %s\n" % (p, i, self.old_name(p), p) for i, p in enumerate(params))
        used = "".join("        _ = %s\n" % self.old_name(p) for p in params)
        args = ", ".join(p if l is None else "%s: %s" % (l, p) for p, l in zip(params, labels))
        checks = "".join(
            "            ap_j = %d\n"
            "            let ap_e%d: Swift.Bool = try (%s)\n"
            "            if !ap_e%d { ap_fail = \"{\\\"case\\\": \\(ap_k), \\\"clause\\\": %d, \\\"outcome\\\": \" + ap_json(result) + \"}\"; break }\n"
            % (j, j, c, j, j) for j, c in enumerate(ensures))
        main = """%s
%s
func ap_main() {
    _ = alarm(%d)
    var ap_ran = 0
    var ap_fail = "null"
    var ap_i = 0
    var ap_j = -1
    while ap_i < %d && ap_ran < %d {
        let ap_k = ap_i
        ap_i += 1
%s%s        ap_mark("R \\(ap_k) \\(ap_ran)")
        do {
            let ap_r: Swift.Bool = try (%s)
            if !ap_r { continue }
        } catch { continue }
        ap_ran += 1
        ap_mark("C \\(ap_k) \\(ap_ran)")
        let result = %s(%s)
        ap_mark("E \\(ap_k) \\(ap_ran)")
        do {
            _ = result
%s        } catch {
            // neither true nor false: nothing may be concluded, and it is not a failure of the function
            fputs("ap: ensures clause \\(ap_j + 1) was neither true nor false on a generated input (an index out of range or a division by zero in it)\\n", stderr)
            exit(1)
        }
    }
    ap_mark("D {\\"ran\\": \\(ap_ran), \\"failure\\": " + ap_fail + "}")
}
ap_main()
""" % (PRELUDE, columns, SECONDS, len(cases), RUNS, take, used, " && ".join(requires) or "true", fn["name"], args, checks)
        return "%s\n%s\n%s" % (source, SEPARATOR, main)

    def command(self, path, work):
        """Compile, then run under a shell line that turns a trap into a result (see the module text).

        The harness text is cut here into the two files that are compiled: the tested source alone
        in `source.swift`, so that the harness's import is not visible to it and its top-level
        statements are refused by the compiler, and the generated part in `main.swift`."""
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
        cut = text.rfind("\n" + SEPARATOR + "\n")       # the generated part never contains this line
        with open(os.path.join(work, "source.swift"), "w", encoding="utf-8") as fh:
            fh.write(text[:cut])
        with open(os.path.join(work, "main.swift"), "w", encoding="utf-8") as fh:
            fh.write(text[cut + len(SEPARATOR) + 2:])
        binary = os.path.join(work, "unit")
        return [(["/bin/sh", "-c", BUILD, "ap-build", binary], 240),
                (["/bin/sh", "-c", RUN, "ap-run", binary], SECONDS + 10)]

    def environment(self, work):
        env = dict(os.environ)
        env["SWIFT_DETERMINISTIC_HASHING"] = "1"        # Set and Dictionary order is the same on every run
        return env


LANGUAGE = Swift()
