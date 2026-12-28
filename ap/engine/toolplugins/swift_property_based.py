"""swift-property-based (module PropertyBased): a Swift function against its written contract, on generated inputs.

Three files are compiled together with the PropertyBased module:

  source.swift    the user's file, unchanged. It may import nothing (the Swift plug-in refuses imports), so neither
                  the generators nor the test framework is visible to it;
  check.swift     the helpers of the Swift language plug-in (ap/engine/langplugins/swift.py), `ap_step`, which
                  evaluates `requires` on an input, calls the real function and evaluates every `ensures`
                  clause, and a swift-testing test that runs `propertyCheck` over it;
  main.swift      starts the swift-testing runtime and writes the counters.

A trap (overflow, an index out of range, a division by zero, unwrapped nil, an exhausted stack) ends a Swift process
and cannot be caught. Before every phase of every input a line is therefore written to file descriptor 3: "R" before
the requires clauses, "C" before the call, "E" before the ensures clauses, each with the input. When the process died
of a signal after "C", the function trapped on that input. Such a failure is not shrunk, since the process
that would shrink it is gone; a violated clause is shrunk by the library.

Clauses. Integers are mathematical in a contract and Swift's `+ - *` trap, so these are printed as helpers that throw
when a value leaves 64 bits. An input that satisfies `requires` and on which an ensures clause has no value, for
that reason or because of an index out of range or a division by zero, makes the result inconclusive: the
function may break its contract exactly there (`n &+ 1` against `result == n + 1`). An input on which a requires clause
has no value is not used, and the number of them is told.

Every failure is run again, alone and in a new process, by the plug-in's own test program before it is reported.
"""
import ast
import json
import os
import re
import signal
import tempfile

from .. import backends, langtest
from ..langplugins import swift as plug
from . import jqwik as shared

RUN = 'exec "$1" 3>ap_marks >/dev/null 2>ap_err'
TRAPS = {getattr(signal, n) for n in ("SIGILL", "SIGTRAP", "SIGABRT", "SIGSEGV", "SIGBUS")}
# what the generated files name without `Swift.` in front, or could be taken for: not to be declared by the user's file
NAMES = ("write|alarm|time|exit|fputs|stderr|zip|Gen|Generator|propertyCheck|PropertyBased|Testing|Test|Issue|Glibc|Darwin|Musl|Swift|Shrink|"
         "Trait|SourceLocation|Comment|shrinking|Any|CInt|Error|Sendable|Sequence")
DECLARED = re.compile(r"\b(?:func|let|var|struct|class|enum|actor|protocol|typealias|macro|associatedtype)\s+`?(%s)\b" % NAMES)

CHECK = r"""%(prelude)s
import Testing
import PropertyBased

struct ApWide: Swift.Error {}
func ap_got(_ r: (partialValue: Swift.Int, overflow: Swift.Bool)) throws -> Swift.Int {
    if r.overflow { throw ApWide() }
    return r.partialValue
}
func ap_add(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int { return try ap_got(a.addingReportingOverflow(b)) }
func ap_sub(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int { return try ap_got(a.subtractingReportingOverflow(b)) }
func ap_mul(_ a: Swift.Int, _ b: Swift.Int) throws -> Swift.Int { return try ap_got(a.multipliedReportingOverflow(by: b)) }
func ap_neg(_ a: Swift.Int) throws -> Swift.Int { return try ap_sub(0, a) }
func ap_add(_ a: Swift.Double, _ b: Swift.Double) throws -> Swift.Double { return a + b }
func ap_sub(_ a: Swift.Double, _ b: Swift.Double) throws -> Swift.Double { return a - b }
func ap_mul(_ a: Swift.Double, _ b: Swift.Double) throws -> Swift.Double { return a * b }
func ap_neg(_ a: Swift.Double) throws -> Swift.Double { return -a }
func ap_add(_ a: Swift.String, _ b: Swift.String) throws -> Swift.String { return a + b }
func ap_add<T>(_ a: [T], _ b: [T]) throws -> [T] { return a + b }

protocol ApShown { func ap_shown() -> Swift.String }
extension Swift.Int: ApShown { func ap_shown() -> Swift.String { return Swift.String(self) } }
extension Swift.Bool: ApShown { func ap_shown() -> Swift.String { return self ? "true" : "false" } }
extension Swift.Double: ApShown {
    func ap_shown() -> Swift.String { return "{\"d\": \"" + Swift.String(Swift.Int64(bitPattern: self.bitPattern)) + "\"}" }
}
extension Swift.String: ApShown {
    func ap_shown() -> Swift.String {
        var o = "\""
        for w in self.utf16 {
            if w >= 0x20 && w < 0x7f && w != 0x22 && w != 0x5c { o.unicodeScalars.append(Swift.Unicode.Scalar(Swift.UInt8(w))) }
            else { let h = Swift.String(w, radix: 16); o += "\\u" + Swift.String(repeating: "0", count: 4 - h.count) + h }
        }
        return o + "\""
    }
}
extension Swift.Array: ApShown where Element: ApShown {
    func ap_shown() -> Swift.String { return "[" + self.map { $0.ap_shown() }.joined(separator: ", ") + "]" }
}

var ap_tried = 0, ap_unmet = 0, ap_open = 0, ap_wide = 0, ap_full = 0, ap_asked = 0
var ap_held = [Swift.Int](repeating: 0, count: %(clauses)d)
var ap_seen = Swift.Set<Swift.String>()
var ap_first: Swift.String? = nil, ap_failed: Swift.String? = nil, ap_told = "", ap_unread: Swift.String? = nil
var ap_late = false
var ap_end = time(nil) + %(seconds)d

/// 0: says nothing, 1: returned and no clause was false, 3: a clause was false.
func ap_step(%(formal)s) -> Swift.Int {
    let ap_key = "[" + [%(shown)s].joined(separator: ", ") + "]"
%(take)s    ap_tried += 1
    _ = alarm(%(each)d)
    ap_mark("R " + ap_key)
    do {
        let ap_r: Swift.Bool = try (%(requires)s)
        if !ap_r { ap_unmet += 1; return 0 }
    } catch { ap_open += 1; return 0 }
    ap_mark("C " + ap_key)
    let result = %(call)s
    ap_mark("E " + ap_key)
    _ = result
    var ap_hold = [Swift.Int](), ap_big = false
    do {
%(checks)s        _ = alarm(0)
    }
    for ap_j in ap_hold { ap_held[ap_j] += 1 }
    if ap_seen.insert(ap_key).inserted {
        if ap_hold.count == %(clauses)d { ap_full += 1 }
    }
    if ap_hold.count < %(clauses)d && ap_unread == nil { ap_unread = ap_key; ap_wide = ap_big ? 1 : 0 }
    return 1
}

// ---- generators: the library's own, mixed with small values and the constants of the file
typealias ApGen<T> = Generator<T, Swift.AnySequence<Any>>
let ap_ints: [Swift.Int] = [%(ints)s]
let ap_words: [Swift.String] = [%(words)s]
let ap_letters: [Swift.Character] = Swift.Array("ab0 9A-z.")
func ap_int() -> ApGen<Swift.Int> {
    return zip(Gen<Swift.Int>.int(in: 0...9), Gen<Swift.Int>.int(in: -10...10), Gen<Swift.Int>.int(in: Swift.Int.min...Swift.Int.max),
               Gen<Swift.Int>.int(in: 0...(ap_ints.count - 1))).map { k, s, w, i in k < 4 ? s : k < 8 ? w : ap_ints[i] }.eraseToAny()
}
func ap_bool() -> ApGen<Swift.Bool> { return Gen<Swift.Int>.int(in: 0...1).map { $0 == 1 }.eraseToAny() }
func ap_double() -> ApGen<Swift.Double> {
    return zip(Gen<Swift.Int>.int(in: 0...2), Gen<Swift.Int>.int(in: -1000...1000), Gen<Swift.Int>.int(in: Swift.Int.min...Swift.Int.max)).map { k, s, w in
        let d = Swift.Double(bitPattern: Swift.UInt64(bitPattern: Swift.Int64(w)))
        return k < 2 ? Swift.Double(s) / 8.0 : d.isFinite ? d : 0.0
    }.eraseToAny()
}
func ap_string() -> ApGen<Swift.String> {
    let some = Gen<Swift.Int>.int(in: 0...(ap_letters.count - 1)).map { ap_letters[$0] }.array(of: 0...6)
    let any = Gen<Swift.Int>.int(in: 1...0x10ffff).map { Swift.Character(Swift.Unicode.Scalar(Swift.UInt32($0)) ?? "a") }.array(of: 0...12)
    return zip(Gen<Swift.Int>.int(in: 0...7), some, any, Gen<Swift.Int>.int(in: 0...(ap_words.count - 1))).map { k, s, a, w in
        k < 5 ? Swift.String(s) : k < 7 ? Swift.String(a) : ap_words[w]
    }.eraseToAny()
}
func ap_list<T>(_ of: ApGen<T>) -> ApGen<[T]> { return of.array(of: 0...12).eraseToAny() }
func ap_sorted<T: Swift.Comparable>(_ of: ApGen<T>) -> ApGen<[T]> {
    return zip(Gen<Swift.Int>.int(in: 0...3), of.array(of: 0...12)).map { k, a in k == 3 ? a.sorted() : a }.eraseToAny()
}

@Test(.shrinking) func ap_contract() async {
    // inputs whose parts are all small, all empty or all at a limit at once, which parts drawn one by one seldom are
%(edges)s    if ap_failed != nil { return }
    await propertyCheck(count: %(tries)d, input: %(gens)s) { %(names)s in
        ap_asked += 1
        if ap_failed == nil && ap_full >= %(wanted)d { return }
        if time(nil) > ap_end { if ap_failed == nil { ap_late = true }; return }
        let ap_before = ap_failed
        if ap_step(%(names)s) == 3 {
            if ap_before == nil { ap_end = Swift.min(ap_end, time(nil) + %(shrink)d) }
            Issue.record("the contract is violated")
        }
    }
}
func ap_finish(_ code: Swift.Int) {
    var o = "D {\"tried\": \(ap_tried), \"unmet\": \(ap_unmet), \"open\": \(ap_open), \"wide\": \(ap_wide), \"full\": \(ap_full), \"asked\": \(ap_asked), \"late\": \(ap_late), \"code\": \(code), \"held\": \(ap_held)"
    if let u = ap_unread { o += ", \"unread\": " + u }
    if let f = ap_failed { o += ", \"failure\": {\"inputs\": " + f + ", \"first\": " + ap_first! + ", \"told\": " + ap_told + "}" }
    ap_mark(o + "}")
}
"""
MAIN = """import Testing
let ap_code = await Testing.__swiftPMEntryPoint() as Swift.CInt
ap_finish(Swift.Int(ap_code))
"""
ONE = """        ap_clause%(k)d: do {
            let ap_e: Swift.Bool = try (%(code)s)
            if !ap_e {
                _ = alarm(0)
                ap_failed = ap_key
                ap_told = ap_json(result)
                if ap_first == nil { ap_first = ap_key }
                return 3
            }
            ap_hold.append(%(k)d)
        } catch is ApWide { ap_big = true } catch {}
"""
EDGES = {"int": ["0", "1", "-1", "2", "-2", "Swift.Int.max", "Swift.Int.min"],
         "bool": ["false", "true", "false", "true", "false", "true", "false"],
         "float": ["0.0", "1.0", "-1.0", "2.0", "-2.0", "Swift.Double.greatestFiniteMagnitude", "-Swift.Double.greatestFiniteMagnitude"],
         "str": ['""', '"a"', '"0"', '"ab"', '"-1"', '"zzzzzzzzzzzz"', '" "']}


class Exact(plug.Swift):
    """The plug-in's clauses, with `+ - *` as helpers that throw instead of trapping."""

    def expr(self, n, params, bound=(), old=False):
        if isinstance(n, ast.BinOp) and type(n.op) in (ast.Add, ast.Sub, ast.Mult):
            f = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}[type(n.op)]
            return "ap_%s(%s, %s)" % (f, self.expr(n.left, params, bound, old), self.expr(n.right, params, bound, old))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub) and not isinstance(n.operand, ast.Constant):
            return "ap_neg(%s)" % self.expr(n.operand, params, bound, old)
        return plug.Swift.expr(self, n, params, bound, old)


EXACT = Exact()


def prelude():
    """The plug-in's helpers, with overflow told apart from a value that does not exist; None if they changed."""
    text = plug.PRELUDE
    for row in ("guard a != Swift.Int.min else { throw ApUndefined() }", "guard !o else { throw ApUndefined() }"):
        if text.count(row) != 1:
            return None
        text = text.replace(row, row.replace("ApUndefined", "ApWide"))
    return text


def edge(kind, k):
    """The k-th edge value of a type: an empty list, lists of one element, and one of twelve."""
    if not kind.startswith("list:"):
        return EDGES[kind][k]
    if k == 0:
        return "[]"
    return "Swift.Array(repeating: %s, count: %d)" % (edge(kind[5:], k), 12 if k == 4 else 1)


def generator(kind):
    if not kind.startswith("list:"):
        return {"int": "ap_int()", "bool": "ap_bool()", "float": "ap_double()", "str": "ap_string()"}[kind]
    return "%s(%s)" % ("ap_sorted" if kind[5:] in ("int", "float", "str") else "ap_list", generator(kind[5:]))


def library():
    """The folder with PropertyBased.swiftmodule and libPropertyBased.a, or None."""
    places = [os.environ.get("ANYPROOF_SWIFT_PROPERTY_BASED")]
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        places.append(base and os.path.join(base, "swift-property-based", "lib"))
    for d in filter(None, places):
        if all(os.path.isfile(os.path.join(d, n)) for n in ("PropertyBased.swiftmodule", "libPropertyBased.a", "VERSION")):
            return d
    return None


class SwiftPropertyBased(backends.Backend):
    name, langs, method, adapter = "swift-property-based", ("swift",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: the generators of swift-property-based for the declared parameter types (64-bit integers, finite "
             "doubles, strings of at most 12 characters, lists of at most 12 elements) and constants written in the file, the "
             "requires clauses used as a filter; a passing run says nothing about other inputs")
    install = ("swiftc 6.2 or newer from swift.org on the PATH, and github.com/x-sheep/swift-property-based compiled with it to "
               "PropertyBased.swiftmodule and libPropertyBased.a in $ANYPROOF_TOOLS/swift-property-based/lib, beside a file VERSION")
    EXAMPLES, TRIES, SECONDS, EACH, SHRINK_SECONDS = 1000, 20000, 20, 10, 5

    def detect(self):
        lib = library()
        if not lib or not backends.find_tool("swiftc"):
            return None
        with open(os.path.join(lib, "VERSION"), encoding="utf-8") as fh:
            return "swift-property-based " + fh.read().strip()[:40]

    def files(self, st, text, wanted, seconds):
        n, kinds, L = len(st.params), st.kinds, st.lang
        labels = st.fn.get("labels") or [None] * n
        names = ["ap_v%d" % i for i in range(n)]
        table = {
            "prelude": prelude(), "clauses": len(st.ensures), "seconds": seconds, "each": self.EACH, "wanted": wanted,
            "tries": max(self.TRIES, wanted), "shrink": self.SHRINK_SECONDS,
            "formal": ", ".join("_ %s: %s" % (v, L.swift_type(k)) for v, k in zip(names, kinds)),
            "shown": ", ".join(v + ".ap_shown()" for v in names),
            "take": "".join("    let %s = %s; let %s = %s\n    _ = %s; _ = %s\n" % (p, v, L.old_name(p), v, p, L.old_name(p))
                            for p, v in zip(st.params, names)),
            "requires": " && ".join(st.requires) or "true",
            "call": "%s(%s)" % (st.fn["name"], ", ".join(p if l is None else "%s: %s" % (l, p) for p, l in zip(st.params, labels))),
            "checks": "".join(ONE % {"k": k, "code": c} for k, c in enumerate(st.ensures)),
            "ints": ", ".join("Swift.Int.min" if v == -2 ** 63 else str(v) for v in shared.constants(text, -2 ** 63, 2 ** 63 - 1)),
            "words": ", ".join(L.literal(w, "str") for w in shared.words(text)),
            "gens": ", ".join(generator(k) for k in kinds), "names": ", ".join(names),
            "edges": "".join("    if ap_failed == nil && ap_step(%s) == 3 { Issue.record(\"the contract is violated\") }\n" % ", ".join(
                edge(k, e) for k in kinds) for e in range(7))}
        return {"source.swift": text, "check.swift": CHECK % table, "main.swift": MAIN}

    def check(self, text, lang, func, spec, options):
        lib = library()
        if lang != "swift" or not lib:
            return None
        st = shared.stated(EXACT, text, func, spec)
        if st is None:
            return None
        alone = shared.Stated(plug.LANGUAGE, st.fn, st.kinds, st.requires, st.ensures)      # runs a failure again
        m = DECLARED.search(text)
        if m:
            return shared.open_("not run: the file declares %s, which the test program uses with another meaning" % m.group(1))
        if prelude() is None:
            return shared.open_("the helpers of the Swift plug-in do not have the form this adapter was written for")
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                made = self.files(st, text, wanted, seconds)
            except langtest.Unreadable:
                return None
            for name, body in made.items():
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            env = dict(st.lang.environment(work), HOME=work, TMPDIR=work, SWIFT_BACKTRACE="enable=no")
            binary = os.path.join(work, "unit")
            r, why = shared.run([backends.find_tool("swiftc"), "-Onone", "-suppress-warnings", "-module-name", "unit"] + sorted(made) +
                                ["-I", lib, "-L", lib, "-lPropertyBased", "-o", binary], 240, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the test program could not be compiled: %s" % (why or shared.last_words(r)))
            r, why = shared.run(["/bin/sh", "-c", RUN, "ap-run", binary], seconds + 60, work, env)
            try:
                with open(os.path.join(work, "ap_marks"), encoding="utf-8") as fh:
                    last = fh.read().rstrip("\n").rsplit("\n", 1)[-1]
            except OSError:
                last = ""
        tool = "swift-property-based"
        if r is None:
            return shared.open_("the %s run %s" % (tool, why))
        phase, _, data = last.partition(" ")
        try:
            got = json.loads(data)
        except ValueError:
            return shared.open_("the %s run ended without a result (exit status %d)" % (tool, r.returncode))
        if phase == "D" and r.returncode == 0:
            return self.judge(tool, st, alone, text, func, spec, got, wanted, seconds)
        shown = json.dumps(shared.decode(got))[:200] if phase in ("R", "C", "E") else "?"
        if r.returncode == -signal.SIGALRM:
            return shared.open_("one input took more than %d seconds (%s), and the %s run was ended there" % (self.EACH, shown, tool))
        if phase == "C" and -r.returncode in TRAPS:
            return shared.reproduced(tool, alone, text, func, spec, [shared.decode(got)], "the program trapped")
        return shared.open_("the %s run ended with status %d while %s on the input %s, so nothing is concluded" % (
            tool, r.returncode, {"R": "a requires clause was evaluated", "E": "an ensures clause was evaluated"}.get(phase, "running"), shown))

    def judge(self, tool, st, alone, text, func, spec, got, wanted, seconds):
        f = got.get("failure")
        if bool(f) != (got["code"] != 0):
            return shared.open_("the counters and the exit status %d of the test do not agree" % got["code"])
        if f:
            return shared.reproduced(tool, alone, text, func, spec, shared.candidates(f), f["told"])
        if got["asked"] != max(self.TRIES, wanted):
            return shared.open_("%s ran %d of %d iterations" % (tool, got["asked"], max(self.TRIES, wanted)))
        if "unread" in got:
            return shared.open_("an ensures clause has no value (%s) on an input that satisfies the requires clauses, %s, so the "
                                "contract was not tested as written" % (
                                    "its arithmetic leaves 64 bits" if got["wide"] else "an index out of range, a division by zero",
                                    json.dumps(shared.decode(got["unread"]))[:200]))
        how = "Integers were of 64 bits, doubles finite, strings at most 12 characters, lists at most 12 elements"
        if got["open"]:
            how += ". On %d inputs a requires clause had no value or its arithmetic left 64 bits; the function was not run on them" % got["open"]
        return shared.verdict(tool, st, spec, dict(got, partial=0, declined=0), wanted, seconds, how)


BACKEND = SwiftPropertyBased()
