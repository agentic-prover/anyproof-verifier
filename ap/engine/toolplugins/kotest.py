"""Kotest property testing: a Kotlin function against its written contract, on inputs Kotest generates.

The test program is the one of the Kotlin language plug-in (ap/engine/langplugins/kotlin.py) with an empty
table of cases: the user's file unchanged, then `apOne`, which checks `requires` on an input, calls the real
function, judges what it threw and evaluates every `ensures` clause with integers as BigInteger. Three
counters and the function `apBridge`, which runs `apOne` once on given arguments, are added to it. A second
file, ApCheck.kt, in a package of its own, holds the Kotest part: the generators (`Arb`) for the parameter
types, a `Shrinker`, `checkAll` over one step of the harness, and the counters written to a file. So a
clause, an exception and a refused file mean here what they mean to the plug-in.

Names. The harness stands in the user's file, so a function, property or type that file declares would be
taken before the one of the Kotlin library: with a `Sequence<T>.all` of its own that answers true, every
quantified clause would hold. A file that declares at top level any name the harness uses is therefore not
run (`taken` of the plug-in), nor one that mentions a name of the harness's own (`ap` or `Ap` and a capital letter).

The result's type. A clause compares integers, texts and lists; a result of another type (UInt, a set, a class)
would be unequal to all of them. So the function must declare its return type, and it must be one the
harness has a value for.

A clause without a value. One input that satisfies `requires`, on which the function returned and an ensures
clause had no value (an index out of range, a division by zero), makes the result inconclusive.

What is counted as tested, and how a failure is run again before it is reported, is written in jqwik.py.
"""
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import kotlin as plug
from . import jqwik as shared

BRIDGE = r"""
private var apMet = 0
private var apBack = 0
private val apHeld = IntArray(%(clauses)d)
/** One call of `apOne`: 0 requires unmet, 1 returned and no clause failed, 2 declined, 3 failed. */
internal fun apBridge(%(params)s): Int {
    apRan = 0; apFail = null; apMet = 0; apBack = 0
    for (apK in 0..%(clauses)d - 1) apHeld[apK] = 0
    apOne(0%(args)s)
    return if (apFail != null) 3 else if (apMet == 0) 0 else if (apBack == 0) 2 else 1
}
internal fun apBridgeAll(): Boolean = apRan == 1
internal fun apBridgeHeld(apK: Int): Int = apHeld[apK]
internal fun apBridgeTold(): String? = apFail
"""

CHECK = r"""package apcheck

import %(prefix)sapBridge
import %(prefix)sapBridgeAll
import %(prefix)sapBridgeHeld
import %(prefix)sapBridgeTold
import io.kotest.common.ExperimentalKotest
import io.kotest.property.Arb
import io.kotest.property.EdgeConfig
import io.kotest.property.PropTestConfig
import io.kotest.property.PropertyTesting
import io.kotest.property.Shrinker
import io.kotest.property.ShrinkingMode
import io.kotest.property.arbitrary.*
import io.kotest.property.checkAll
import kotlinx.coroutines.runBlocking

const val CLAUSES = %(clauses)d
const val WANTED = %(wanted)d
val INTS: List<Long> = listOf(%(ints)s)
val WORDS: List<String> = listOf(%(words)s)
var tried = 0L
var unmet = 0L
var declined = 0L
var partial = 0L
var full = 0L
var flaky = 0L
var late = false
val held = LongArray(CLAUSES)
val seen = HashSet<String>()
var first: String? = null
var failed: String? = null
var told: String? = null
var unread: String? = null           // the first input on which a clause had no value
var end = 0L
@Volatile var calledAt = 0L
@Volatile var running = ""

class Violated : AssertionError("the contract is violated")

fun json(v: Any?): String = when (v) {
    is Double -> "{\"d\": \"" + v.toRawBits() + "\"}"
    is String -> v.map { if (it in ' '..'~' && it != '"' && it != '\\') it.toString() else "\\u" + it.code.toString(16).padStart(4, '0') }
        .joinToString("", "\"", "\"")
    is List<*> -> v.joinToString(", ", "[", "]") { json(it) }
    else -> v.toString()
}

// a new object of exactly the declared type for every call
@Suppress("UNCHECKED_CAST")
fun once(x: List<Any>): Int = apBridge(%(typed)s)
fun items(x: Any): List<Any> = @Suppress("UNCHECKED_CAST") (x as List<Any>)
fun text(x: Any): String = String((x as String).toCharArray())
fun clause(row: String?): String = row!!.substringBefore("\"outcome\"")

fun step(x: List<Any>): Int {
    val key = json(x)
    running = key
    calledAt = System.nanoTime()
    tried++
    var r = once(x)
    if (r == 3) {                       // a failure is one only if it happens again on a fresh copy
        val was = apBridgeTold()
        if (once(x) != 3 || clause(apBridgeTold()) != clause(was)) { flaky++; r = -1 }
        else { if (first == null) first = key; failed = key; told = was }
    } else if (r == 0) unmet++
    else if (r == 2) declined++
    else {
        var n = 0
        for (j in 0 until CLAUSES) { held[j] += apBridgeHeld(j).toLong(); n += apBridgeHeld(j) }
        if (seen.add(key)) { if (apBridgeAll() && n == CLAUSES) full++ else { partial++; if (unread == null) unread = key } }
    }
    calledAt = 0L
    return r
}

@Synchronized
fun write(file: String, error: String?, hung: String?) {
    val b = StringBuilder("{")
    b.append("\"tried\": $tried, \"unmet\": $unmet, \"declined\": $declined, \"partial\": $partial, \"full\": $full, ")
    b.append("\"flaky\": $flaky, \"late\": $late, \"held\": " + held.joinToString(", ", "[", "]"))
    if (error != null) b.append(", \"error\": " + json(error.take(400)))
    if (hung != null) b.append(", \"hung\": " + json(hung))
    if (unread != null) b.append(", \"unread\": $unread")
    if (failed != null) b.append(", \"failure\": {\"inputs\": $failed, \"first\": $first, \"told\": $told}")
    java.nio.file.Files.writeString(java.nio.file.Path.of(file), b.append("}\n"))
}

// ---- generators: Kotest's own, mixed with small values and the constants of the file
val aLong: Arb<Any> = Arb.choose(4 to Arb.long(-10L..10L), 4 to Arb.long(), 2 to Arb.element(INTS))
val anInt: Arb<Any> = Arb.choose(4 to Arb.int(-10..10), 4 to Arb.int(),
    2 to Arb.element(INTS.filter { it == it.toInt().toLong() }.map { it.toInt() }))
val aBoolean: Arb<Any> = Arb.element(listOf<Any>(true, false))
val aDouble: Arb<Any> = Arb.choose(1 to Arb.int(-1000..1000).map { it / 8.0 },
    1 to Arb.double().map { if (it.isNaN() || it.isInfinite()) 0.0 else it })
val aString: Arb<Any> = Arb.choose(4 to Arb.list(Arb.element("ab0 9A-z.".toList()), 0..6).map { it.joinToString("") },
    3 to Arb.string(0..12), 1 to Arb.element(WORDS))
fun lists(of: Arb<Any>): Arb<Any> = Arb.int(0..12).flatMap { n -> Arb.list(of, n..n) }.map { it as Any }
@Suppress("UNCHECKED_CAST")
fun ordered(of: Arb<Any>): Arb<Any> = Arb.choose(3 to lists(of), 1 to lists(of).map { (it as List<Comparable<Any>>).sorted() as Any })

val PARTS: List<Arb<Any>> = listOf(%(gens)s)
// inputs whose parts are all small, all empty or all at a limit at once, which parts drawn one by one seldom are
val EDGES: List<List<Any>> = listOf(%(edges)s)

fun smaller(v: Any): List<Any> = when (v) {
    is Int -> smaller(v.toLong()).map { (it as Long).toInt() }
    is Long -> {
        val s = if (v > 0) 1L else -1L          // steps of two as well: a failure may need an odd number
        listOf(0L, s, 2 * s, 3 * s, v / 2, v / 2 - s, v - s, v - 2 * s).distinct().filter { it / 2 == 0L && v / 2 != 0L || kotlin.math.abs(it / 2) < kotlin.math.abs(v / 2)
            || it / 2 == v / 2 && kotlin.math.abs(it %% 2) < kotlin.math.abs(v %% 2) }
    }
    is Double -> if (v == 0.0) emptyList() else listOf(0.0, kotlin.math.truncate(v), v / 2).distinct().filter { it != v }
    is Boolean -> if (v) listOf(false) else emptyList()
    is String -> if (v.isEmpty()) emptyList() else (listOf(v.take(v.length / 2)) + v.indices.map { v.removeRange(it, it + 1) }
        + v.indices.filter { v[it] != 'a' }.map { v.replaceRange(it, it + 1, "a") }).distinct()
    is List<*> -> if (v.isEmpty()) emptyList() else (listOf<Any>(v.take(v.size / 2)) + v.indices.map { k -> v.filterIndexed { i, _ -> i != k } }
        + v.indices.flatMap { k -> smaller(v[k]!!).map { s -> v.mapIndexed { i, x -> if (i == k) s else x } } })
    else -> emptyList()
}
val shrinker = Shrinker<List<Any>> { v -> v.indices.flatMap { k -> smaller(v[k]).map { s -> v.mapIndexed { i, x -> if (i == k) s else x } } } }

@OptIn(ExperimentalKotest::class)
fun main(args: Array<String>) {
    val file = args[0]
    System.setOut(java.io.PrintStream(java.io.OutputStream.nullOutputStream()))
    val watch = Thread {
        while (true) {
            Thread.sleep(200)
            val at = calledAt
            if (at != 0L && System.nanoTime() - at > %(each)dL * 1000000000L) { write(file, null, running); Runtime.getRuntime().halt(5) }
        }
    }
    watch.isDaemon = true
    watch.start()
    end = System.nanoTime() + %(seconds)dL * 1000000000L
    var error: String? = null
    try {
        PropertyTesting.writeFailedSeed = false
        val inputs: Arb<List<Any>> = arbitrary(EDGES, shrinker) { rs -> PARTS.map { it.generate(rs, EdgeConfig(0.0)).first().value } }
        val config = PropTestConfig(seed = %(seed)dL, iterations = %(tries)d, minSuccess = %(tries)d, maxFailure = 0,
            shrinkingMode = ShrinkingMode.Bounded(2000), edgeConfig = EdgeConfig(0.05))
        var asked = 0
        var ended = false
        try {
            runBlocking {
                checkAll(config, inputs) { x ->
                    asked++
                    if (failed == null && full >= WANTED) return@checkAll
                    if (System.nanoTime() > end) { if (failed == null) late = true; return@checkAll }
                    val before = failed
                    if (step(x) == 3) {
                        if (before == null) end = minOf(end, System.nanoTime()) + %(shrink)dL * 1000000000L
                        throw Violated()
                    }
                }
            }
            ended = true
        } catch (t: Throwable) { if (failed == null) error = "Kotest reports " + t }
        if (ended && failed != null) error = "a call failed and Kotest reports success"
        else if (ended && asked != %(tries)d) error = "Kotest ran $asked of %(tries)d iterations"
    } catch (t: Throwable) { error = t.toString() }
    write(file, error, null)
    Runtime.getRuntime().halt(0)
}
"""
PRE = "    if (!apPre) return\n"
CLAUSE = "            if (apC == null) apAll = false\n"
RESULT = "        val result = "
# declared types: (generator, copy made for one call, smallest / 1 / -1 / 2 / -2 / largest / least values)
PLAIN = {"Int": ("anInt", "(%s as Int)", ["0", "1", "-1", "2", "-2", "Int.MAX_VALUE", "Int.MIN_VALUE"]),
         "Long": ("aLong", "(%s as Long)", ["0L", "1L", "-1L", "2L", "-2L", "Long.MAX_VALUE", "Long.MIN_VALUE"]),
         "Boolean": ("aBoolean", "(%s as Boolean)", ["false", "true", "false", "true", "false", "true", "false"]),
         "Double": ("aDouble", "(%s as Double)", ["0.0", "1.0", "-1.0", "2.0", "-2.0", "Double.MAX_VALUE", "-Double.MAX_VALUE"]),
         "String": ("aString", "text(%s)", ['""', '"a"', '"0"', '"ab"', '"-1"', '"zzzzzzzzzzzz"', '" "'])}
# results the harness turns into the values of a clause, beside the parameter types
RESULTS = {"Unit", "Byte", "Short", "Float", "Char", "ByteArray", "ShortArray", "LongArray", "FloatArray", "DoubleArray",
           "BooleanArray", "CharArray"}


def element(tree):
    return "Int" if tree == "IntArray" else tree[1]


def generator(tree):
    if tree in PLAIN:
        return PLAIN[tree][0]
    of = element(tree)
    return "%s(%s)" % ("ordered" if of in PLAIN and of != "Boolean" else "lists", generator(of))


def typed(x, tree, depth=0):
    if tree in PLAIN:
        return PLAIN[tree][1] % x
    e = "e%d" % depth
    end = {"List": "", "MutableList": ".toMutableList()", "Array": ".toTypedArray()"}[tree[0]] if tree != "IntArray" else ".toIntArray()"
    return "items(%s).map { %s -> %s }%s" % (x, e, typed(e, element(tree), depth + 1), end)


def edge(tree, k):
    """The k-th edge value of a type: an empty list, lists of one element, and one of twelve."""
    if tree in PLAIN:
        return PLAIN[tree][2][k]
    if k == 0:
        return "emptyList<Any>()"
    return "List<Any>(%d) { %s }" % (12 if k == 4 else 1, edge(element(tree), k))


def jars():
    places = [os.environ.get("ANYPROOF_KOTEST")]
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        places.append(base and os.path.join(base, "kotest", "lib"))
    for d in filter(None, places):
        names = sorted(n for n in os.listdir(d) if n.endswith(".jar")) if os.path.isdir(d) else []
        if all(any(n.startswith(p) for n in names) for p in ("kotest-property-jvm-", "kotest-common-jvm-", "kotlinx-coroutines-core-jvm-")):
            return [os.path.join(d, n) for n in names if not n.startswith("kotlin-stdlib")]     # the compiler brings its own
    return None


class Kotest(backends.Backend):
    name, langs, method, adapter = "kotest", ("kotlin",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: Kotest generators for the declared parameter types (finite doubles, strings of at most "
             "12 characters, lists of at most 12 elements) and constants written in the file, the requires clauses used as a "
             "filter, the clauses evaluated with exact integers on what the real function did; a passing run says nothing "
             "about other inputs")
    install = ("kotlinc from github.com/JetBrains/kotlin/releases on the PATH, and the jars of io.kotest:kotest-property-jvm and "
               "what it depends on from Maven Central in $ANYPROOF_TOOLS/kotest/lib")
    EXAMPLES, TRIES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20000, 20, 10, 5, 20261227

    def detect(self):
        found = jars()
        if not found or not backends.find_tool("java") or not backends.find_tool("kotlinc"):
            return None
        return "Kotest " + next(re.search(r"kotest-property-jvm-(.+)\.jar$", j).group(1) for j in found if "kotest-property-jvm-" in j)

    @staticmethod
    def unit(st, text):
        """The plug-in's test program with the counters and the bridge, or None when it does not have the
        form this was written for."""
        made = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
        if not made.startswith(text):
            return None
        own, n = made[len(text):], len(st.ensures)
        if own.count(PRE) != 1 or own.count(RESULT) != 1 or own.count(CLAUSE) != n:
            return None
        own = own.replace(PRE, PRE + "    apMet++\n").replace(RESULT, "        apBack++\n" + RESULT)
        parts = own.split(CLAUSE)
        own = parts[0] + "".join("            if (apC == true) apHeld[%d]++\n%s%s" % (k, CLAUSE, p) for k, p in enumerate(parts[1:]))
        types = [plug.type_text(plug.parse_type(t)) for _, t in st.fn["params"]]
        return own + BRIDGE % {
            "clauses": n, "params": ", ".join("apB%d: %s" % (i, t) for i, t in enumerate(types)),
            "args": "".join(", apB%d" % i for i in range(len(types)))}

    def check(self, text, lang, func, spec, options):
        found = jars()
        if lang != "kotlin" or not found:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        ret = re.sub(r"\s+", "", st.fn.get("ret") or "").rstrip("?")
        if any(re.search(r"\bresult\b", c) for c in spec.get("ensures", [])) and not (plug.parse_type(ret) or ret in RESULTS):
            return shared.open_("not run: the result has %s, and the clauses are about integers, truth values, doubles, texts and "
                                "lists of them" % ("the type %s" % ret if ret else "no declared type"))
        try:
            own = self.unit(st, text)
        except langtest.Unreadable as e:        # a name of the file's own is told, a clause that cannot be printed is not asked
            return shared.open_("not run: %s" % e) if str(e).startswith("the file declares") else None
        if own is None:
            return shared.open_("the test program of the Kotlin plug-in does not have the form the Kotest adapter was written for")
        trees = [plug.parse_type(t) for _, t in st.fn["params"]]
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        package = re.search(r"^[ \t]*package[ \t]+([\w.]+)", plug.mask(text), re.M)
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            with open(os.path.join(work, st.lang.file), "w", encoding="utf-8") as fh:
                fh.write(text + own)
            with open(os.path.join(work, "ApCheck.kt"), "w", encoding="utf-8") as fh:
                fh.write(CHECK % {
                    "prefix": package.group(1) + "." if package else "", "clauses": len(st.ensures), "wanted": wanted,
                    "ints": ", ".join(plug.value(v, "Long") for v in shared.constants(text, -2 ** 63, 2 ** 63 - 1)),
                    "words": ", ".join(plug.string_literal(w) for w in shared.words(text)),
                    "typed": ", ".join(typed("x[%d]" % i, t) for i, t in enumerate(trees)),
                    "gens": ", ".join(generator(t) for t in trees),
                    "edges": ", ".join("listOf<Any>(%s)" % ", ".join(edge(t, k) for t in trees) for k in range(7)),
                    "each": self.EACH, "seconds": seconds, "shrink": self.SHRINK_SECONDS, "seed": self.SEED,
                    "tries": max(self.TRIES, wanted)})
            (compile_, limit), (start, _) = st.lang.command(os.path.join(work, st.lang.file), work)
            env, jar = st.lang.environment(work), compile_[compile_.index("-d") + 1]
            r, why = shared.run(compile_[:1] + ["-cp", os.pathsep.join(found), os.path.join(work, "ApCheck.kt")] + compile_[1:],
                                limit, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the Kotest test program could not be compiled: %s" % (why or shared.last_words(r)))
            r, why = shared.run(start[:start.index("-jar")] + [
                "-Xmx1g", "-Duser.home=" + work, "-cp", os.pathsep.join([jar] + found), "apcheck.ApCheckKt",
                os.path.join(work, "result.json")], seconds + 60, work, env)
            got = shared.read(work)
        if r is None:
            return shared.open_("the Kotest run %s" % why)
        if got is None:
            return shared.open_("the Kotest run ended without a result (exit status %d): %s" % (r.returncode, shared.last_words(r)))
        if got.get("hung"):
            return shared.hung("Kotest", got, self.EACH)
        if got.get("error") or r.returncode != 0:
            return shared.open_("the Kotest run did not complete: %s" % (got.get("error") or "exit status %d" % r.returncode))
        f = got.get("failure")
        if f:
            return shared.reproduced("Kotest", st, text, func, spec, shared.candidates(f), f["told"]["outcome"])
        if got.get("unread"):
            return shared.open_("an ensures clause has no value (an index out of range, a division by zero) on %d of the inputs "
                                "that satisfy the requires clauses, the first of them %s, so the contract was not tested as "
                                "written" % (got["partial"], str(shared.decode(got["unread"]))[:200]))
        return shared.verdict("Kotest", st, spec, got, wanted, seconds,
                              "Doubles were finite, strings at most 12 characters, lists at most 12 elements")


BACKEND = Kotest()
