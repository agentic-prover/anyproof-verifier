"""jqwik: property-based testing of a Java method against its written contract.

The program that is run is the test program of the Java language plug-in (ap/engine/langplugins/java.py)
with one thing exchanged: where the plug-in's program takes its inputs from a table, this one takes them
from jqwik. Compiled together are

  the user's file        unchanged;
  ApMain.java            the plug-in's harness: `apOne` checks `requires` on an input, calls the real
                         method, judges what it threw and evaluates every `ensures` clause, integers as
                         BigInteger. Only the body of `apCase`, which hands `apOne` a fresh copy of the
                         input, is replaced. So a clause, an exception and a refused file mean here
                         exactly what they mean there;
  ApProps.java           the jqwik property `contract(@ForAll("inputs") List<Object>)`, the providers for
                         the parameter types, and a `main` that runs jqwik through the JUnit platform
                         launcher and writes the counters to a file.

What is counted. An input is counted as tested only when `requires` was true on it, the method returned,
and EVERY `ensures` clause had a value and was true. Inputs that do not satisfy `requires`, inputs the
method declined by throwing, and inputs on which some clause had no value are counted apart. Each input
counts once however often jqwik draws it. No counted input, or a clause that never had a value, is
inconclusive.

A failure is shrunk by jqwik; the shrunk input is then given, alone and in a new process, to the
plug-in's own test program (`langtest.test(..., given=[input])`), and is reported only if it fails there.

The functions above `class Jqwik` are also used by jazzer.py, scalacheck.py, fscheck.py and cscheck.py.
"""
import json
import os
import re
import struct
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import java as plug


# ------------------------------------------------------------------ shared by the JVM and .NET test tools

class Stated:
    """The contract as the language plug-in reads it. `requires` and `ensures` are printed conditions."""

    def __init__(self, lang, fn, kinds, requires, ensures):
        self.lang, self.fn, self.kinds, self.requires, self.ensures = lang, fn, kinds, requires, ensures
        self.params = [p for p, _ in fn["params"]]


def stated(lang, text, func, spec):
    """The whole contract in the plug-in's terms, or None: a file the plug-in does not run, a type it makes
    no values of, or a clause it cannot print. The same steps as `langtest.test`, except that there an
    ensures clause that cannot be printed is left out and named; here nothing is checked in that case."""
    if not spec or not (spec.get("requires") or spec.get("ensures")):
        return None
    if any(v for k, v in spec.items() if k not in ("requires", "ensures")):
        return None                 # raises, invariants, ...: a part of the contract that is not stated here
    if any(not backends.find_tool(p) for p in lang.needs) or any(re.search(p, text, re.M) for p in lang.refuse):
        return None
    try:
        fn = next((f for f in lang.functions(text) if f["name"] == func), None)
        if fn is None or not fn["params"]:
            return None
        kinds = [lang.kind(t) if t else None for _, t in fn["params"]]
        if any(k is None for k in kinds):
            return None
        params = [p for p, _ in fn["params"]]
        requires = [lang.expr(langtest.clause_tree(c), params) for c in spec.get("requires", [])
                    if not re.match(r"^\s*separate\(", c)]          # generated arguments are separate objects
        ensures = [lang.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
    except Exception:
        return None                 # Unreadable, or a file the signature reader does not understand
    return Stated(lang, fn, kinds, requires, ensures)


def constants(text, low, high):
    """Integers written in the file, their neighbours, and the limits of 32 and 64 bits: drawn now and then
    beside the tool's own."""
    near = {int(x) + d for x in re.findall(r"(?<![\w.])\d{1,18}(?![\w.])", text) for d in (-1, 0, 1)}
    near |= {-v for v in near}
    near = sorted(near, key=lambda v: (abs(v), v))[:120] + [s * 2 ** n + d for n in (31, 63) for s, d in ((1, -1), (1, -2), (-1, 0), (-1, 1))]
    return [v for v in near if low <= v <= high] or [0]


def words(text):
    """Plain string literals written in the file (no escapes)."""
    return sorted(set(re.findall(r'"([ !#-\[\]-~]{1,20})"', text)))[:40] or [""]


def decode(v):
    """A value written by a harness: a double is {"d": its 64 bits as a decimal integer}."""
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, dict):
        return struct.unpack(">d", struct.pack(">q", int(v["d"])))[0]
    return v


def run(argv, seconds, work, env):
    """(finished process, None) or (None, why)."""
    try:
        return procs.call(argv, capture_output=True, text=True, errors="replace", timeout=seconds, cwd=work,
                              stdin=subprocess.DEVNULL, env=env), None
    except subprocess.TimeoutExpired:
        return None, "did not finish in %d seconds" % seconds
    except OSError as e:
        return None, "could not run: %s" % e


def last_words(r):
    rows = [x.strip() for x in (r.stderr + "\n" + r.stdout).split("\n") if x.strip()]
    return (([x for x in rows if "error" in x.lower()] or rows[-1:] or ["no message"])[0])[:220]


def open_(why):
    return {"status": "inconclusive", "reason": why}


def candidates(f):
    out = [decode(f["inputs"]), decode(f["first"])]
    return out[:1] if json.dumps(out[0]) == json.dumps(out[1]) else out


def reproduced(tool, st, text, func, spec, cases, seen):
    """A failure the tool found, run again alone by the plug-in's own test program in a new process. `cases`:
    the shrunk input, then the one that failed first (a stack overflow shrinks to an input on the border,
    which need not overflow the stack of the next process)."""
    for case in cases:
        got = langtest.test(st.lang, text, func, spec, given=[case])
        f = got.get("failure")
        if f:
            break
    shown = json.dumps(dict(zip(st.params, case)))[:300]
    if not f:
        return open_("%s saw a failure (%s) on %s, but the real function run alone on that input did not fail%s; "
                     "nothing is concluded" % (tool, str(seen)[:160], shown,
                                               ": " + got["skipped"] if got.get("skipped") else ""))
    what = "ensures clause violated: %s" % f["clause"] if f.get("clause") else "the function failed"
    return {"status": "potential_counterexample", "reason": "found by %s" % tool, "failures": [{
        "status": "potential_counterexample", "what": "%s (%s)" % (what, f["outcome"]), "line": None,
        "inputs": dict(zip(st.params, case)), "outcome": f["outcome"], "clause": f.get("clause"),
        "reason": "found by %s, and failed again when the real function was run on it alone in a new process; "
                  "not replayed by AnyProof" % tool}]}


def verdict(tool, st, spec, got, wanted, seconds, how):
    """The result for a run without a failure, from the counters the harness wrote. `how` says in words
    how the inputs were made."""
    full, held = got["full"], got["held"]
    texts = spec.get("ensures", [])
    if len(held) != len(texts):
        return open_("the %s run reported %d clauses and the contract has %d" % (tool, len(held), len(texts)))
    if got.get("flaky"):
        return open_("%s saw a failure that was not repeated on the same input: the function does not answer the same "
                     "way every time" % tool)
    apart = []
    if got["unmet"]:
        apart.append("%d did not satisfy the requires clauses" % got["unmet"])
    if got["declined"]:
        apart.append("%d were declined by the function, which threw an exception of its own" % got["declined"])
    if got["partial"]:
        apart.append("on %d some ensures clause had no value (an index out of range, a division by zero)" % got["partial"])
    never = [t for t, n in zip(texts, held) if not n]
    late = "the time limit of %d seconds ended the run" % seconds if got.get("late") else ""
    if never and (full or got["partial"]):
        return open_("an ensures clause had no value on any generated input, so the contract was not tested: %s"
                     % "; ".join(never))
    if not full:
        return open_("%s generated %d inputs and none was both accepted by the requires clauses and evaluated: %s" % (
            tool, got["tried"], "; ".join(apart + [late] if late else apart) or "nothing was run"))
    return {"status": "tested_no_violation", "examples": full, "generated": got["tried"], "unmet": got["unmet"],
            "declined": got["declined"], "not_evaluated": got["partial"], "held": held,
            "reason": "tested only: %s ran the real function on %d distinct generated inputs that satisfy the requires "
                      "clauses; it did not fail on any%s. %s%sNot a proof" % (
                          tool, full, " and every ensures clause was evaluated and held on each" if texts else
                          " (the contract has no ensures clause, so nothing about the result was checked)",
                          "Of %d inputs generated, %s. " % (got["tried"], "; ".join(apart)) if apart else "",
                          (late[0].upper() + late[1:] + ". " if late and full < wanted else "") + how + ". ")}


# ------------------------------------------------------------------ Java

EMPTY_TABLE = ("    static Object[] apCase(int apI) {\n        switch (apI / %d) {\n            default: return null;\n"
               "        }\n    }\n" % plug.CHUNK)


def class_path():
    """The jars of jqwik and of the JUnit platform it runs on, or None. One folder holds them all."""
    places = [os.environ.get("ANYPROOF_JQWIK")]
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        places.append(base and os.path.join(base, "jqwik", "lib"))
    for d in filter(None, places):
        if not os.path.isdir(d):
            continue
        jars = sorted(n for n in os.listdir(d) if n.endswith(".jar"))
        if all(any(n.startswith(p) for n in jars) for p in (
                "jqwik-api-", "jqwik-engine-", "junit-platform-commons-", "junit-platform-engine-",
                "junit-platform-launcher-", "opentest4j-", "apiguardian-api-")):
            return [os.path.join(d, n) for n in jars]
    return None


def array_of(tree, size):
    """`new T[size]` for elements of type `tree` (which may be an array itself)."""
    base, dims = plug.type_text(tree), ""
    while base.endswith("[]"):
        base, dims = base[:-2], dims + "[]"
    return "new %s[%s]%s" % (base, size, dims)


# New objects, as two callers would pass them: two equal numbers or strings are never one shared object, so
# a method that compares them with == is not run on inputs that hide it.
FRESH = {"Integer": "Integer.valueOf(((Integer) %s).intValue())", "Long": "Long.valueOf(((Long) %s).longValue())",
         "Boolean": "((Boolean) %s)", "Double": "Double.valueOf(((Double) %s).doubleValue())", "String": "new String((String) %s)"}


def makers(trees):
    """Java methods `make<i>(Object)`: a new object of exactly the declared type from the plain form of an
    input (Integer, Long, Boolean, Double, String, and an immutable List for every sequence)."""
    out, count = [], [0]

    def node(tree):
        if isinstance(tree, str):
            box = plug.BOX.get(tree, tree)
            return lambda x: FRESH[box] % x
        inner, name, t = node(tree[-1]), "node%d" % count[0], plug.type_text(tree)
        count[0] += 1
        body = ("        %s r = %s;\n        for (int k = 0; k < l.size(); k++) r[k] = %s;\n" % (
            t, array_of(tree[1], "l.size()"), inner("l.get(k)")) if tree[0] == "arr" else
            "        java.util.ArrayList<%s> r = new java.util.ArrayList<>();\n        for (Object v : l) r.add(%s);\n" % (
                plug.type_text(tree[2]), inner("v")))
        out.append("    static %s %s(Object x) {\n        java.util.List<?> l = (java.util.List<?>) x;\n%s        return r;\n    }\n"
                   % (t, name, body))
        return lambda x: "%s(%s)" % (name, x)
    calls = [node(t)("now[%d]" % i) for i, t in enumerate(trees)]
    return "".join(out) + "    static Object[] fresh() {\n        return new Object[]{%s};\n    }\n" % ", ".join(calls)


# ApRun: the current input, the counters and their file. Used by jqwik and by Jazzer.
RUN = r"""%(package)s
final class ApRun {
    static final int CLAUSES = %(clauses)d;
    static Object[] now;                // the input in plain form; never handed to the method itself
%(makers)s
    static long tried, unmet, declined, partial, full, flaky;
    static final long[] held = new long[CLAUSES];
    static final java.util.HashSet<String> seen = new java.util.HashSet<>();
    static boolean late;
    static Object[] first, failed;      // the first input that failed, and the last
    static int clause;
    static String outcome;
    static volatile long calledAt;
    static volatile String running;

    /** 0: says nothing (requires unmet, declined, not repeatable), 1: returned and no clause failed, 3: failed. */
    static int step(Object[] in) {
        now = in;
        String key = json(java.util.Arrays.asList(in));
        running = key;
        calledAt = System.nanoTime();
        tried++;
        int r = ApMain.apOne(0);
        if (r == 3) {                   // a failure is one only if it happens again on a fresh copy
            int was = ApMain.apClause;
            String told = ApMain.apOutcome;
            if (ApMain.apOne(0) != 3 || ApMain.apClause != was) { flaky++; calledAt = 0; return 0; }
            if (first == null) first = in;
            failed = in; clause = was; outcome = told;
        }
        calledAt = 0;
        if (r == 0) unmet++;
        else if (r == 2) declined++;
        else if (r == 1) {
            int n = 0;
            for (int j = 0; j < CLAUSES; j++) { held[j] += ApMain.apHeldNow[j]; n += ApMain.apHeldNow[j]; }
            if (seen.add(key)) { if (n == CLAUSES) full++; else partial++; }
        }
        return r;
    }

    static String json(Object v) {
        if (v instanceof Double) return "{\"d\": \"" + Double.doubleToRawLongBits((Double) v) + "\"}";
        if (v instanceof String) {
            StringBuilder b = new StringBuilder("\"");
            String s = (String) v;
            for (int k = 0; k < s.length(); k++) {
                char c = s.charAt(k);
                if (c >= ' ' && c <= '~' && c != '"' && c != '\\') b.append(c);
                else b.append(String.format("\\u%%04x", (int) c));
            }
            return b.append('"').toString();
        }
        if (v instanceof java.util.List) {
            StringBuilder b = new StringBuilder("[");
            for (Object x : (java.util.List<?>) v) { if (b.length() > 1) b.append(", "); b.append(json(x)); }
            return b.append(']').toString();
        }
        return String.valueOf(v);
    }

    static synchronized void write(String file, String error, String hung) {
        StringBuilder b = new StringBuilder("{");
        b.append("\"tried\": ").append(tried).append(", \"unmet\": ").append(unmet).append(", \"declined\": ").append(declined)
         .append(", \"partial\": ").append(partial).append(", \"full\": ").append(full).append(", \"flaky\": ").append(flaky)
         .append(", \"late\": ").append(late).append(", \"held\": ").append(java.util.Arrays.toString(held));
        if (error != null) b.append(", \"error\": ").append(json(error.length() > 400 ? error.substring(0, 400) : error));
        if (hung != null) b.append(", \"hung\": ").append(json(hung));
        if (failed != null) b.append(", \"failure\": {\"inputs\": ").append(json(java.util.Arrays.asList(failed)))
            .append(", \"first\": ").append(json(java.util.Arrays.asList(first)))
            .append(", \"clause\": ").append(clause).append(", \"outcome\": ").append(json(outcome)).append('}');
        try { java.nio.file.Files.writeString(java.nio.file.Path.of(file), b.append("}\n")); }
        catch (java.io.IOException e) { Runtime.getRuntime().halt(7); }
    }

    /** Ends the process when one call has not returned for `seconds`. */
    static void watch(String file, int seconds) {
        Thread t = new Thread(() -> {
            while (true) {
                try { Thread.sleep(200); } catch (InterruptedException e) { return; }
                long at = calledAt;
                if (at != 0 && System.nanoTime() - at > seconds * 1000000000L) {
                    write(file, null, running);
                    Runtime.getRuntime().halt(5);
                }
            }
        });
        t.setDaemon(true);
        t.start();
    }
}
"""

PROPS = r"""%(package)s
import java.util.List;
import net.jqwik.api.*;
import net.jqwik.api.lifecycle.*;

public class ApProps {
    static final long[] INTS = {%(ints)s};
    static final String[] WORDS = {%(words)s};
    static long end;
    static List<Object> shrunk;
    static String said;

    public static class Hook implements AroundPropertyHook {
        @Override
        public PropertyExecutionResult aroundProperty(PropertyLifecycleContext context, PropertyExecutor property) {
            PropertyExecutionResult r = property.execute();
            said = r.status() + r.throwable().map(t -> ": " + t).orElse("");
            r.falsifiedParameters().ifPresent(l -> { @SuppressWarnings("unchecked") List<Object> one = (List<Object>) l.get(0); shrunk = one; });
            return r;
        }
    }

    @AddLifecycleHook(ApProps.Hook.class)
    @Property(tries = %(tries)d, seed = "%(seed)d", maxDiscardRatio = 1000000, shrinking = ShrinkingMode.BOUNDED,
              edgeCases = EdgeCasesMode.MIXIN, afterFailure = AfterFailureMode.PREVIOUS_SEED)
    boolean contract(@ForAll("inputs") List<Object> in) {
        if (ApRun.failed == null) {     // while jqwik shrinks a failure, every input is run
            if (ApRun.full >= %(wanted)d) return true;
            if (System.nanoTime() > end) { ApRun.late = true; return true; }
        }
        int r = ApRun.step(in.toArray());
        if (r == 0 || r == 2) Assume.that(false);
        return r != 3;
    }

    @Provide
    Arbitrary<List<Object>> inputs() {
        return Combinators.combine(List.<Arbitrary<Object>>of(%(arbitraries)s)).as(l -> List.copyOf(l));
    }

    static Arbitrary<Object> any(Arbitrary<?> a) { return a.map(x -> (Object) x); }
    static Arbitrary<Object> ints(boolean wide) {
        Arbitrary<Object> small = wide ? any(Arbitraries.longs().between(-10, 10)) : any(Arbitraries.integers().between(-10, 10));
        Arbitrary<Object> all = wide ? any(Arbitraries.longs()) : any(Arbitraries.integers());
        List<Object> near = new java.util.ArrayList<>();
        for (long v : INTS) if (wide) near.add(v); else if (v == (int) v) near.add((int) v);
        return Arbitraries.frequencyOf(Tuple.of(4, small), Tuple.of(4, all), Tuple.of(2, Arbitraries.of(near)));
    }
    static Arbitrary<Object> bools() { return any(Arbitraries.of(true, false)); }
    static Arbitrary<Object> doubles() {
        return Arbitraries.frequencyOf(Tuple.of(1, any(Arbitraries.doubles().between(-100, 100).ofScale(3))), Tuple.of(1, any(Arbitraries.doubles())));
    }
    static Arbitrary<Object> strings() {
        return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.strings().withChars("ab0 9A-z.").ofMaxLength(6))),
            Tuple.of(3, any(Arbitraries.strings().ofMaxLength(12))), Tuple.of(1, any(Arbitraries.of(WORDS))));
    }
    @SuppressWarnings({"unchecked", "rawtypes"})
    static Arbitrary<Object> lists(Arbitrary<Object> of, boolean ordered) {
        Arbitrary<List<Object>> plain = of.list().ofMaxSize(12);
        if (!ordered) return any(plain.map(l -> java.util.Collections.unmodifiableList(l)));
        return Arbitraries.frequencyOf(Tuple.of(3, any(plain.map(l -> java.util.Collections.unmodifiableList(l)))), Tuple.of(1, any(plain.map(l -> {
            java.util.ArrayList<Object> s = new java.util.ArrayList<>(l);
            java.util.Collections.sort((List) s);
            return java.util.Collections.unmodifiableList(s);
        }))));
    }
}
"""

START = r"""%(package)s
import org.junit.platform.engine.TestExecutionResult;
import org.junit.platform.engine.discovery.DiscoverySelectors;
import org.junit.platform.launcher.*;
import org.junit.platform.launcher.core.*;

public class ApStart {
    static int tests, passed;
    static String trouble;

    public static void main(String[] args) {
        String file = args[0];
        System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));
        ApRun.watch(file, %(each)d);
        ApProps.end = System.nanoTime() + %(seconds)d * 1000000000L;
        String error = null;
        try {
            LauncherDiscoveryRequest request = LauncherDiscoveryRequestBuilder.request()
                .selectors(DiscoverySelectors.selectClass(ApProps.class))
                .configurationParameter("jqwik.database", "")
                .configurationParameter("jqwik.shrinking.bounded.seconds", "5").build();
            LauncherFactory.create().execute(request, new TestExecutionListener() {
                @Override
                public void executionFinished(TestIdentifier id, TestExecutionResult result) {
                    if (id.isTest()) { tests++; if (result.getStatus() == TestExecutionResult.Status.SUCCESSFUL) passed++; }
                    if (result.getStatus() != TestExecutionResult.Status.SUCCESSFUL)
                        trouble = result.getStatus() + " " + result.getThrowable().map(String::valueOf).orElse("");
                }
            });
            if (ApProps.shrunk != null) {
                ApRun.failed = ApProps.shrunk.toArray();        // run again below, in a new process
            } else if (ApRun.failed != null) error = "a call failed and jqwik reports " + ApProps.said;
            else if (tests != 1) error = "jqwik ran " + tests + " properties and not one" + (trouble == null ? "" : ": " + trouble);
            else if (passed != 1 && ApRun.full + ApRun.partial > 0) error = "jqwik reports " + trouble;
        } catch (Throwable t) { error = String.valueOf(t); }
        ApRun.write(file, error, null);
        Runtime.getRuntime().halt(0);
    }
}
"""


def java_files(st, text, work):
    """Writes the user's file, the plug-in's harness with `apCase` exchanged, and ApRun; gives (file names,
    package prefix, the plug-in's javac command, its java command), or None when the plug-in's harness does not
    have the form this was written for."""
    trees = [plug.parse_type(t) for _, t in st.fn["params"]]
    unit = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
    if unit.count(EMPTY_TABLE) != 1:
        return None
    path = os.path.join(work, st.lang.file)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(unit.replace(EMPTY_TABLE, "    static Object[] apCase(int apI) { return ApRun.fresh(); }\n"))
    (compile_, _), (start, _) = st.lang.command(path, work)
    package = plug.Java.layout(text)[0]
    head = "package %s;\n" % package if package else ""
    with open(os.path.join(work, "ApRun.java"), "w", encoding="utf-8") as fh:
        fh.write(RUN % {"package": head, "clauses": len(st.ensures), "makers": makers(trees)})
    return head, package + "." if package else "", compile_ + [os.path.join(work, "ApRun.java")], start


def java_literals(text):
    return {"ints": ", ".join("%dL" % v for v in constants(text, -2 ** 63, 2 ** 63 - 1)),
            "words": ", ".join(plug.string_literal(w) for w in words(text))}


def java_table(st, tree_code):
    return ", ".join(tree_code(plug.parse_type(t)) for _, t in st.fn["params"])


def read(work):
    try:
        with open(os.path.join(work, "result.json"), encoding="utf-8") as fh:
            return json.loads(fh.read())
    except (OSError, ValueError):
        return None


def hung(tool, got, seconds):
    return open_("one call did not return within %d seconds, and the %s run was ended there; %d inputs had passed. It was "
                 "running on %s" % (seconds, tool, got["full"], str(got["hung"])[:200]))


class Jqwik(backends.Backend):
    name, langs, method, adapter = "jqwik", ("java",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: jqwik's arbitraries for the declared parameter types (finite doubles, strings of at "
             "most 12 characters, lists of at most 12 elements) and constants written in the file, the requires clauses "
             "used as a filter, the clauses evaluated with exact integers on what the real method did; a passing run "
             "says nothing about other inputs")
    install = ("the jars of net.jqwik:jqwik-engine and what it depends on (jqwik-api, junit-platform-commons, -engine and "
               "-launcher, opentest4j, apiguardian-api) from Maven Central in $ANYPROOF_TOOLS/jqwik/lib")
    EXAMPLES, TRIES, SECONDS, EACH, SEED = 1000, 20000, 20, 10, 20261227

    def detect(self):
        jars = class_path()
        if not jars or not backends.find_tool("java") or not backends.find_tool("javac"):
            return None
        return "jqwik " + next(re.search(r"jqwik-engine-(.+)\.jar$", j).group(1) for j in jars if "jqwik-engine-" in j)

    def arbitrary(self, tree):
        if isinstance(tree, str):
            return {"int": "ints(%s)" % ("true" if tree in ("long", "Long") else "false"), "bool": "bools()",
                    "float": "doubles()", "str": "strings()"}[plug.SCALARS[tree]]
        ordered = isinstance(tree[-1], str) and plug.SCALARS[tree[-1]] != "bool"
        return "lists(%s, %s)" % (self.arbitrary(tree[-1]), "true" if ordered else "false")

    compiles_project = ("java",)        # the second route reads every name as the compiler does in the project

    def check(self, text, lang, func, spec, options):
        """The method with the file on its own; where that is not possible, where it stands in its project."""
        jars = class_path()
        if lang != "java" or not jars:
            return None
        got = None if options.get("in_project") else self.alone(jars, text, func, spec, options)
        path = options.get("path")
        if got is not None and "could not be compiled" not in got.get("reason", "") or not path or not os.path.isfile(path):
            return got
        from .. import api, java_testing
        if spec and len(re.findall(r"\b%s\s*\(" % re.escape(func), text)) > 1:
            try:
                if sum(1 for f in api.parse_source(text, lang) if f["name"] == func) != 1:
                    return got      # clauses are kept by name, so it is not known which of the methods they describe
            except SyntaxError:
                return got
        return java_testing.check(jars, path, text, func, options.get("line"), spec, options, constants(text, -2 ** 63, 2 ** 63 - 1), words(text)) or got

    def alone(self, jars, text, func, spec, options):
        st = stated(plug.LANGUAGE, text, func, spec or {})
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                made = java_files(st, text, work)
            except langtest.Unreadable:
                return None
            if made is None:
                return open_("the test program of the Java plug-in does not have the form the jqwik adapter was written for")
            head, prefix, compile_, start = made
            table = dict(java_literals(text), package=head, tries=max(self.TRIES, wanted), seed=self.SEED, wanted=wanted,
                         each=self.EACH, seconds=seconds, arbitraries=java_table(st, self.arbitrary))
            for name, body in (("ApProps.java", PROPS), ("ApStart.java", START)):
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body % table)
                compile_.append(os.path.join(work, name))
            path = os.pathsep.join([work] + jars)
            env = st.lang.environment(work)
            r, why = run(compile_[:1] + ["-cp", path] + compile_[1:], 180, work, env)
            if r is None or r.returncode != 0:
                return open_("the jqwik test program could not be compiled: %s" % (why or last_words(r)))
            at = start.index("-cp")
            r, why = run(start[:at] + ["-cp", path, prefix + "ApStart", os.path.join(work, "result.json")],
                         seconds + 60, work, env)
            got = read(work)
        if r is None:
            return open_("the jqwik run %s" % why)
        if got is None:
            return open_("the jqwik run ended without a result (exit status %d): %s" % (r.returncode, last_words(r)))
        if got.get("hung"):
            return hung("jqwik", got, self.EACH)
        if got.get("error") or r.returncode != 0:
            return open_("the jqwik run did not complete: %s" % (got.get("error") or "exit status %d" % r.returncode))
        f = got.get("failure")
        if f:
            return reproduced("jqwik", st, text, func, spec, candidates(f), f["outcome"])
        return verdict("jqwik", st, spec, got, wanted, seconds,
                       "Doubles were finite, strings at most 12 characters, lists at most 12 elements")


BACKEND = Jqwik()
