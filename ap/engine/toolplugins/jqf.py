"""JQF with Zest: coverage-guided testing of a Java method on generated, typed inputs.

The program is the one of jqwik.py (the harness of the Java language plug-in, whose table of inputs is replaced
by the current input); what an input, a clause, an exception and a refused file mean, and what is counted as
tested, is written there. Only the inputs differ: a `@Fuzz` method gets them from a junit-quickcheck generator
whose random choices are read from the bytes that JQF's ZestGuidance mutates; it keeps the bytes that reach new
branches of the user's classes, which JQF's class loader instruments. An input that `requires` excludes, or that
the method declines, is an assumption not met, which Zest tells apart from a valid one.

JQF does not make a failing input smaller. The run goes on for two seconds after the first failure, and the
shortest failing input met is reported, after it failed again alone in a new process.

A second process runs a fixed list: combinations of small values and of the smallest and largest value of every
integer type. These inputs are not JQF's, and are counted and reported apart.
"""
import itertools
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import java as plug
from . import jpf, jqwik as shared

NEAR = (2 ** 17, 1000)      # integers stay within the next of these after a call that did not return
EDGES = 200                 # combinations of the fixed list

TARGET = r"""%(package)s
import com.pholser.junit.quickcheck.From;
import com.pholser.junit.quickcheck.generator.GenerationStatus;
import com.pholser.junit.quickcheck.generator.Generator;
import com.pholser.junit.quickcheck.random.SourceOfRandomness;
import edu.berkeley.cs.jqf.fuzz.Fuzz;
import edu.berkeley.cs.jqf.fuzz.JQF;

@org.junit.runner.RunWith(JQF.class)
public class ApFuzz {
    static final long[] INTS = {%(ints)s};
    static final String[] WORDS = {%(words)s};
    static final String LETTERS = "ab0 9A-z." + String.join("", WORDS);
    static final long NEAR = %(near)dL;         // 0: every value of the type
    static Object[] best;
    static String told;
    static long size, firstAt;

    public static class ApIn { final Object[] values; ApIn(Object[] v) { values = v; } }
    public static class ApGen extends Generator<ApIn> {
        public ApGen() { super(ApIn.class); }
        @Override public ApIn generate(SourceOfRandomness d, GenerationStatus s) { return new ApIn(new Object[]{%(inputs)s}); }
    }
    static final class Violation extends RuntimeException { Violation(String s) { super(s); } }

    @Fuzz public void contract(@From(ApGen.class) ApIn in) {
        int r = ApRun.step(in.values);
        if (r == 3) {
            long n = ApRun.json(java.util.Arrays.asList(in.values)).length();
            if (best == null) firstAt = System.nanoTime();
            if (best == null || n < size) { best = in.values; size = n; told = ApRun.outcome; }
            throw new Violation("the contract is violated");
        }
        if (r != 1) throw new org.junit.AssumptionViolatedException("not an input of the contract");
    }

    // called by ApStart, which is outside the instrumented classes
    public static void begin(String file) { ApRun.watch(file, %(each)d); }
    public static boolean enough() { return best != null && System.nanoTime() - firstAt > 2000000000L; }
    public static boolean failed() { return best != null; }
    public static void end(String file, String error) {
        if (best != null) { ApRun.failed = best; ApRun.outcome = told; }
        ApRun.write(file, error, null);
    }
    public static void edges() {
        for (Object[] in : new Object[][]{%(edges)s}) if (ApRun.step(in) == 3) { best = in; told = ApRun.outcome; return; }
    }

    static Object ints(SourceOfRandomness d, boolean wide) {
        long v;
        switch (d.nextInt(4)) {
            case 0: v = d.nextInt(-10, 10); break;
            case 1: v = INTS[d.nextInt(INTS.length)]; break;
            default: v = wide ? d.nextLong() : d.nextInt();
        }
        if (NEAR > 0) v = v %% (NEAR + 1);
        if (wide) return Long.valueOf(v);
        return Integer.valueOf((int) v);
    }
    static Object bools(SourceOfRandomness d) { return d.nextBoolean(); }
    static Object doubles(SourceOfRandomness d) {
        if (d.nextBoolean()) return d.nextInt(-1000, 1000) / 8.0;
        double v = Double.longBitsToDouble(d.nextLong());
        return Double.isFinite(v) ? v : 0.0;
    }
    static Object strings(SourceOfRandomness d) {
        if (d.nextInt(8) == 1) return WORDS[d.nextInt(WORDS.length)];
        StringBuilder b = new StringBuilder();
        for (int n = d.nextInt(13); n > 0; n--)
            b.append(d.nextInt(4) > 0 ? LETTERS.charAt(d.nextInt(LETTERS.length())) : d.nextChar(Character.MIN_VALUE, Character.MAX_VALUE));
        return b.toString();
    }
    interface One { Object make(SourceOfRandomness d); }
    @SuppressWarnings({"unchecked", "rawtypes"})
    static Object lists(SourceOfRandomness d, boolean ordered, One of) {
        java.util.ArrayList<Object> l = new java.util.ArrayList<>();
        for (int n = d.nextInt(9); n > 0; n--) l.add(of.make(d));
        if (ordered && d.nextInt(4) == 1) java.util.Collections.sort((java.util.List) l);
        return java.util.Collections.unmodifiableList(l);
    }
}
"""

START = r"""
import edu.berkeley.cs.jqf.fuzz.ei.ZestGuidance;
import edu.berkeley.cs.jqf.fuzz.junit.GuidedFuzzing;
import edu.berkeley.cs.jqf.instrument.InstrumentingClassLoader;

public class ApStart {
    /** arguments: result file, folder of the classes, name of the test class, trials, seconds, folder for Zest; or "edges" */
    public static void main(String[] a) throws Exception {
        java.io.PrintStream none = new java.io.PrintStream(java.io.OutputStream.nullOutputStream());
        java.io.PrintStream err = System.err;
        System.setOut(none);
        ClassLoader loader = new InstrumentingClassLoader(new String[]{a[1]}, ApStart.class.getClassLoader());
        Class<?> test = Class.forName(a[2], true, loader);
        test.getMethod("begin", String.class).invoke(null, a[0]);
        String error = null;
        try {
            if (a[3].equals("edges")) test.getMethod("edges").invoke(null);
            else {
                java.lang.reflect.Method enough = test.getMethod("enough");
                ZestGuidance g = new ZestGuidance("contract", java.time.Duration.ofSeconds(Long.parseLong(a[4])), Long.parseLong(a[3]),
                                                  new java.io.File(a[5]), new java.util.Random(%(seed)dL)) {
                    @Override public boolean hasInput() {
                        try { return !(Boolean) enough.invoke(null) && super.hasInput(); }
                        catch (ReflectiveOperationException e) { throw new IllegalStateException(e); }
                    }
                };
                org.junit.runner.Result r = GuidedFuzzing.run(a[2], "contract", loader, g, none);
                boolean failed = (Boolean) test.getMethod("failed").invoke(null);
                if (r.getRunCount() != 1) error = "JQF ran " + r.getRunCount() + " tests and not one";
                else if (failed == r.wasSuccessful())
                    error = failed ? "a call failed and JQF reports no failure" : "JQF reports " + r.getFailures().get(0).getException();
            }
        } catch (Throwable t) { error = String.valueOf(t.getCause() == null ? t : t.getCause()); }
        test.getMethod("end", String.class, String.class).invoke(null, a[0], error);
        err.flush();
        Runtime.getRuntime().halt(0);
    }
}
"""


def class_path():
    """The jars of JQF and of what it depends on, or None. One folder holds them all."""
    for d in (os.environ.get("ANYPROOF_JQF"), *(base and os.path.join(base, "jqf", "lib") for base in (
            os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")))):
        jars = sorted(n for n in os.listdir(d) if n.endswith(".jar")) if d and os.path.isdir(d) else []
        if all(any(n.startswith(p) for n in jars) for p in (
                "jqf-fuzz-", "jqf-core-", "jqf-instrument-", "jqf-junit4-", "jqf-generator-quickcheck-", "junit-quickcheck-core-",
                "junit-4", "asm-9", "eclipse-collections-1")):
            return [os.path.join(d, n) for n in jars]
    return None


def plain(v, tree):
    """The Java expression for an input in the plain form ApRun takes: boxed scalars and immutable lists."""
    if isinstance(tree, str):
        kind = plug.SCALARS[tree]
        return plug.value(v, tree) if kind == "str" else "%s.valueOf(%s)" % (plug.BOX.get(tree, tree), plug.value(v, tree))
    return "java.util.List.<Object>of(%s)" % ", ".join("(Object) " + plain(x, tree[-1]) for x in v) if len(v) < 11 else None


def fixed(trees, text, near):
    """Every combination when they are few; else each value of one parameter beside the first of the others, and the
    smallest and the largest together."""
    values, _ = jpf.columns(trees, text, near, EDGES)
    if values:
        return list(itertools.product(*values))
    values = [jpf.column(t, 3, text, near) for t in trees]
    out = [tuple(c[i] for c in values) for i in (-2, -1)]
    for i, c in enumerate(values):
        out += [tuple(v if k == i else other[0] for k, other in enumerate(values)) for v in c]
    return out


class Jqf(backends.Backend):
    name, langs, method, adapter = "jqf", ("java",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: choices steered by JQF's Zest guidance and turned into the declared parameter types (finite "
             "doubles, strings of at most 12 characters, lists of at most 8 elements), the requires clauses used as a filter, the "
             "clauses evaluated with exact integers on what the real method did; a passing run says nothing about other inputs")
    install = "the jars of edu.berkeley.cs.jqf:jqf-fuzz and what it depends on, from Maven Central, in $ANYPROOF_TOOLS/jqf/lib"
    RUNS, SECONDS, EACH, EDGE_EACH, SEED = 100000, 10, 10, 3, 20261227

    def detect(self):
        jars = class_path()
        if not jars or not backends.find_tool("java") or not backends.find_tool("javac"):
            return None
        return "JQF " + next(re.search(r"jqf-fuzz-(.+)\.jar$", j).group(1) for j in jars if "jqf-fuzz-" in j)

    def decoder(self, tree, d="d"):
        if isinstance(tree, str):
            return {"int": "ints(%s, %s)" % (d, "true" if tree in ("long", "Long") else "false"), "bool": "bools(%s)" % d,
                    "float": "doubles(%s)" % d, "str": "strings(%s)" % d}[plug.SCALARS[tree]]
        ordered = isinstance(tree[-1], str) and plug.SCALARS[tree[-1]] != "bool"
        return "lists(%s, %s, %sx -> %s)" % (d, "true" if ordered else "false", d, self.decoder(tree[-1], d + "x"))

    def check(self, text, lang, func, spec, options):
        jars = class_path()
        if lang != "java" or not jars or jpf.AWARE.search(text):
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        got = self.campaign(jars, text, func, spec, options, st, 0)
        first = got
        for near in NEAR:                   # one call did not return: again with smaller integers
            if not got.pop("again", False):
                break
            got = self.campaign(jars, text, func, spec, options, st, near)
        return first if got.pop("again", False) or got["status"] == "inconclusive" else got

    def campaign(self, jars, text, func, spec, options, st, near):
        runs, seconds = int(options.get("runs", self.RUNS)), int(options.get("seconds", self.SECONDS))
        trees = [plug.parse_type(t) for _, t in st.fn["params"]]
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                made = shared.java_files(st, text, work)
                edges = [", ".join(plain(v, t) for v, t in zip(c, trees)) for c in fixed(trees, text, near or None)]
            except langtest.Unreadable:
                return shared.open_("the method cannot be called by the test program of the Java plug-in")
            if made is None:
                return shared.open_("the test program of the Java plug-in does not have the form the JQF adapter was written for")
            head, prefix, compile_, start = made
            fill = dict(shared.java_literals(text), package=head, each=self.EACH, near=near, inputs=shared.java_table(st, self.decoder),
                        edges=", ".join("{%s}" % e for e in edges))
            for name, body in (("ApFuzz", TARGET % fill), ("ApStart", START % {"seed": self.SEED})):
                with open(os.path.join(work, name + ".java"), "w", encoding="utf-8") as fh:
                    fh.write(body)
            # ApStart apart from the rest: only the classes in `tested` go through JQF's class loader
            tested, outer = os.path.join(work, "tested"), os.path.join(work, "outer")
            os.mkdir(tested), os.mkdir(outer)
            env = st.lang.environment(work)
            path = os.pathsep.join(jars)
            at = compile_.index("-d")
            for into, files in ((tested, compile_[at + 2:] + [os.path.join(work, "ApFuzz.java")]), (outer, [os.path.join(work, "ApStart.java")])):
                r, why = jpf.run(compile_[:at] + ["-cp", path, "-d", into] + files, 180, work, env)
                if r is None or r.returncode != 0:
                    return shared.open_("the JQF test program could not be compiled: %s" % (why or shared.last_words(r)))
            own = [prefix.replace(".", "/") + t for t in plug.Java.layout(text)[1]]
            argv = start[:start.index("-cp")] + [
                "-Djanala.excludes=", "-Djanala.includes=" + ",".join(own), "-Djanala.conf=" + os.path.join(work, "none"),
                "-Djqf.ei.QUIET_MODE=true", "-Duser.home=" + work, "-Djava.io.tmpdir=" + work, "-cp", outer + os.pathsep + path, "ApStart",
                os.path.join(work, "result.json"), tested, prefix + "ApFuzz"]
            r, why = jpf.run(argv + [str(runs), str(seconds), os.path.join(work, "zest")], seconds + 60, work, env)
            got = shared.read(work)
            wrong = self.trouble("JQF", r, why, got)
            if wrong:
                return wrong
            if got.get("failure"):
                return shared.reproduced("JQF", st, text, func, spec, shared.candidates(got["failure"]), got["failure"]["outcome"])
            got["late"] = got["tried"] < runs
            how = "Doubles were finite, strings at most 12 characters, lists at most 8 elements"
            if near:
                how += ", integers within %d of zero, because a call with a larger one did not return within %d seconds" % (near, self.EACH)
            answer = shared.verdict("JQF", st, spec, got, runs, seconds, how)
            os.remove(os.path.join(work, "result.json"))
            limit = self.EDGE_EACH * 10
            r, why = jpf.run(argv + ["edges"], limit, work, env)
            got = shared.read(work)
        who = "the fixed list of small and extreme values that AnyProof runs beside JQF"
        if got and got.get("failure"):
            return shared.reproduced(who, st, text, func, spec, shared.candidates(got["failure"]), got["failure"]["outcome"])
        if answer["status"] != "tested_no_violation":
            return answer
        if r is None or got is None or got.get("hung"):
            said = "Of the fixed list of small and extreme values run beside JQF not all returned in time"
        elif got.get("error") or r.returncode != 0 or got.get("flaky"):
            return shared.open_("%s did not complete: %s" % (who, got.get("error") or shared.last_words(r) if not got.get("flaky") else "not the same answer twice"))
        else:
            answer["extremes"] = got["full"]
            said = "Beside these, %d of %d fixed combinations of small and extreme values satisfied the requires clauses and passed" % (
                got["full"], got["tried"])
        answer["reason"] = answer["reason"].replace(". Not a proof", ". %s. Not a proof" % said)
        return answer

    def trouble(self, tool, r, why, got):
        """What is wrong with the run itself, or None."""
        if got and got.get("hung"):
            return dict(shared.hung(tool, got, self.EACH), again=True)
        if r is None:
            return shared.open_("the %s run %s" % (tool, why))
        if got is None:
            return shared.open_("the %s run ended without a result (exit status %d): %s" % (tool, r.returncode, shared.last_words(r)))
        if got.get("error") or r.returncode != 0:
            return shared.open_("the %s run did not complete: %s" % (tool, got.get("error") or "exit status %d" % r.returncode))
        return None


BACKEND = Jqf()
