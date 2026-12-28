"""Property-based testing of a Java method where it stands in its project.

The harness of java_inputs builds every argument from numbers and texts. jqwik chooses those; the real compiled method is
run on them in one process, away from the project; what it threw is judged afterwards by the rules that also judge a rerun
of a verifier's counterexample (java_real), and a failure is reported only when it fails again alone in a process of its
own. A run without a failure is testing: it says nothing about other inputs."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

from . import classfile, java_project, procs, translate
from .java_inputs import Harness
from .java_project import No
from .java_real import Real, literal

SIZE, EXAMPLES, TRIES, SECONDS, EACH, SEED = 4, 1000, 20000, 15, 5, 20261227

DRIVE = r"""%(package)s
import java.util.*;
import net.jqwik.api.*;
import net.jqwik.api.lifecycle.*;
import org.junit.platform.engine.discovery.DiscoverySelectors;
import org.junit.platform.launcher.*;
import org.junit.platform.launcher.core.*;

public class AnyProofDrive {
    static final long[] INTS = {%(ints)s};
    static final String[] WORDS = {%(words)s};
    static final Map<String, String[]> SEEN = new LinkedHashMap<>();     // what was thrown and where: the shortest input, the trace
    static int full, stopped, tried;
    static long end;
    static volatile long since;
    static volatile Object[] now;

    static String shown(Object v) {
        if (v instanceof String) {
            StringBuilder b = new StringBuilder("\"");
            for (char c : ((String) v).toCharArray()) b.append(String.format("\\u%%04x", (int) c));
            return b.append('"').toString();
        }
        if (v instanceof Character) return String.valueOf((int) (Character) v);
        if (v instanceof Float) return "\"java.lang.Float.intBitsToFloat(" + Float.floatToRawIntBits((Float) v) + ")\"";
        if (v instanceof Double) return "\"java.lang.Double.longBitsToDouble(" + Double.doubleToRawLongBits((Double) v) + "L)\"";
        return String.valueOf(v);
    }
    static String shown(Object[] in) {
        StringJoiner b = new StringJoiner(", ", "[", "]");
        for (Object v : in) b.add(shown(v));
        return b.toString();
    }

    @Property(tries = %(tries)d, seed = "%(seed)d", maxDiscardRatio = 1000000, shrinking = ShrinkingMode.OFF, edgeCases = EdgeCasesMode.MIXIN)
    void drive(@ForAll("inputs") List<Object> list) {
        if (full >= %(wanted)d || SEEN.size() >= 40 || System.nanoTime() > end) return;
        Object[] in = list.toArray();
        tried++;
        now = in;
        since = System.nanoTime();
        try {
            AnyProofHarness.check(%(args)s);
            stopped++;
        } catch (Throwable t) {
            since = 0;
            StackTraceElement[] s = t.getStackTrace();
            if (t instanceof AssertionError && s.length > 0 && s[0].getClassName().equals("%(harness)s") && s[0].getLineNumber() == %(end)d) { full++; return; }
            StringBuilder b = new StringBuilder(t.getClass().getName());
            for (int i = 0; i < s.length && i < 60; i++) b.append('\n').append(s[i].getClassName()).append('|').append(s[i].getMethodName()).append('|').append(s[i].getLineNumber());
            String key = t.getClass().getName() + (s.length > 0 ? s[0].toString() + s[Math.min(1, s.length - 1)] + s[Math.min(2, s.length - 1)] : ""), text = shown(in);
            String[] old = SEEN.get(key);
            if (old == null || text.length() < old[0].length()) SEEN.put(key, new String[] {text, b.toString()});
        } finally { since = 0; }
    }

    @Provide
    Arbitrary<List<Object>> inputs() { return Combinators.combine(List.<Arbitrary<Object>>of(%(arbitraries)s)).as(l -> List.copyOf(l)); }

    static Arbitrary<Object> any(Arbitrary<?> a) { return a.map(x -> (Object) x); }
    static Arbitrary<Object> size(int most) { return any(Arbitraries.integers().between(0, most)); }
    static Arbitrary<Object> ints() {
        List<Object> near = new ArrayList<>();
        for (long v : INTS) if (v == (int) v) near.add((int) v);
        return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.integers().between(-10, 10))), Tuple.of(3, any(Arbitraries.integers())), Tuple.of(3, Arbitraries.of(near)));
    }
    static Arbitrary<Object> longs() {
        List<Object> near = new ArrayList<>();
        for (long v : INTS) near.add(v);
        return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.longs().between(-10, 10))), Tuple.of(3, any(Arbitraries.longs())), Tuple.of(3, Arbitraries.of(near)));
    }
    static Arbitrary<Object> chars() { return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.chars().range(' ', '~'))), Tuple.of(1, any(Arbitraries.chars().all()))); }
    static Arbitrary<Object> doubles() {
        return Arbitraries.frequencyOf(Tuple.of(2, any(Arbitraries.doubles().between(-100, 100).ofScale(3))), Tuple.of(2, any(Arbitraries.doubles())),
            Tuple.of(1, Arbitraries.of((Object) Double.NaN, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, -0.0, Double.MIN_VALUE)));
    }
    static Arbitrary<Object> floats() {
        return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.floats())), Tuple.of(1, Arbitraries.of((Object) Float.NaN, Float.POSITIVE_INFINITY, -0.0f)));
    }
    static Arbitrary<Object> strings() {
        return Arbitraries.frequencyOf(Tuple.of(4, any(Arbitraries.strings().withChars("ab0 9A-z.").ofMaxLength(%(size)d))),
            Tuple.of(2, any(Arbitraries.strings().ofMaxLength(%(size)d))), Tuple.of(2, any(Arbitraries.of(WORDS))));
    }

    static synchronized void write(String file, String error) {
        try {
            StringJoiner rows = new StringJoiner(", ", "[", "]");
            for (String[] r : new ArrayList<>(SEEN.values())) rows.add("[" + r[0] + ", " + shown(r[1]) + "]");
            java.nio.file.Files.write(java.nio.file.Path.of(file), ("{\"full\": " + full + ", \"stopped\": " + stopped + ", \"tried\": " + tried
                + ", \"error\": " + (error == null ? "null" : shown(error)) + ", \"seen\": " + rows + "}").getBytes(java.nio.charset.StandardCharsets.UTF_8));
        } catch (Throwable t) { }
        Runtime.getRuntime().halt(0);
    }

    public static void main(String[] args) {
        System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));
        Thread w = new Thread(() -> {
            while (true) {
                try { Thread.sleep(200); } catch (InterruptedException e) { return; }
                long s = since;
                if (s != 0 && System.nanoTime() - s > %(each)d * 1000000000L) write(args[0], "one call did not return within %(each)d seconds, on " + shown(now));
            }
        });
        w.setDaemon(true);
        w.start();
        end = System.nanoTime() + %(seconds)d * 1000000000L;
        String[] trouble = {null};
        int[] ran = {0};
        try {
            LauncherFactory.create().execute(LauncherDiscoveryRequestBuilder.request().selectors(DiscoverySelectors.selectClass(AnyProofDrive.class))
                .configurationParameter("jqwik.database", "").build(), new TestExecutionListener() {
                    @Override public void executionFinished(TestIdentifier id, org.junit.platform.engine.TestExecutionResult r) {
                        if (id.isTest()) ran[0]++;
                        r.getThrowable().ifPresent(t -> trouble[0] = String.valueOf(t));
                    }
                });
            if (ran[0] != 1 && trouble[0] == null) trouble[0] = "jqwik ran " + ran[0] + " properties and not one";
        } catch (Throwable t) { trouble[0] = String.valueOf(t); }
        write(args[0], trouble[0]);
    }
}
"""
MAKERS = {"I": "ints()", "J": "longs()", "C": "chars()", "D": "doubles()", "F": "floats()", "s": "strings()", "Z": "any(Arbitraries.of(true, false))",
          "B": "any(Arbitraries.bytes())", "S": "any(Arbitraries.shorts())"}
BOX = {"I": "Integer", "J": "Long", "C": "Character", "D": "Double", "F": "Float", "s": "String", "Z": "Boolean", "B": "Byte", "S": "Short"}


TAKE = r"""import java.nio.file.*;
public class Take { public static void main(String[] a) throws Exception {
    Path r = FileSystems.getFileSystem(java.net.URI.create("jrt:/")).getPath("/modules/java.base"), o = Path.of(a[0]);
    try (java.util.stream.Stream<Path> s = Files.walk(r.resolve("java"))) {
        for (Path p : (Iterable<Path>) s.filter(x -> x.toString().endsWith(".class"))::iterator) {
            Path t = o.resolve(r.relativize(p).toString());
            Files.createDirectories(t.getParent());
            Files.write(t, Files.readAllBytes(p));
        } } } }
"""


def jdk():
    """A folder with the class files of the JDK's java.* packages, only to read what a type of the library looks like."""
    javac = shutil.which("javac")
    st = os.stat(os.path.realpath(javac))
    place = os.path.join(java_project.home(), "jdk-" + hashlib.sha256(repr([os.path.realpath(javac), st.st_mtime_ns, TAKE]).encode()).hexdigest()[:16])
    if not os.path.isdir(place):
        work = tempfile.mkdtemp(prefix="new-", dir=java_project.home())
        try:
            with open(os.path.join(work, "Take.java"), "w", encoding="utf-8") as fh:
                fh.write(TAKE)
            r = procs.call(["java", os.path.join(work, "Take.java"), os.path.join(work, "all")], 90, text=True, errors="replace", cwd=work)
            if r.returncode:
                raise No("the class files of the JDK could not be read: %s" % r.stderr.strip()[-160:])
            try:
                os.rename(os.path.join(work, "all"), place)
            except OSError:
                pass            # another run was faster
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return [place]


class Testing(Real):
    def result(self, jars, constants, words):
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            h = Harness(self.m, self.path, self.package, self.spec, SIZE)
            if not h.b.params:
                raise No("the method takes nothing that could be varied")
            self.compile(h, work)
            why = self.harmful(h)
            if why:
                raise No("its code can reach %s" % why)
            got = self.run(h, work, jars, constants, words)
            if isinstance(got, str):
                return {"status": "inconclusive", "reason": got}
            return self.read(h, got, work)

    def run(self, h, work, jars, constants, words):
        most = {}           # how large a number may be that says how many elements there are, or which constant
        for x in h.b.lines:
            m = re.match(r"if \((\w+) < 0 \|\| \w+ (>=?) (\d+)\) return null;", x)
            if m:
                most[m[1]] = int(m[3]) - (m[2] == ">=")
        fill = dict(package="package %s;" % self.package if self.package else "", ints=", ".join("%dL" % v if v != -2 ** 63 else "Long.MIN_VALUE" for v in constants),
                    words=", ".join(literal("s", w) for w in words), tries=TRIES, seed=SEED, wanted=EXAMPLES, seconds=SECONDS, each=EACH, size=SIZE, end=h.end,
                    harness=h.name, args=", ".join("(%s) in[%d]" % (BOX[k], i) for i, (k, _) in enumerate(h.b.params)),
                    arbitraries=", ".join("size(%d)" % most[p] if p in most else MAKERS[k] for k, p in h.b.params))
        source, result, away = (os.path.join(work, x) for x in ("AnyProofDrive.java", "result.json", "away"))
        with open(source, "w", encoding="utf-8") as fh:
            fh.write(DRIVE % fill)
        places = [os.path.join(work, "drive"), h.classes, self.made.opened] + self.made.others + jars
        try:
            r = procs.call(["javac", "-proc:none", "-nowarn", "-encoding", "UTF-8", "-d", places[0], "-cp", os.pathsep.join(places[1:]), source], 90,
                           text=True, errors="replace")
            if r.returncode:
                return "the jqwik test program could not be compiled: %s" % (re.findall(r"error: (.*)", r.stderr) or ["no reason"])[0][:160]
            os.makedirs(away, exist_ok=True)
            r = procs.call(["java", "-ea", "-Xmx512m", "-Xss1m", "-Djava.awt.headless=true", "-Djava.io.tmpdir=" + away, "-Duser.home=" + away,
                            "-cp", os.pathsep.join(places), (self.package + "." if self.package else "") + "AnyProofDrive", result], SECONDS + 45, cwd=away,
                           text=True, errors="replace")
            with open(result, encoding="utf-8") as fh:
                got = json.load(fh)
        except subprocess.TimeoutExpired:
            return "the jqwik run did not end within %d seconds" % (SECONDS + 45)
        except (OSError, ValueError):
            return "the jqwik run ended without a result"
        return got

    def read(self, h, got, work):
        purposes, doubts = [], []
        about = {"assumed": list(h.b.said), "notes": list(self.made.notes), "examples": got["full"], "generated": got["tried"]}
        for row, trace in got["seen"]:
            values = {p: v for (_, p), v in zip(h.b.params, row)}
            rows = trace.split("\n")
            real = self.classified(h, [rows[0]] + [tuple(x.rsplit("|", 2)) for x in rows[1:]])
            if real[0] == "failed":
                real = self.judge(h, values, work)
            if real[0] == "failed":
                about["status"] = "potential_counterexample"
                about["reason"] = "found by jqwik" + (", given that " + "; ".join(h.b.said) if h.b.said else "")
                if self.m.flags & classfile.PRIVATE:
                    about["notes"].append("the method is private: its callers may never give this input")
                about["failures"] = [{"status": "potential_counterexample", "what": real[1], "line": real[3], "inputs": h.show(values, literal), "outcome": real[2],
                                      "reran": True, "clause": real[1].split(": ", 1)[1] if real[2] == "clause" else None,
                                      "reason": "found by jqwik, and the real compiled method failed on it again when it was run alone in a process of its own"}]
                return about
            (purposes if real[0] == "purpose" else doubts).append(real[1])
        if purposes:
            about["notes"].append("throws on purpose for some inputs: %s" % "; ".join(sorted(set(purposes))[:4]))
        no = lambda why: dict(about, status="inconclusive", reason=why)
        if got["error"]:
            return no("the jqwik run did not complete: %s" % got["error"][:300])
        if doubts:
            return no("jqwik saw a failure that was not repeated or not understood: %s" % doubts[0])
        if not got["full"]:
            return no("jqwik generated %d inputs and the method returned on none of them" % got["tried"])
        limits = "; ".join(h.b.said)
        return dict(about, status="tested_no_violation", reason="tested only: jqwik ran the real compiled method in its project and it returned on %d generated inputs without a "
                    "failure%s%s. Not a proof" % (got["full"], " and every ensures clause held on each" if self.spec.get("ensures") else
                                                  " (nothing about its result was stated or checked)", ", where " + limits if limits else ""))


def check(jars, path, text, name, line, spec, options, constants, words):
    """A result in the form of a backend's, or None when the written contract cannot be stated exactly."""
    spec = spec or {}
    if spec.get("raises") or spec.get("unparsed") or set(spec) - {"requires", "ensures", "raises", "unparsed"}:
        return None
    try:
        return Testing(path, text, name, line, spec, options or {}, jdk()).result(jars, constants, words)
    except translate.Untranslatable:
        return None
    except No as e:
        return {"status": "inconclusive", "reason": "jqwik was not asked: %s" % e}
    except (OSError, subprocess.TimeoutExpired) as e:
        return {"status": "inconclusive", "reason": "jqwik could not run: %s" % str(e)[:160]}
