"""Jazzer: coverage-guided fuzzing of a Java method against its written contract.

The test program is the one of jqwik.py (the harness of the Java language plug-in, whose table of inputs
is replaced by the current input), with a fuzz target in place of the jqwik property. The target decodes
the fuzzer's bytes with Jazzer's FuzzedDataProvider into values of the declared parameter types, runs one
step of that harness, and throws only when the step showed a failure of the contract. What an input, a
clause, an exception and a refused file mean, and what is counted as tested, is written in jqwik.py.

Only the classes of the user's file are instrumented for coverage. Jazzer's bug detectors (regular
expression injection, reflection, ...) are switched off: they throw inside the method for reasons that are
no part of the contract. They are listed from the jar itself, so a new release's detectors are off too.

A failure ends the run. The failing bytes are minimised by the fuzzer (`-minimize_crash=1`), and the input
of the smallest failing bytes is run again alone, in a new process, by the language plug-in's own test
program; if that does not fail, the input that failed first is tried. Only then is it reported.
"""
import json
import os
import re
import signal
import subprocess
import tempfile
import zipfile

from .. import procs, backends, langtest
from ..langplugins import java as plug
from . import jqwik as shared

TARGET = r"""%(package)s
import com.code_intelligence.jazzer.api.FuzzedDataProvider;
import java.util.List;

public class ApFuzz {
    static final long[] INTS = {%(ints)s};
    static final String[] WORDS = {%(words)s};
    static final String FILE = System.getenv("ANYPROOF_JAZZER_FILE");
    static final boolean SHRINKING = System.getenv("ANYPROOF_JAZZER_SHRINKING") != null;
    interface One { Object make(FuzzedDataProvider d); }
    static final class Violation extends RuntimeException { Violation(String s) { super(s); } }

    public static void fuzzerInitialize() {
        System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));
        if (!SHRINKING) ApRun.watch(FILE, %(each)d);
    }

    public static void fuzzerTearDown() { if (!SHRINKING) ApRun.write(FILE, null, null); }

    public static void fuzzerTestOneInput(FuzzedDataProvider d) {
        if (ApRun.step(new Object[]{%(inputs)s}) == 3) {
            ApRun.write(FILE, null, null);
            throw new Violation("the contract is violated");
        }
    }

    static Object ints(FuzzedDataProvider d, boolean wide) {
        long v;
        switch (d.consumeInt(0, 3)) {
            case 0: v = d.consumeInt(-10, 10); break;
            case 1: v = d.pickValue(INTS); if (!wide && v != (int) v) v = d.consumeInt(); break;
            default: v = wide ? d.consumeLong() : d.consumeInt();
        }
        if (wide) return Long.valueOf(v);
        return Integer.valueOf((int) v);
    }
    static Object bools(FuzzedDataProvider d) { return d.consumeBoolean(); }
    static Object doubles(FuzzedDataProvider d) { return d.consumeBoolean() ? d.consumeInt(-1000, 1000) / 8.0 : d.consumeRegularDouble(); }
    static Object strings(FuzzedDataProvider d) { return d.consumeInt(0, 7) == 1 ? d.pickValue(WORDS) : d.consumeString(12); }
    @SuppressWarnings({"unchecked", "rawtypes"})
    static Object lists(FuzzedDataProvider d, boolean ordered, One of) {
        java.util.ArrayList<Object> l = new java.util.ArrayList<>();
        for (int n = d.consumeInt(0, 12); n > 0; n--) l.add(of.make(d));
        if (ordered && d.consumeInt(0, 3) == 1) java.util.Collections.sort((List) l);
        return java.util.Collections.unmodifiableList(l);
    }
}
"""


def group(argv, seconds, work, env):
    """Like shared.run, in a process group of its own: minimising starts further processes, and none of
    them is left running."""
    try:
        p = procs.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                             errors="replace", cwd=work, env=env, start_new_session=True)
    except OSError as e:
        return None, "could not run: %s" % e
    try:
        out, err = p.communicate(timeout=seconds)
        return subprocess.CompletedProcess(argv, p.returncode, out, err), None
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except OSError:
            pass
        p.communicate()
        return None, "did not finish in %d seconds" % seconds


class Jazzer(backends.Backend):
    name, langs, method, adapter = "jazzer", ("java",), backends.TESTING, True
    executes_code = True
    trust = ("fuzzed inputs only: bytes chosen by Jazzer's coverage feedback and decoded to the declared parameter types "
             "(finite doubles, strings of at most 12 characters, lists of at most 12 elements), the requires clauses used "
             "as a filter, the clauses evaluated with exact integers on what the real method did; a passing run says "
             "nothing about other inputs")
    install = ("jazzer_standalone.jar of the release archive of github.com/CodeIntelligenceTesting/jazzer, in "
               "$ANYPROOF_TOOLS/jazzer/release")
    RUNS, SECONDS, EACH, SHRINK_SECONDS, SEED = 200000, 10, 10, 10, 20261227
    _found = {}

    @staticmethod
    def jar():
        places = [os.environ.get("ANYPROOF_JAZZER_JAR")]
        for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
            places += [base and os.path.join(base, "jazzer", d, "jazzer_standalone.jar") for d in ("release", "")]
        return next((p for p in places if p and os.path.isfile(p)), None)

    def detect(self):
        jar = self.jar()
        if not jar or not backends.find_tool("java") or not backends.find_tool("javac"):
            return None
        if jar not in self._found:
            r, _ = shared.run([backends.find_tool("java"), "-cp", jar, "com.code_intelligence.jazzer.Jazzer", "--version"], 60,
                              None, plug.LANGUAGE.environment(""))
            m = re.search(r"Jazzer v?(\d[\w.\-]*)", r.stdout + r.stderr) if r else None
            self._found[jar] = "Jazzer " + m.group(1) if m else ""
        return self._found[jar] or None

    @staticmethod
    def detectors(jar):
        """The classes of the jar whose hooks throw findings of Jazzer's own."""
        with zipfile.ZipFile(jar) as z:
            return [n[:-6].replace("/", ".") for n in z.namelist()
                    if re.match(r"com/code_intelligence/jazzer/sanitizers/\w+\.class$", n)]

    def decoder(self, tree, d="d"):
        if isinstance(tree, str):
            return {"int": "ints(%s, %s)" % (d, "true" if tree in ("long", "Long") else "false"), "bool": "bools(%s)" % d,
                    "float": "doubles(%s)" % d, "str": "strings(%s)" % d}[plug.SCALARS[tree]]
        ordered = isinstance(tree[-1], str) and plug.SCALARS[tree[-1]] != "bool"
        inner = d + "x"
        return "lists(%s, %s, %s -> %s)" % (d, "true" if ordered else "false", inner, self.decoder(tree[-1], inner))

    def check(self, text, lang, func, spec, options):
        jar = self.jar()
        if lang != "java" or not jar:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        runs, seconds = int(options.get("runs", self.RUNS)), int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                made = shared.java_files(st, text, work)
            except langtest.Unreadable:
                return None
            if made is None:
                return shared.open_("the test program of the Java plug-in does not have the form the Jazzer adapter was written for")
            head, prefix, compile_, start = made
            with open(os.path.join(work, "ApFuzz.java"), "w", encoding="utf-8") as fh:
                fh.write(TARGET % dict(shared.java_literals(text), package=head, each=self.EACH,
                                       inputs=shared.java_table(st, self.decoder)))
            path = os.pathsep.join([work, jar])
            env = st.lang.environment(work)
            r, why = shared.run(compile_[:1] + ["-cp", path] + compile_[1:] + [os.path.join(work, "ApFuzz.java")], 180, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the Jazzer test program could not be compiled: %s" % (why or shared.last_words(r)))
            own = [prefix + t for t in plug.Java.layout(text)[1]]
            bytes_ = os.path.join(work, "failing")
            argv = start[:start.index("-cp")] + ["-XX:+EnableDynamicAgentLoading", "-Djava.io.tmpdir=" + work, "-cp", path,
                                                 "com.code_intelligence.jazzer.Jazzer", "--target_class=" + prefix + "ApFuzz",
                                                 "--instrumentation_includes=" + ":".join(p for t in own for p in (t, t + "$**")),
                                                 "--disabled_hooks=" + ":".join(self.detectors(jar)),
                                                 "--reproducer_path=" + work, "-artifact_prefix=" + os.path.join(work, ""),
                                                 "-seed=%d" % self.SEED, "-timeout=%d" % (self.EACH + 20), "-rss_limit_mb=4096"]
            env["ANYPROOF_JAZZER_FILE"] = os.path.join(work, "result.json")
            r, why = group(argv + ["-runs=%d" % runs, "-max_total_time=%d" % seconds, "-exact_artifact_path=" + bytes_],
                           seconds + 60, work, env)
            got = shared.read(work)
            f = got and got.get("failure")
            if r is not None and f and os.path.isfile(bytes_):
                env.update(ANYPROOF_JAZZER_FILE=os.path.join(work, "small.json"), ANYPROOF_JAZZER_SHRINKING="1")
                group(argv + ["-minimize_crash=1", "-runs=20000", "-max_total_time=3", bytes_],
                      int(options.get("shrink_seconds", self.SHRINK_SECONDS)), work, env)
                try:            # what the last failing, and so the smallest, process wrote; nothing if none did
                    with open(os.path.join(work, "small.json"), encoding="utf-8") as fh:
                        f = dict(f, inputs=json.loads(fh.read())["failure"]["inputs"])
                except (OSError, ValueError, KeyError):
                    pass
        if r is None:
            return shared.open_("the Jazzer run %s" % why)
        if got is None:
            return shared.open_("the Jazzer run ended without a result (exit status %d): %s" % (r.returncode, shared.last_words(r)))
        if got.get("hung"):
            return shared.hung("Jazzer", got, self.EACH)
        if f:
            return shared.reproduced("Jazzer", st, text, func, spec, shared.candidates(f), f["outcome"])
        if r.returncode != 0:
            return shared.open_("the Jazzer run did not complete (exit status %d): %s" % (r.returncode, shared.last_words(r)))
        got["late"] = got["tried"] < runs
        return shared.verdict("Jazzer", st, spec, got, runs, seconds,
                              "Doubles were finite, strings at most 12 characters, lists at most 12 elements")


BACKEND = Jazzer()
