"""Java PathFinder (jpf-core): a Java method run on every combination of a stated set of inputs.

JPF is a Java virtual machine that explores a program: at each `Verify.getInt(0, n)` it continues with every
one of the values and goes back for the next. jpf-core has no symbolic values, so it covers the inputs it is
given and no others. For each parameter this adapter writes a list of values (`columns`); JPF runs the method on
every combination, and the answer names the lists. That is a bounded result about those inputs, never a proof.

The judging is that of the Java language plug-in: its `apOne` checks `requires`, calls the real method, judges
what it threw and evaluates every `ensures` clause. What an input, a clause, an exception and a refused file
mean is written in jqwik.py and langplugins/java.py.

JPF 8.0 is not a complete Java virtual machine: it reads Java 8 class files and replaces parts of the library by
models, some of them wrong (a `reduce` on a stream ends in a NoSuchMethodError). Therefore
  - the same combinations are run by the ordinary Java virtual machine too, and any difference between the two
    is inconclusive, or a failure if the real method failed;
  - an error of linking inside JPF is inconclusive, and a file that catches such errors is not sent;
  - a pass needs one line of JPF's output for every combination, and JPF's own "no errors detected".
"""
import itertools
import json
import os
import re
import subprocess
import tempfile

from .. import backends, langtest, procs
from ..langplugins import java as plug
from . import jqwik as shared

# A file that could tell that it is run by a test program (its callers on the stack, a property of the virtual
# machine, a class of the tool), or that hides a word from the plug-in's patterns behind a unicode escape.
AWARE = re.compile(r"\\u+00[0-7][0-9a-fA-F]|\bgetStackTrace\b|\bStackWalker\b|\bStackTraceElement\b|\bBoolean\s*\.\s*getBoolean\b|"
                   r"\b(?:Integer\s*\.\s*getInteger|Long\s*\.\s*getLong)\b|\bgov\s*\.\s*nasa\b|\bedu\s*\.\s*berkeley\b|\bjanala\b|"
                   r"\borg\s*\.\s*junit\b|\bcom\s*\.\s*pholser\b")
CATCHES = re.compile(r"\bcatch\s*\([^)]*\b(?:Throwable|\w*Error)\b")
MOST = 2000                 # combinations
NEAR = (None, 2 ** 17, 64)  # integers stay within the next of these after a run that did not end

DECLINED = "            if (apWhy == null) return 2;\n"
PICK = r"""%(package)s
final class ApPick {
    static int[] now;
    static String threw = "-";
    static Object[] args() { return new Object[]{%(calls)s}; }
%(tables)s
    /** One line for the current combination: its numbers, the answer of apOne, the clauses that held. */
    static String row() {
        threw = "-";
        java.util.Arrays.fill(ApMain.apHeldNow, 0);
        int r = ApMain.apOne(0);
        StringBuilder b = new StringBuilder("AP");
        for (int k = 0; k < now.length; k++) b.append(k == 0 ? ' ' : ',').append(now[k]);
        b.append(' ').append(r).append(" h");
        if (r == 1) for (int k = 0; k < ApMain.apHeldNow.length; k++) b.append(ApMain.apHeldNow[k]);
        return b.append(' ').append(r == 3 ? ApMain.apClause : 0).append(' ').append(r == 2 ? threw : "-").toString();
    }
}
"""
JPF_MAIN = r"""%(package)s
public class ApJpf {
    public static void main(String[] a) {
        int[] n = new int[]{%(sizes)s};
        int[] now = new int[n.length];
        for (int k = 0; k < n.length; k++) now[k] = gov.nasa.jpf.vm.Verify.getInt(0, n[k] - 1);
        ApPick.now = now;
        System.out.println(ApPick.row());
    }
}
"""
REAL_MAIN = r"""%(package)s
public class ApReal {
    public static void main(String[] a) {
        int[] n = new int[]{%(sizes)s};
        int[] now = new int[n.length];
        while (true) {
            ApPick.now = now;
            System.out.println(ApPick.row());
            int k = n.length - 1;
            while (k >= 0 && ++now[k] == n[k]) now[k--] = 0;
            if (k < 0) break;
        }
        Runtime.getRuntime().halt(0);
    }
}
"""


# ------------------------------------------------------------------ the inputs

def distinct(values):
    seen, out = set(), []
    for v in values:
        if repr(v) not in seen:
            seen.add(repr(v))
            out.append(v)
    return out


def written(text):
    """Integers written in the file, each with its neighbours and its negative."""
    out = []
    for x in re.findall(r"(?<![\w.])\d{1,19}(?=[lL]?(?![\w.]))", text):
        out += [int(x), int(x) + 1, int(x) - 1, -int(x)]
    return distinct(out)


def column(tree, level, text, small):
    """Values for a parameter of this type; the higher the level the fewer."""
    if isinstance(tree, str):
        kind = plug.SCALARS[tree]
        if kind == "bool":
            return [False, True]
        if kind == "int":
            lo, hi = -2 ** plug.RANGE[tree], 2 ** plug.RANGE[tree] - 1
            found = [v for v in written(text) if v not in (0, 1, -1)]
            got = [[0, 1, -1, 2, -2] + list(range(3, 33)) + list(range(-3, -17, -1)) + found[:40]
                   + [lo, hi, lo + 1, hi - 1, 2 ** 15, 2 ** 16, -2 ** 15, 46340, 46341, -46341, hi // 2, hi // 2 + 1],
                   [0, 1, -1, 2, -2, 3, -3, 5, 7, 10, -10] + found[:8] + [lo, hi, lo + 1, hi - 1],
                   [0, 1, -1, 2, -2, 3] + found[:3] + [lo, hi], [0, 1, -1, lo, hi], [0, lo, hi]][level]
            if small:
                got = [v for v in got if abs(v) <= small] + [1, -1]
            return distinct(v for v in got if lo <= v <= hi)
        if kind == "float":
            top = 1.7976931348623157e308
            return [[0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 3.0, 10.0, 0.1, 1e10, -1e10, 2.0 ** 53, 1e-10, top, -top, 5e-324],
                    [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, 0.1, top, -top, 5e-324], [0.0, 1.0, -1.0, 0.5, top], [0.0, 1.0, -1.5], [0.0, 1.5]][level]
        found = [w for w in shared.words(text) if w]
        pairs = ["".join(p) for n in range(3) for p in itertools.product("ab0 ", repeat=n)]
        return distinct([pairs + ["A", "\u00e9", "abc", "aba", "aab", "a b", "10", "-1"] + found[:8],
                         ["", "a", "b", "ab", "ba", "aa", "0", " ", "A", "\u00e9"] + found[:3],
                         ["", "a", "ab", "ba"] + found[:1], ["", "a", "ab"], ["", "ab"]][level])
    of = column(tree[-1], min(4, max(3, level + 2)), text, small)
    every = lambda xs, n: [list(p) for k in range(n + 1) for p in itertools.product(xs, repeat=k)]
    last, first = of[-1], of[0]
    if level < 2:
        long_ = [[of[k % len(of)] for k in range(5)], [first] * 4]
        if isinstance(tree[-1], str) and plug.SCALARS[tree[-1]] == "int":
            long_ += [[1, 2, 3, 4, 5, 6], [6, 5, 4, 3, 2, 1], [3, 1, 2, 3]]
        return distinct(every(of[:5], 3 if level == 0 else 2) + long_)
    if level == 2:
        return distinct(every(of, 1) + every(of[:3], 2) + [[last, last]])
    if level == 3:
        return distinct([[], [first], [last], [of[len(of) // 2]], [first, last], [last, first], [last, last]])
    return distinct([[], [last], [last, first]])


def columns(trees, text, small, most):
    """One list of values for each parameter, with at most `most` combinations, or None."""
    for level in range(5):
        got = [column(t, level, text, small) for t in trees]
        size = 1
        for c in got:
            size *= len(c)
        if size <= most:
            return got, size
    return None, 0


def described(name, tree, values):
    shown = json.dumps(values)
    if len(shown) <= 90:
        return "%s: %s" % (name, shown[1:-1])
    if isinstance(tree, str) and plug.SCALARS[tree] in ("int", "float"):
        return "%s: %d values, the smallest %s and the largest %s" % (name, len(values), min(values), max(values))
    return "%s: %d %s of length at most %d" % (name, len(values), "strings" if tree == "String" else "sequences", max(map(len, values)))


def fresh(v, tree):
    """The Java expression for a value; every string a new object, as two callers would pass them."""
    if tree == "String":
        return "new String(%s)" % plug.string_literal(v)
    if isinstance(tree, str):
        return plug.value(v, tree)
    items = ", ".join(fresh(x, tree[-1]) for x in v)
    if tree[0] == "arr":
        return "new %s{%s}" % (plug.type_text(tree), items)
    return "ApH.list(new Object[]{%s})" % items


def tables(trees, values):
    """Java methods `v<i>(int)`: parts of 100 values, since one method holds at most 64 KB of code."""
    out = []
    for i, (t, column_) in enumerate(zip(trees, values)):
        parts = range(0, len(column_), 100)
        for k in parts:
            out.append("    static Object v%d_%d(int i) {\n        switch (i) {\n%s            default: throw new Error();\n        }\n    }\n" % (
                i, k // 100, "".join("            case %d: return %s;\n" % (k + j, fresh(v, t)) for j, v in enumerate(column_[k:k + 100]))))
        out.append("    static Object v%d(int i) {\n        switch (i / 100) {\n%s            default: throw new Error();\n        }\n    }\n" % (
            i, "".join("            case %d: return v%d_%d(i);\n" % (k // 100, i, k // 100) for k in parts)))
    return "".join(out)


def run(argv, seconds, work, env):
    try:
        return procs.run(argv, seconds, cwd=work, env=env), None
    except subprocess.TimeoutExpired:
        return None, "did not finish in %d seconds" % seconds
    except (OSError, UnicodeDecodeError) as e:
        return None, "could not run: %s" % e


def rows(out):
    """{combination: (answer, held, clause, what was thrown)}; None when a combination is there twice."""
    got = {}
    for m in re.finditer(r"^AP ([\d,]+) ([0-3]) h([01]*) (-?\d+) (\S+)$", out, re.M):
        key = tuple(int(x) for x in m.group(1).split(","))
        if key in got:
            return None
        got[key] = (int(m.group(2)), m.group(3), int(m.group(4)), m.group(5))
    return got


class Jpf(backends.Backend):
    name, langs, method, adapter = "jpf", ("java",), backends.BOUNDED, True
    executes_code = True
    trust = ("Java PathFinder 8.0's virtual machine on every combination of the listed input values and on no other input, the "
             "clauses evaluated with exact integers on what the real method did, each answer compared with that of the ordinary "
             "Java virtual machine")
    install = ("tag JPF-8.0 of github.com/javapathfinder/jpf-core built with `ant build` under a Java 8 JDK, in "
               "$ANYPROOF_TOOLS/jpf/build, that JDK in $ANYPROOF_TOOLS/jpf/jdk8")
    SECONDS, REAL_SECONDS = 60, 10

    @staticmethod
    def home():
        """The folder with build/ and jdk8/, or None."""
        for d in (os.environ.get("ANYPROOF_JPF"), *(base and os.path.join(base, "jpf") for base in (
                os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")))):
            if d and all(os.path.isfile(os.path.join(d, *p)) for p in (
                    ("build", "build", "RunJPF.jar"), ("build", "build", "jpf-classes.jar"), ("build", "jpf.properties"),
                    ("jdk8", "bin", "java"), ("jdk8", "bin", "javac"))):
                return d
        return None

    def detect(self):
        d = self.home()
        if not d or not backends.find_tool("java") or not backends.find_tool("javac"):
            return None
        with tempfile.TemporaryDirectory() as work:         # it says its version only when it starts
            r, _ = run(self.jpf(d, work, os.path.join(d, "build", "build", "examples")) + ["HelloWorld"], 60, work, self.environment(d, work))
        m = re.search(r"core system v(\d[\w.]*)", r.stdout) if r else None
        return "Java PathFinder " + m.group(1) if m else None

    @staticmethod
    def environment(d, work):
        env = plug.LANGUAGE.environment(work)
        for k in ("JPF_HOME", "JVM_FLAGS"):
            env.pop(k, None)
        env["JAVA_HOME"] = os.path.join(d, "jdk8")
        return env

    @staticmethod
    def jpf(d, work, classes=None):
        # user.home: no ~/.jpf/site.properties of the user changes the run
        return [os.path.join(d, "jdk8", "bin", "java"), "-Xmx2g", "-Xss8m", "-XX:+UseSerialGC", "-Duser.home=" + work,
                "-jar", os.path.join(d, "build", "build", "RunJPF.jar"), "+classpath=" + (classes or os.path.join(work, "eight")),
                "+vm.enable_assertions=*", "+search.multiple_errors=false"]

    def check(self, text, lang, func, spec, options):
        d = self.home()
        if lang != "java" or not d or AWARE.search(text) or CATCHES.search(text):
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        trees = [plug.parse_type(t) for _, t in st.fn["params"]]
        why = before = None
        for small in NEAR:
            values, size = columns(trees, text, small, int(options.get("combinations", MOST)))
            if values is None:
                return shared.open_("the method has too many parameters to run every combination of even a few values of each")
            if values == before:            # no integers that could be smaller
                break
            before = values
            with tempfile.TemporaryDirectory() as work:
                got, why = self.explore(d, os.path.realpath(work), st, text, func, spec, trees, values, size, small, options)
            if got is not None:
                return got
        return shared.open_(why)

    def explore(self, d, work, st, text, func, spec, trees, values, size, small, options):
        """(result, None), or (None, why) when a run did not end and smaller integers may do."""
        try:
            unit = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
            table = tables(trees, values)
        except langtest.Unreadable:
            return shared.open_("the method cannot be called by the test program of the Java plug-in"), None
        nowhere = "java.io.OutputStream.nullOutputStream()"         # not in Java 8; that `main` is not used here
        light = "super(null, null, false, false);"                  # a constructor that JPF's Throwable does not have
        if any(unit.count(x) != 1 for x in (shared.EMPTY_TABLE, DECLINED, nowhere, light)):
            return shared.open_("the test program of the Java plug-in does not have the form the JPF adapter was written for"), None
        unit = unit.replace(shared.EMPTY_TABLE, "    static Object[] apCase(int apI) { return ApPick.args(); }\n").replace(
            DECLINED, "            if (apWhy == null) { ApPick.threw = apT.getClass().getName(); return 2; }\n").replace(
            nowhere, "new java.io.ByteArrayOutputStream()").replace(light, "super();")
        path = os.path.join(work, st.lang.file)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(unit)
        (compile_, _), (start, _) = st.lang.command(path, work)
        package = plug.Java.layout(text)[0]
        fill = {"package": "package %s;\n" % package if package else "", "sizes": ", ".join(str(len(c)) for c in values),
                "calls": ", ".join("v%d(now[%d])" % (i, i) for i in range(len(trees))), "tables": table}
        for name, body in (("ApPick", PICK), ("ApJpf", JPF_MAIN), ("ApReal", REAL_MAIN)):
            with open(os.path.join(work, name + ".java"), "w", encoding="utf-8") as fh:
                fh.write(body % fill)
        files = compile_[compile_.index("-d") + 2:] + [os.path.join(work, "ApPick.java")]
        eight, real = os.path.join(work, "eight"), os.path.join(work, "real")
        os.mkdir(eight), os.mkdir(real)
        options_ = ["-nowarn", "-proc:none", "-encoding", "UTF-8"]
        env, prefix = self.environment(d, work), package + "." if package else ""
        r, why = run([backends.find_tool("javac"), "-Xlint:none"] + options_ + ["-d", real] + files + [os.path.join(work, "ApReal.java")],
                     180, work, st.lang.environment(work))
        if r is None or r.returncode != 0:
            return shared.open_("the test program could not be compiled: %s" % (why or shared.last_words(r))), None
        r, why = run([os.path.join(d, "jdk8", "bin", "javac")] + options_ + [
            "-cp", os.path.join(d, "build", "build", "jpf-classes.jar"), "-d", eight] + files + [os.path.join(work, "ApJpf.java")], 180, work, env)
        if r is None or r.returncode != 0:
            return shared.open_("the test program could not be compiled as Java 8, the newest version JPF 8.0 runs: %s"
                                % (why or shared.last_words(r))), None
        every = list(itertools.product(*[range(len(c)) for c in values]))
        case = lambda key: [c[k] for c, k in zip(values, key)]
        show = lambda key: json.dumps(dict(zip(st.params, case(key))))[:300]

        limit = int(options.get("real_seconds", self.REAL_SECONDS))
        r, why = run(start[:start.index("-cp")] + ["-cp", real, prefix + "ApReal"], limit, work, st.lang.environment(work))
        if r is None:
            return None, "the method did not return on all of the %d combinations within %d seconds on the ordinary Java virtual machine" % (size, limit)
        truth = rows(r.stdout)
        if r.returncode != 0 or truth is None or sorted(truth) != every:
            return shared.open_("the run on the ordinary Java virtual machine beside JPF ended early (exit status %d): %s"
                                % (r.returncode, shared.last_words(r))), None
        failing = [k for k in every if truth[k][0] == 3]
        seconds = int(options.get("seconds", self.SECONDS))
        if failing:                         # a failure is known; JPF is only asked whether it shows it too
            seconds = min(seconds, 20)
        r, why = run(self.jpf(d, work) + [prefix + "ApJpf"], seconds, work, env)
        seen = (rows(r.stdout) or {}) if r else {}
        found = [k for k in every if seen.get(k, (0,))[0] == 3]
        if found:
            both = [k for k in found if k in failing] or found
            return shared.reproduced("Java PathFinder", st, text, func, spec, [case(k) for k in both[:2]], "a broken contract"), None
        if failing:
            return shared.reproduced("the ordinary Java virtual machine, on the inputs made for JPF (JPF did not show it)", st, text, func,
                                     spec, [case(k) for k in failing[:2]], "a broken contract"), None
        if r is None:
            return None, "the JPF run on %d combinations %s" % (size, why)
        said = re.search(r"={5,} results\s*\n(.*)", r.stdout)
        error = re.search(r"^error #1: (.*)$", r.stdout, re.M)
        if r.returncode != 0 or not said or said.group(1).strip() != "no errors detected" or sorted(seen) != every:
            return shared.open_("JPF did not complete the search (%d of %d combinations): %s" % (
                len(seen), size, error.group(1)[:200] if error else shared.last_words(r))), None
        for k in every:
            if seen[k] != truth[k]:
                return shared.open_("JPF and the ordinary Java virtual machine do not agree on %s (JPF: %s, the other: %s), so JPF's "
                                    "result says nothing about the method" % (show(k), self.words(seen[k]), self.words(truth[k]))), None
        return self.verdict(st, spec, trees, values, every, seen, small), None

    @staticmethod
    def words(row):
        return ("the requires clauses do not hold", "it returned, clauses that held: %s" % (row[1] or "none"),
                "it threw %s" % row[3], "it broke the contract")[row[0]]

    def verdict(self, st, spec, trees, values, every, seen, small):
        texts = spec.get("ensures", [])
        ran = [seen[k] for k in every if seen[k][0] == 1]
        unmet, declined = (sum(seen[k][0] == n for k in every) for n in (0, 2))
        full = sum("0" not in x[1] for x in ran)
        held = [sum(x[1][j] == "1" for x in ran) for j in range(len(texts))]
        apart = [form % n for n, form in (
            (unmet, "%d did not satisfy the requires clauses"),
            (declined, "%d were declined by the method, which threw an exception of its own"),
            (len(ran) - full, "on %d some ensures clause had no value (an index out of range, a division by zero)")) if n]
        never = [t for t, n in zip(texts, held) if not n]
        if ran and never:
            return shared.open_("an ensures clause had no value on any of the inputs, so the contract was not checked: %s" % "; ".join(never))
        if not full:
            return shared.open_("Java PathFinder ran %d combinations and none was both accepted by the requires clauses and evaluated: %s"
                                % (len(every), "; ".join(apart)))
        lists = "; ".join(described(p, t, c) for p, t, c in zip(st.params, trees, values))
        whole = all(t == "boolean" for t in trees)
        return {"status": "bounded_no_violation", "bound": "%d combinations of listed values" % len(every), "examples": full,
                "generated": len(every), "unmet": unmet, "declined": declined, "not_evaluated": len(ran) - full, "held": held,
                "values": dict(zip(st.params, values)), "every_input": whole,
                "within": "every value of the parameters" if whole and len(ran) == full else None,
                "reason": "bounded: Java PathFinder ran the real method on every one of the %d combinations of these values (%s). "
                          "%d satisfied the requires clauses%s, and none failed.%s%s %s This is not a proof" % (
                              len(every), lists, full, " and had every ensures clause evaluated and true" if texts else
                              " (the contract has no ensures clause, so nothing about the result was checked)",
                              " Of the others, %s." % "; ".join(apart) if apart else "",
                              " Integers were kept within %d of zero, because a run with larger ones did not end in time." % small if small else "",
                              "These are all the values the parameter types have, so no input was left out." if whole else
                              "Nothing is said about any other input.")}


BACKEND = Jpf()
