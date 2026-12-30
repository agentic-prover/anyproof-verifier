"""JBMC on a method where it stands in its project.

The project's own classes are compiled (java_project), a harness in the method's package builds the inputs (java_inputs),
JBMC checks harness and method, and an input it reports is run on the real compiled method in a process of its own.

JBMC gives any value to a method that has no code and says nothing about it. So its list of executed steps
(--show-goto-symex-steps) is read: every method that a step calls must have code in a class file that JBMC was given.
A run in which one had none is never a pass. Nor is one of code that another build, call or machine changes (java_steady)."""
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

from . import backends, classfile, java_project, java_steady, procs, translate
from .java_inputs import PRIMITIVE, Harness
from .java_project import No
from .java_real import ON_PURPOSE, Real, literal

SIZES = ((4, 6), (2, 3))            # (elements of an input, rounds of a loop); the second when the first takes too long
DEPTH, TABLE = 3, 300               # objects inside objects; rounds of loops in static initialisers
SECONDS, WHOLE = 20, 75             # one run of JBMC, one method

# ---------------------------------------------------------------- the library that JBMC is given

JDK = ["java/lang/" + n for n in ("Math", "Iterable", "Comparable", "AutoCloseable", "Cloneable", "Appendable", "FunctionalInterface", "StrictMath",
                                  "Record", "Readable")] + [
    "java/io/" + n for n in ("IOException", "EOFException", "UncheckedIOException", "Closeable", "Flushable", "Serializable", "Reader", "Writer",
                             "StringReader", "StringWriter", "InputStream", "OutputStream", "ByteArrayInputStream", "ByteArrayOutputStream",
                             "FilterInputStream", "FilterOutputStream", "UnsupportedEncodingException")] + ["jdk/internal/util/ArraysSupport"]
TAKE = r"""import java.nio.file.*;
public class Take { public static void main(String[] a) throws Exception {
    Path r = FileSystems.getFileSystem(java.net.URI.create("jrt:/")).getPath("/modules/java.base"), o = Path.of(a[0]);
    java.util.List<Path> all = new java.util.ArrayList<>();
    for (String d : new String[] {"java/util", "java/util/function", "java/math"})
        try (DirectoryStream<Path> s = Files.newDirectoryStream(r.resolve(d), "*.class")) { for (Path p : s) all.add(p); }
    for (int i = 1; i < a.length; i++) { Path p = r.resolve(a[i] + ".class"); if (Files.exists(p)) all.add(p); }
    for (Path p : all) {
        Path t = o.resolve((p.endsWith("java/lang/Math.class") ? "first/" : "last/") + r.relativize(p));
        Files.createDirectories(t.getParent());
        Files.write(t, Files.readAllBytes(p));
    } } }
"""
COPY = """        if (from instanceof %s[] && to instanceof %s[]) {
            %s[] s = (%s[]) from, d = (%s[]) to;
            range(s.length, at, d.length, there, n);
            if (from == to && at < there) for (int i = n - 1; i >= 0; i--) d[there + i] = s[at + i];
            else for (int i = 0; i < n; i++) d[there + i] = s[at + i];
            return;
        }
"""
# JBMC's model of Pattern.compile drops every run in which the pattern is not plain text, so nothing was ever checked in a
# class with such a constant; here a pattern can be made, and what matches with it has no code (and is reported as such).
# System.arraycopy has no Java code; JBMC has no text equality of its own although its model library asks for one; and the
# JDK's range checks write their message in loops longer than any bound here, so the exception would never be seen
SOURCES = {"java/lang/System.java": """package java.lang;
public final class System {
    public static java.io.InputStream in;
    public static java.io.PrintStream out, err;
    public static native long currentTimeMillis();
    public static native long nanoTime();
    public static native int identityHashCode(Object o);
    public static native String getProperty(String s);
    public static native String getProperty(String s, String t);
    public static native String getenv(String s);
    public static native String lineSeparator();
    public static native void exit(int n);
    private static void range(int a, int at, int b, int there, int n) {
        if (at < 0 || there < 0 || n < 0 || at > a - n || there > b - n) throw new ArrayIndexOutOfBoundsException("arraycopy");
    }
    public static void arraycopy(Object from, int at, Object to, int there, int n) {
        if (from == null || to == null) throw new NullPointerException();
""" + "".join(COPY % ((t,) * 5) for t in list(PRIMITIVE.values()) + ["Object"]) + """        throw new ArrayStoreException("arraycopy");
    }
}
""", "jdk/internal/util/Preconditions.java": """package jdk.internal.util;
import java.util.List;
import java.util.function.BiFunction;
public class Preconditions {
    static final class Text implements BiFunction<String, List<Number>, StringIndexOutOfBoundsException> {
        public StringIndexOutOfBoundsException apply(String s, List<Number> l) { return new StringIndexOutOfBoundsException(); }
    }
    static final class Array implements BiFunction<String, List<Number>, ArrayIndexOutOfBoundsException> {
        public ArrayIndexOutOfBoundsException apply(String s, List<Number> l) { return new ArrayIndexOutOfBoundsException(); }
    }
    public static final BiFunction<String, List<Number>, StringIndexOutOfBoundsException> SIOOBE_FORMATTER = new Text();
    public static final BiFunction<String, List<Number>, ArrayIndexOutOfBoundsException> AIOOBE_FORMATTER = new Array();
    static RuntimeException out(BiFunction<String, List<Number>, ?> f) {
        return f == null ? new IndexOutOfBoundsException() : (RuntimeException) f.apply("range", null);
    }
    public static <X extends RuntimeException> int checkIndex(int i, int n, BiFunction<String, List<Number>, X> f) { if (i < 0 || i >= n) throw out(f); return i; }
    public static <X extends RuntimeException> int checkFromToIndex(int i, int j, int n, BiFunction<String, List<Number>, X> f) { if (i < 0 || i > j || j > n) throw out(f); return i; }
    public static <X extends RuntimeException> int checkFromIndexSize(int i, int k, int n, BiFunction<String, List<Number>, X> f) { if ((n | i | k) < 0 || k > n - i) throw out(f); return i; }
    public static <X extends RuntimeException> long checkIndex(long i, long n, BiFunction<String, List<Number>, X> f) { if (i < 0 || i >= n) throw out(f); return i; }
    public static <X extends RuntimeException> long checkFromToIndex(long i, long j, long n, BiFunction<String, List<Number>, X> f) { if (i < 0 || i > j || j > n) throw out(f); return i; }
    public static <X extends RuntimeException> long checkFromIndexSize(long i, long k, long n, BiFunction<String, List<Number>, X> f) { if ((n | i | k) < 0 || k > n - i) throw out(f); return i; }
}
""", "java/util/regex/Pattern.java": """package java.util.regex;
public final class Pattern implements java.io.Serializable {
    public static final int UNIX_LINES = 1, CASE_INSENSITIVE = 2, COMMENTS = 4, MULTILINE = 8, LITERAL = 16, DOTALL = 32, UNICODE_CASE = 64, CANON_EQ = 128,
        UNICODE_CHARACTER_CLASS = 256;
    private final String text;
    private final int flags;
    private Pattern(String s, int f) { if (s == null) throw new NullPointerException(); text = s; flags = f; syntax(s, f); }
    private static native void syntax(String s, int f);
    public static Pattern compile(String s) { return new Pattern(s, 0); }
    public static Pattern compile(String s, int f) { return new Pattern(s, f); }
    public String pattern() { return text; }
    public String toString() { return text; }
    public int flags() { return flags; }
    public native Matcher matcher(CharSequence s);
    public static native boolean matches(String p, CharSequence s);
    public native String[] split(CharSequence s, int n);
    public native String[] splitWithDelimiters(CharSequence s, int n);
    public native String[] split(CharSequence s);
    public static native String quote(String s);
    public native java.util.function.Predicate<String> asPredicate();
    public native java.util.function.Predicate<String> asMatchPredicate();
    public native java.util.stream.Stream<String> splitAsStream(CharSequence s);
}
""", "org/cprover/CProverString.java": """package org.cprover;
public final class CProverString {
    public static native char charAt(String s, int i);
    public static boolean equals(String a, String b) {
        if (a == null || b == null) return a == b;
        int n = a.length();
        if (n != b.length()) return false;
        for (int i = 0; i < n; i++) if (charAt(a, i) != charAt(b, i)) return false;
        return true;
    }
}
"""}


def models():
    """JBMC's own model of java.lang, an archive that is installed beside it."""
    exe = backends.find_tool("jbmc")
    d = os.path.dirname(os.path.realpath(exe)) if exe else ""
    for up in ("..", os.path.join("..", ".."), "."):
        for sub in ("lib", os.path.join("libexec", "lib"), os.path.join("usr", "lib"), "."):
            p = os.path.normpath(os.path.join(d, up, sub, "core-models.jar"))
            if os.path.isfile(p):
                return p
    return None


def library():
    """[places before JBMC's models, its models, the JDK's own java.util and java.math], made once for each JDK."""
    jar, javac = models(), shutil.which("javac")
    if not jar or not javac or not shutil.which("java"):
        raise No("JBMC's model library (core-models.jar) or a JDK was not found")
    import hashlib
    st = os.stat(os.path.realpath(javac))
    name = "library-" + hashlib.sha256(repr([os.path.realpath(javac), st.st_mtime_ns, sorted(SOURCES.items()), JDK, TAKE]).encode()).hexdigest()[:16]
    base = java_project.home()
    place = os.path.join(base, name)
    if not os.path.isdir(place):
        work = tempfile.mkdtemp(prefix="new-", dir=base)
        try:
            for f, body in dict(SOURCES, **{"Take.java": TAKE}).items():
                full = os.path.join(work, "src", f)
                os.makedirs(os.path.dirname(full), exist_ok=True)
                with open(full, "w", encoding="utf-8") as fh:
                    fh.write(body)
            src = os.path.join(work, "src")
            for cmd in (["java", os.path.join(src, "Take.java"), work] + JDK,
                        ["javac", "-g", "-nowarn", "--patch-module", "java.base=" + src, "-d", os.path.join(work, "first"),
                         os.path.join(src, "java", "lang", "System.java"), os.path.join(src, "jdk", "internal", "util", "Preconditions.java"),
                         os.path.join(src, "java", "util", "regex", "Pattern.java")],
                        ["javac", "-g", "-nowarn", "-d", os.path.join(work, "first"), os.path.join(src, "org", "cprover", "CProverString.java")]):
                r = procs.call(cmd, 90, text=True, errors="replace", cwd=work)
                if r.returncode:
                    raise No("the library for JBMC could not be prepared: %s" % (r.stderr.strip()[-160:]))
            try:
                os.rename(work, place)
            except OSError:
                pass
        except (OSError, subprocess.TimeoutExpired) as e:
            raise No("the library for JBMC could not be prepared: %s" % e)
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return [os.path.join(place, "first"), jar, os.path.join(place, "last")]


# ---------------------------------------------------------------- one run of JBMC and what it says

ANY = re.compile(r'"assign"\(java::(\S+?)::to_return, (?:cast\()?side_effect statement="nondet"')
RESULT = re.compile(r"^\[(.+?)\] (?:file (\S+) )?(?:line (\d+) )?(.*): (SUCCESS|FAILURE|UNKNOWN|ERROR)$")
INSIDE = re.compile(r"java::(.+?:\(.*?\)\[*(?:[VBCDFIJSZ]|L[^;]+;))\.(.*)$")
UNWOUND = re.compile(r"^(unwind|recursion)\b")


# library classes of which only some fields get their value from code that JBMC does not have
UNSURE = {"java/lang/Math": re.compile("negativeZero"), "jdk/internal/util/ArraysSupport": re.compile("U$|BIG_ENDIAN$|LOG2|JLA$")}


# models in which an assumption only says what the result is, or what a class object holds
ASSUMES = {"java.lang.%s" % x for x in ("Integer.max", "Integer.min", "Long.max", "Long.min", "Class.cproverNondetInitialize", "Class.getPrimitiveClass", "Object.monitorenter")}


# models that have code, but not that of the method: a constant or nothing at all (found by comparing each model with the JDK's class)
HOLLOW = re.compile(r"java\.lang\.((Double|Float)\.hashCode|Object\.(hashCode|notify|notifyAll)|StringBuffer\.getChars|Thread\.run|"
                    r"AbstractStringBuilder\.(trimToSize|setLength|charAt|setCharAt)):|java\.util\.Random\.setSeed:")


# what JBMC computes by rules of its own, and wrongly for some values (compared with a JVM call by call: Character.digit('Z', 16),
# isLetterOrDigit('a'), letters outside ASCII, Double.toString(3.7)); it never calls the method, so its name is looked for in the code
OWN = [(re.compile(c), re.compile("(?:%s)\\Z" % m), re.compile(d), what) for c, m, d, what in (
    (r"java/lang/Character\Z", "is.*|to(Upper|Lower|Title).*|digit|forDigit|get.*", "", "the kind or case of a character"),
    (r"java/lang/String\Z", "equalsIgnoreCase|compareToIgnoreCase|to(Upper|Lower)Case|regionMatches|isBlank|strip.*|format", "", "the kind or case of a character"),
    (r"java/lang/(Double|Float)\Z", "toString|toHexString|valueOf|parse.*", r"\((D|F|Ljava/lang/String;)\)(?!Ljava/lang/(Double|Float);)|\(Ljava", "the text of a floating-point number"),
    (r"java/lang/(String|StringBuilder|StringBuffer|AbstractStringBuilder)\Z", "valueOf|append|insert", r"\(I?[DF]\)", "the text of a floating-point number"),
    (r"org/cprover/CProverString\Z", "toString|append|insert|format", r"\([^)]*[DF]\)|\(Ljava/lang/String;\[", "the text of a floating-point number"))]

# The length it gives the text of an int is wrong for 0 and for the smallest int. This matters where code of the project uses a text by
# anything but the operations of TEXT_USE, which only build a text, or returns one; not in the messages of exceptions.
TEXT = (re.compile(r"java/lang/(Integer|Long|Short|Byte|String|StringBuilder|StringBuffer|AbstractStringBuilder)\Z"), re.compile(r"(?:toString|valueOf|append|insert)\Z"), re.compile(r"\(I?[IJSB]\)(?!Ljava/lang/(Integer|Long|Short|Byte);)"))
TEXT_USE = re.compile(r"java/lang/(String|StringBuilder|StringBuffer|AbstractStringBuilder|CharSequence)\Z"), re.compile(r"(<init>|append|toString|valueOf|concat)\Z")
MESSAGE = re.compile(r"(?i)outOfBounds|check(Index|From|Bounds|Offset|Range)|rangeCheck|forInput|exception|error|preconditions")


# JBMC does not know that every array is Cloneable and Serializable and that an int[][] is an Object[]
AS_OBJECT = re.compile(r"(?:\[+L)?java/(?:lang/Cloneable|io/Serializable);?\Z|\[+Ljava/lang/Object;\Z")


class Run:
    def __init__(self, said, harness, path, library):
        self.ok = "VERIFICATION SUCCESSFUL" in said or "VERIFICATION FAILED" in said
        self.why = next(iter(re.findall(r"^(?:Reason: |[^\n]*(?:ERROR|error): )(.*)$", said, re.M)), "no reason given")
        self.path, self.harness, self.library = path, harness, library
        self.called, self.by, self.any = {}, {}, set(ANY.findall(said))
        self.check = "java::%s.%s:" % (harness.name, harness.entry)
        stack, reading, self.results = [], False, []
        for line in said.split("\n"):
            if reading:
                if line.startswith(("java::", "__CPROVER")):
                    stack.append(line.split(" location number")[0])
                    continue
                reading = False
                self.step(stack)
            if line == "Call stack:":
                reading, stack = True, []
            elif line.startswith("["):
                m = RESULT.match(line)
                if m:
                    self.results.append((m[1], int(m[3]) if m[3] else None, m[4], m[5]))
        self.failed = [r for r in self.results if r[3] != "SUCCESS"]

    def step(self, stack):
        """called: {method: how}. None: by the harness; '': by the method; a name: while that class starts."""
        inside = next((i for i, f in enumerate(stack) if f.startswith(self.check)), None)
        if inside is None or inside + 1 >= len(stack):
            return
        rest = [f[6:] for f in stack[inside + 1:]]
        how = self.called.setdefault(rest[-1], set())
        self.by.setdefault(rest[-1], set()).add(rest[-2].partition(":")[0] if len(rest) > 1 else "")
        starting = [f for f in rest[:-1] if ".<clinit>:" in f and not f.startswith(self.harness.name + ".")]
        # None: called by the harness itself
        how.update(starting or ([""] if rest[0] == self.harness.m.key else [None]))

    def under_method(self, key):
        return self.called.get(key, {None}) != {None}

    def methods(self):
        return {k: self.path.method(k) for k in self.called}

    def mine(self, m):
        hit = self.path.where(m.owner.name)
        return bool(hit) and hit[0] not in self.library and m.owner.name.rpartition("/")[2].split("$")[0] != "AnyProofHarness"

    def mine_name(self, name):
        hit = self.path.where(name.replace(".", "/"))
        return bool(hit) and hit[0] not in self.library

    def gaps(self):
        """(what JBMC had no code for, what it is known to compute differently from a JVM)."""
        missing, doubts, partial, starts = set(), set(), set(), {}
        found = self.methods()
        for key, m in found.items():
            head = key.partition(":")[0]
            if "<clinit_wrapper>" in key or key.startswith("array[") or head.startswith("lambda_synthetic_class"):
                continue
            if head.startswith("org.cprover.CProver.nondet") and self.by[key] <= ASSUMES:
                continue
            nothing = m is None or m.code is None or key in self.any or HOLLOW.match(key)
            if head.startswith("org.cprover.CProverString.") and key not in self.any:
                nothing = False         # part of JBMC's text solver
            if key.endswith("<clinit>:()V") and m is None and self.path.get(head.rpartition(".")[0]) is not None:
                nothing = False
            if not nothing:
                continue
            # JBMC's models call these where they give up: the method named is the one that has no model
            what = head if not head.startswith("org.cprover.") else "/".join(sorted(self.by[key])[:3])
            if self.called[key] and all(self.called[key]):
                for w in self.called[key]:      # only while a class starts: it matters where the class's variables are read
                    starts.setdefault(w.partition(":")[0].rpartition(".")[0], what)
            else:
                missing.add(what)
        for ident, *_ in self.failed:
            if ".no-body.java::" in ident:
                what = ident.split(".no-body.java::")[1].partition(":")[0]
                if what not in starts.values():
                    missing.add(what)
        boxes, same = any(re.match(r"java\.lang\.(Integer|Long|Short|Byte|Character)\.valueOf:\([JISBC]\)", k) and self.under_method(k) for k in found), False
        texts, used = False, "Ljava/lang/" in self.harness.m.desc.rpartition(")")[2]
        for key, m in found.items():
            if m is None or m.code is None:
                continue
            ops, project = m.ops(), self.mine(m)
            if self.called[key] != {None}:
                doubts.update(what for _, op, ref in ops if isinstance(ref, tuple) and classfile.VIRTUAL <= op <= classfile.INTERFACES
                              for c, name, desc, what in OWN if c.match(ref[0]) and name.match(ref[1]) and desc.match(ref[2]))
                if (project or not MESSAGE.search(key.partition(":")[0])) and not re.match(r"java\.lang\.(AbstractStringBuilder|StringBuilder|StringBuffer)\.", key) and any(
                        isinstance(ref, tuple) and len(ref) > 2 and all(x.match(y) for x, y in zip(TEXT, ref)) for _, _, ref in ops):
                    texts = True
                if project and any(isinstance(ref, tuple) and len(ref) > 2 and TEXT_USE[0].match(ref[0]) and not TEXT_USE[1].match(ref[1]) for _, _, ref in ops):
                    used = True
            # a model that assumes something drops the other inputs without a word (getBytes: ASCII only; split, join, format, ...)
            name = key.partition(":")[0]
            if not project and name not in ASSUMES and self.called[key] != {None} and any(
                    isinstance(ref, tuple) and ref[:2] == ("org/cprover/CProver", "assume") for _, _, ref in ops):
                partial.add(name)
            for i, (pc, op, ref) in enumerate(ops):
                if op == classfile.GETSTATIC and ref[0] == "java/lang/System" and ref[1] in ("out", "in", "err"):
                    missing.add("java.lang.System." + ref[1])
                elif op == classfile.GETSTATIC and ref[0].replace("/", ".") in starts and m.name != "<clinit>" and ref[1] != "$assertionsDisabled" and (
                        ref[0] not in UNSURE or UNSURE[ref[0]].match(ref[1])):
                    missing.add(starts[ref[0].replace("/", ".")])
                elif op == classfile.DYNAMIC and project and m.owner.boot[ref[1]][0] != "java/lang/invoke/LambdaMetafactory":
                    missing.add("a call that the JVM links at run time (%s)" % m.owner.boot[ref[1]][0].rpartition("/")[2])
                elif op in (114, 115) and self.under_method(key):
                    doubts.add("the remainder of floating-point numbers")
                elif op in (122, 123, 124, 125) and not masked(m, ops, i, 63 if op in (123, 125) else 31) and self.under_method(key):
                    doubts.add("a right shift whose distance may be negative or at least the width")
                elif op in (165, 166) and project:
                    same = True
                elif op in (192, 193) and self.called[key] != {None} and AS_OBJECT.match(ref):
                    doubts.add("whether an array is a Cloneable, a Serializable or an Object[]")
        if texts and used:
            doubts.add("the length of the text of a whole number")
        if boxes and same:
            doubts.add("== between boxed numbers")
        if any(re.match(r"java\.lang\.Thread\.(start|join|sleep|<init>)|java\.lang\.Object\.(wait|notify)", key) for key in found):
            missing.add("threads")
        self.starts = starts
        return sorted(missing), sorted(doubts), sorted(partial)


def masked(m, ops, i, most):
    """Whether the distance of this shift is a constant within the width, or cut to it by & just before."""
    def constant(j):
        pc, op = ops[j][0], ops[j][1]
        return op - 3 if 2 <= op <= 8 else int.from_bytes(m.code[pc + 1:pc + 2], "big", signed=True) if op == 16 else None
    if i and constant(i - 1) is not None:
        return 0 <= constant(i - 1) <= most
    return i > 1 and ops[i - 1][1] == 126 and constant(i - 2) is not None and 0 <= constant(i - 2) <= most


# ---------------------------------------------------------------- the check

def number(value, kind):
    """A Python value (a Java expression for floating point) from a value of JBMC's trace."""
    bits = (value or {}).get("binary")
    if not bits:
        return None
    n = int(bits, 2)
    if kind == "Z":
        return n != 0
    if kind == "C":
        return n & 0xffff
    if kind == "F":
        return "java.lang.Float.intBitsToFloat(%d)" % (n - (1 << 32) if n >> 31 else n)
    if kind == "D":
        return "java.lang.Double.longBitsToDouble(%dL)" % (n - (1 << 64) if n >> 63 else n)
    w = {"B": 8, "S": 16, "I": 32, "J": 64}[kind]
    n &= (1 << w) - 1
    return n - (1 << w) if n >> (w - 1) else n


class Check(Real):
    def __init__(self, path, text, name, line, spec, options):
        super().__init__(path, text, name, line, spec, options, library(), float(options.get("whole", WHOLE)))

    def left(self, most=SECONDS):
        return super().left(most)

    def places(self, h):
        return [self.made.out, h.classes] + self.made.others + self.library

    def jbmc(self, h, size, unwind, extra=()):
        cmd = [backends.find_tool("jbmc"), h.name, "--classpath", os.pathsep.join(self.places(h)),
               "--function", "%s.%s" % (h.name, h.entry), "--unwind", str(unwind), "--unwinding-assertions", "--java-assume-inputs-non-null",
               "--max-nondet-array-length", str(size), "--max-nondet-string-length", str(size), "--max-nondet-tree-depth", str(DEPTH)] + list(extra)
        try:
            return procs.call(cmd, self.left(), text=True, errors="replace")
        except subprocess.TimeoutExpired:
            return None

    def go(self, h, size, unwind, extra=()):
        """(the run, the switches it was made with), or (None, ...)."""
        extra = list(extra)
        r = self.jbmc(h, size, unwind, ["--show-goto-symex-steps"] + extra)
        if r is None:
            return None, extra
        got = Run(r.stdout + r.stderr, h, classfile.Path(self.places(h)), self.library)
        # loops of static initialisers fill tables: they are followed to their end where that is not far
        sets = ["java::%s.%s:%d" % (m[1], m[2].split(".")[1], TABLE) for x in got.failed for m in [INSIDE.match(x[0])]
                if m and ".<clinit>:" in m[1] and re.match(r"unwind\.\d+$", m[2])]
        if got.ok and sets and "--unwindset" not in extra:
            again, more = self.go(h, size, unwind, extra + ["--unwindset", ",".join(sets)])
            if again is not None and again.ok:
                return again, more
        return got, extra

    def trace(self, h, size, unwind, which, extra=()):
        """The values of the harness's parameters in JBMC's trace for one failed property, or None."""
        r = self.jbmc(h, size, unwind, ["--property", which, "--trace", "--json-ui"] + list(extra))
        try:
            items = json.loads(r.stdout)
        except (AttributeError, ValueError):
            return None
        steps = next((p["trace"] for x in items if isinstance(x, dict) for p in x.get("result", []) if p.get("trace")), None)
        if steps is None:
            return None
        seen = {}
        for s in steps:
            m = re.search(r"aprec_(\w+)$", str(s.get("lhs", "")))
            if m and s.get("stepType") == "assignment" and isinstance(s.get("value"), dict):
                seen[m[1]] = s["value"]
        out = {}
        for k, p in h.b.params:
            if k == "s":
                n = number(seen.get(p + "_n"), "I")
                chars = [number(seen.get("%s_%d" % (p, i)), "C") for i in range(n)] if n is not None and 0 <= n <= size else [None]
                if None in chars:
                    return None
                out[p] = "".join(map(chr, chars))
            elif k in PRIMITIVE and number(seen.get(p), k) is not None:
                out[p] = number(seen.get(p), k)
            else:
                return None
        return out

    # ---- the whole

    def once(self, work, size, unwind, anything):
        """A result for one way to build inputs, or None when JBMC took too long."""
        h = Harness(self.m, self.path, self.package, self.spec, size, anything)
        self.compile(h, work)
        run, extra = self.go(h, size, unwind)
        if run is None:
            return None
        if not run.ok:
            raise No("JBMC could not analyse this method: %s" % run.why[:160])
        res = self.read(h, run, size, unwind, work, extra)
        if res["status"] == "refuted" and any(m and m.code and run.mine(m) and any(t for *_, t in m.handlers) for m in run.methods().values()):
            # what would fail may be caught: once more, with the JVM's own exceptions as exceptions
            run, extra = self.go(h, size, unwind, ["--throw-runtime-exceptions"])
            if run is not None and run.ok:
                return self.read(h, run, size, unwind, work, extra)
        return res

    def leads(self, h, run):
        """What JBMC reports: failures with their place, and whether a loop went on, the end was reached, ..."""
        entry = "%s.%s:" % (h.name, h.entry)
        got = {"novalue": None, "cut": [], "starts": False, "reached": False, "uncaught": None}
        out = []
        for ident, line, what, _ in run.failed:
            m = INSIDE.match(ident)
            where, kind = (m[1], m[2]) if m else ("", ident)
            what = what.split(" at file ")[0]
            if "no-body." in kind:
                continue
            if UNWOUND.match(kind):
                got["cut"].append(where.partition(":")[0].replace(h.name + ".", "the harness's "))
                got["starts"] = got["starts"] or ".<clinit>:" in where
            elif where.startswith(entry):
                if line == h.end:
                    got["reached"] = True
                elif line in h.at:
                    out.insert(0, (ident, "ensures clause violated: " + self.spec["ensures"][h.at[line]], None))
                elif "uncaught exception" in what:
                    got["uncaught"] = ident
                else:
                    out.append((ident, what, None))
            elif re.match(r"%s\.ap(Pre\d+|Post\d+|Q\d+|At):" % re.escape(h.name), where):
                got["novalue"] = what       # a clause reads outside an array: nothing is known about the contract then
            elif where.startswith(h.name + ".") or where and not run.under_method(where):
                continue            # only while the arguments are made
            elif "bad-dynamic-cast" in kind and h.b.guess:
                continue
            else:
                own = self.same_file(where.partition(":")[0].rpartition(".")[0])
                out.append((ident, what + ("" if own else " in %s" % where.partition(":")[0]), line if own else None))
        return out, got

    def read(self, h, run, size, unwind, work, extra):
        leads, got = self.leads(h, run)
        if got["novalue"]:
            return {"status": "inconclusive", "bound": unwind, "assumed": [], "notes": [],
                    "reason": "a clause of the contract itself fails to have a value: %s" % got["novalue"]}
        missing, doubts, partial = run.gaps()
        purposes, notes = [], list(self.made.notes)
        leads = [x + (extra,) for x in leads]
        if got["uncaught"]:
            found, more, all_ = self.throws(h, size, unwind, run, [x for x in extra if x != "--throw-runtime-exceptions"])
            purposes += found
            leads += more
            if not all_ or not found and not more:
                leads.append((got["uncaught"], "an uncaught exception", None, extra))
        bounds = list(h.b.said)
        if h.b.free:
            bounds.append("the fields of objects hold any values, also ones that no constructor gives, in objects at most %d deep" % DEPTH)
        if any(k not in PRIMITIVE for k in classfile.types(self.m.desc)[0]):
            bounds.append("arguments are non-null")
        for c in sorted(run.starts):
            if run.mine_name(c):
                bounds.append("the class %s starts without an error, although it calls %s, whose code was not there" % (c, run.starts[c]))
        about = {"bound": unwind, "assumed": bounds, "notes": notes, "bounds": "loops up to %d rounds, arrays and texts up to %d elements, non-null inputs" % (unwind - 1, size)}
        failures, refuted = [], None
        for ident, what, line, how in leads[:4]:
            values = None if h.b.anything else self.trace(h, size, unwind, ident, how)
            item = {"status": "potential_counterexample", "what": what, "line": line, "inputs": None, "reason": "reported by JBMC; not replayed by AnyProof"}
            if values is not None:
                real = self.judge(h, values, work)
                shown = h.show(values, literal)
                if real[0] == "failed":
                    item.update(what=real[1], line=real[3] or line, inputs=shown, outcome=real[2], reran=True,
                                clause=real[1].split(": ", 1)[1] if real[2] == "clause" else None,
                                reason="found by JBMC, and the real compiled method failed on it when it was run alone in a process of its own")
                    failures = [item]
                    break
                if real[0] == "purpose":
                    purposes.append(real[1])
                    continue
                if real[0] == "fine":
                    refuted = "JBMC reports \"%s\" for %s, but the real method did not fail on it (%s)" % (what, json.dumps(shown)[:300], real[1])
                    continue
                item.update(proposed=shown, reason="reported by JBMC for %s; %s" % (json.dumps(shown)[:300], real[1]))
            failures.append(item)
        if purposes:
            notes.append("throws on purpose for some inputs: %s" % "; ".join(sorted(set(purposes))[:4]))
        open_ = lambda why, status="inconclusive": dict(about, status=status, reason=why)
        if failures and missing and not failures[0].get("reran"):
            return open_("JBMC reports \"%s\", but no real run confirmed it, and the code of %s was not there and could return anything" % (
                failures[0]["what"], ", ".join(missing[:4])))
        if failures:
            if h.b.free:
                notes.append("the object that fails was made by JBMC; whether the project can make it was not shown")
            return dict(about, status="potential_counterexample", failures=failures,
                        reason="JBMC reports a possible failure" + (", given that " + "; ".join(bounds) if bounds else ""))
        if missing:
            return open_("JBMC found nothing that fails in a real run, but the code of %s was not there, so that says little" % ", ".join(missing[:5]))
        if refuted:
            return open_(refuted, "refuted")
        if leads[4:] or got["uncaught"] and not all_:
            return open_("JBMC reports more possible failures than were looked at, and none of those looked at failed in a real run", "refuted")
        if partial:
            return open_("JBMC found nothing wrong, but its model of %s leaves out some inputs without saying which" % ", ".join(partial[:4]))
        if doubts:
            return open_("JBMC found nothing wrong, but it computes %s differently from a JVM, so that says little" % " and ".join(doubts))
        if not got["reached"]:
            return open_("the static initialisers of the classes take more than %d rounds of a loop, so JBMC did not get to the method's end" % TABLE if got["starts"] else
                         "for every input that JBMC looked at the method throws on purpose, so there was no result to check" if purposes and not got["cut"] else
                         "JBMC found no input that meets the requires clauses and returns within %d rounds of a loop" % unwind)
        if got["cut"]:
            notes.append("not followed to the end: %s" % ", ".join(sorted(set(got["cut"]))[:5]))
        why = java_steady.reason(run.methods(), run.mine, self.made, self.path, self.text)
        if why:
            return open_("JBMC found nothing wrong, but %s" % why)
        if self.spec.get("requires") or self.spec.get("ensures"):
            about["translated_contract"] = h.texts
        if not got["cut"] and not purposes and not leads and self.nothing_left_out(run):
            return dict(about, status="tool_proved", claim=("the contract, translated to Java, and " if self.spec.get("ensures") else "") + "no uncaught exception, for every input",
                        trust="JBMC's translation of Java bytecode and CBMC's bit-precise encoding and SAT solver; the contract as translated by AnyProof",
                        reason="JBMC checked every input in the compiled project classes, and every loop ends within %d rounds" % unwind)
        if any(op == 83 for m in run.methods().values() if m and m.code and run.mine(m) for _, op, _ in m.ops()):
            bounds.append("no object of a wrong type is stored into an array, which JBMC does not notice")
        return dict(about, status="bounded_no_violation", reason="JBMC found no violation%s in the compiled project classes within its bounds, %s%s; this is not a proof" % (
            " of the contract, translated to Java," if self.spec.get("ensures") else "", "with loops followed for %d rounds only" % (unwind - 1) if got["cut"] else
            "and every loop ends within %d rounds" % unwind, ", given that " + "; ".join(bounds) if bounds else ""),
                    within=None if leads or backends.within(unwind, bounds) is None else about["bounds"])

    def throws(self, h, size, unwind, run, extra):
        """Where a statement throws an exception: (by the project or to refuse an argument, leads for those of the library and
        for Errors, whether JBMC answered)."""
        extra = ["--assert-no-exceptions-thrown"] + extra
        r = self.jbmc(h, size, unwind, extra)
        said = r.stdout if r else ""
        mine, library = set(), {}
        for line in said.split("\n"):
            m = RESULT.match(line)
            at = INSIDE.match(m[1]) if m and m[5] != "SUCCESS" and m[3] else None
            code = self.path.method(at[1]) if at and run.under_method(at[1]) else None
            if code is None or code.code is None:
                continue
            ops = [(op, ref) for pc, op, ref in code.ops() if code.line(pc) == int(m[3])]
            if not any(op == classfile.ATHROW for op, _ in ops) or not re.match(r"(assertion\.)?\d+$", at[2]):
                continue
            kinds = [ref for op, ref in ops if op == classfile.NEW]
            head = at[1].partition(":")[0]
            text = "%s in %s, line %s" % (kinds[0].replace("/", ".") if kinds else "an exception", head, m[3])
            if (run.mine(code) or ON_PURPOSE.match(head)) and not (kinds and kinds[0].endswith("Error")):
                mine.add(text)
            else:
                library.setdefault(text, (m[1], text, int(m[3]) if self.same_file(code.owner.name.replace("/", ".")) else None, extra))
        return sorted(mine), [library[k] for k in sorted(library)], "VERIFICATION " in said

    def nothing_left_out(self, run):
        """The strict rule for a proof: a static method with numbers in, only code compiled here from the project's source,
        no text, no thread, no store or call that JBMC does not check."""
        if not self.m.static or any(d not in PRIMITIVE for d in classfile.types(self.m.desc)[0]) or self.made.notes:
            return False
        for key, m in run.methods().items():
            if "<clinit_wrapper>" in key or key == "java.lang.Object.<init>:()V" or run.called[key] == {None} or key.endswith(".<clinit>:()V") and m is None:
                continue
            if m is None or m.code is None or not run.mine(m) or self.path.where(m.owner.name)[0] != self.made.out or m.flags & classfile.SYNCHRONIZED:
                return False
            if any(op in (83, 194, 195, classfile.DYNAMIC) for _, op, _ in m.ops()):
                return False
        from . import state
        return not state.reason(self.text, "java", self.name)

    def result(self):
        tried, first = None, None
        takes = not self.m.static or any(d[0] in "[L" for d in classfile.types(self.m.desc)[0])
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            for k, (size, unwind) in enumerate(((SIZES[0][0], int(self.options["unwind"])),) if self.options.get("unwind") else SIZES):
                if time.time() > self.end - 2:
                    break
                try:
                    first = self.once(os.path.join(work, "a%d" % k), size, unwind, False)
                    if first is None:
                        continue
                except No as e:
                    tried = e
                if first and (first["status"] != "bounded_no_violation" or not takes):
                    break
                # objects as constructors make them gave no failure, or could not be made: with any values in their fields
                second = None
                try:
                    if takes and Harness(self.m, self.path, self.package, self.spec, size, True).b.free:
                        second = self.once(os.path.join(work, "b%d" % k), size, unwind, True)
                except No as e:
                    tried = tried or e
                if first is None:
                    if second is None:
                        raise tried or No("JBMC did not finish within its time")
                    first = second
                elif second and second["status"] == "bounded_no_violation":
                    first = second
                elif second and second["status"] == "potential_counterexample":
                    f = second["failures"][0]
                    first["within"] = None
                    first["notes"].append("with other values in the fields of objects, which no constructor was seen to give, it could fail: %s%s" % (
                        f["what"], " (line %s)" % f["line"] if f["line"] else ""))
                break
        if first is None:
            return {"status": "inconclusive", "reason": "JBMC did not finish within its time, also with inputs of at most %d elements" % SIZES[-1][0]}
        if first["status"] == "refuted":
            first["status"] = "inconclusive"
        if self.m.flags & classfile.PRIVATE and first["status"] == "potential_counterexample":
            first["notes"].append("the method is private: its callers may never give this input")
        return first


def check(path, text, name, line, spec=None, options=None):
    """A result in the form of a backend's, or None when the written contract cannot be stated exactly."""
    spec = spec or {}
    if spec.get("raises") or spec.get("unparsed") or set(spec) - {"requires", "ensures", "raises", "unparsed"}:
        return None
    try:
        return Check(path, text, name, line, spec, options or {}).result()
    except translate.Untranslatable:
        return None
    except No as e:
        return {"status": "inconclusive", "reason": str(e) if str(e).startswith("JBMC") else "JBMC was not asked: %s" % e}
    except (OSError, subprocess.TimeoutExpired) as e:
        return {"status": "inconclusive", "reason": "JBMC could not run: %s" % str(e)[:160]}
