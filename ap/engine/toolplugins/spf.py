"""Symbolic PathFinder (jpf-symbc): a finder of failing inputs for a static Java method with scalar parameters.

SPF runs the bytecode with symbolic arguments and asks a solver for an input of every path. The harness calls
the real method on arguments that meet `requires` and branches on each `ensures` clause, so an input that breaks
a clause is the input of a path of its own.

It is a FINDER, not a bounded checker, because its "no errors detected" is wrong for some methods whose paths it
all explored. Seen with the build named in `install`:
  - `(short) a == a` is reported without an error (a narrowing conversion keeps the wide symbolic value);
  - with the solver z3 integers have no size, so `a + 1 > a` is reported without an error;
  - with z3bitvector every value has one width, so int arithmetic beside long arithmetic has the wrong one.
So nothing it says is reported as it stands. The inputs of all the paths it saw, failing or not, are run on the
real method by the test program of the Java plug-in; one that fails there is the proposed input. Otherwise the
answer is inconclusive.
"""
import os
import re
import tempfile

from .. import api, backends, langtest, translate, universal
from ..langplugins import java as plug
from . import jpf, jqwik as shared

# solver settings, tried in this order until one of the proposed inputs fails
SOLVERS = (("z3bitvector", 32), ("z3bitvector", 64), ("z3", 64))
RANGE = {"bool": (0, 1), 8: (-2 ** 7, 2 ** 7 - 1), 16: (-2 ** 15, 2 ** 15 - 1), 32: (-2 ** 31, 2 ** 31 - 1), 64: (-2 ** 63, 2 ** 63 - 1)}
MOST = 200                  # inputs run on the real method, for each solver setting
START = "search started"

DRIVER = r"""%(package)s
public class ApSpf {
    static class ApBroken extends RuntimeException { }
%(helpers)s
    static void drive(%(sig)s) {
%(requires)s        %(call)s
%(ensures)s    }
    public static void main(String[] a) { drive(%(zeros)s); }
}
"""


class Clauses(translate.Java):
    """The shared Java target, where a long may also be compared as it is; arithmetic on one is still refused."""

    def name(self, ident):
        ty = self.ret if ident == "result" else self.params.get(ident)
        if ty is not None and ty.kind == "bv" and ty.width == 64:
            return self.intvar(ident), "int", 65
        return super().name(ident)


class Spf(backends.Backend):
    name, langs, method, adapter = "spf", ("java",), backends.FINDER, True
    executes_code = True
    title = "Symbolic PathFinder"
    trust = ("nothing: a failure counts only after the real method was run on the proposed input and failed. Symbolic "
             "PathFinder misses some failures, so finding none is no evidence")
    install = ("commit c98bfae2 of github.com/SymbolicPathFinder/jpf-symbc and the jpf-core commit its README names "
               "(0f2f2901 of github.com/yannicnoller/jpf-core), both built with `ant build` under a Java 8 JDK, as src/, "
               "core/ and jdk8/ in $ANYPROOF_TOOLS/jpf-symbc")
    SECONDS, DEPTH = 15, 60

    @staticmethod
    def home():
        for d in (os.environ.get("ANYPROOF_SPF"), *(base and os.path.join(base, "jpf-symbc") for base in (
                os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")))):
            if d and all(os.path.isfile(os.path.join(d, *p)) for p in (
                    ("core", "build", "RunJPF.jar"), ("src", "build", "jpf-symbc.jar"), ("src", "build", "jpf-symbc-classes.jar"),
                    ("src", "lib", "libz3java.so"), ("jdk8", "bin", "java"), ("jdk8", "bin", "javac"))):
                return d
        return None

    def detect(self):
        """Only when it finds the one failing input of a small method: this also shows that its solver loads."""
        d = self.home()
        if not d or not backends.find_tool("java") or not backends.find_tool("javac"):
            return None
        probe = "public class Unit { static int f(int n) { return n * 3 == 3703701 ? 1 : 0; } }\n"
        made = self.driver(probe, "f", {"ensures": ["result == 0"]})
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            if self.compile(d, work, probe, made):
                return None
            said, _ = self.explore(d, work, made, SOLVERS[0], 60)
        if [1234567] not in self.proposed(said or "", made["types"]):
            return None
        try:
            with open(os.path.join(d, "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"jpf-symbc[^\n]*?\b([0-9a-f]{40})\b", fh.read())
        except OSError:
            m = None
        return "Symbolic PathFinder (jpf-symbc %s)" % (m.group(1)[:10] if m else "without a recorded commit")

    @staticmethod
    def driver(text, func, spec):
        """The harness and what is needed to read SPF's answer, or None when the contract cannot be stated in it."""
        try:
            package, where = backends.java_layout(text)
            f = [x for x in api.parse_source(text, "java") if x["name"] == func]
            at = [cls for (n, _), cls in where.items() if n == func]
            if len(f) != 1 or len(at) != 1 or not f[0]["params"]:
                return None
            f, head = f[0], f[0].get("source", "").split("(")[0]
            if not re.search(r"\bstatic\b", head) or re.search(r"\bprivate\b", head):
                return None
            spec = dict(spec, **{k: [universal.c_ops(c) for c in spec.get(k, [])] for k in ("requires", "ensures")})
            req, ens = translate.contract(spec, dict(f["params"]), f["ret"], Clauses)
            types = [t for _, t in f["params"]]
            java = translate.Java.jtype
            call = "%s.%s(%s);" % (at[0].replace("$", "."), func, ", ".join(n for n, _ in f["params"]))
            if f["ret"].kind != "void":
                call = "%s result = %s" % (java(f["ret"]), call)
            return {"types": types, "package": package, "body": DRIVER % {
                "package": "package %s;\n" % package if package else "", "helpers": translate.Java.HELPERS,
                "sig": ", ".join("%s %s" % (java(t), n) for n, t in f["params"]), "call": call,
                "requires": "".join("        if (!%s) return;\n" % c for c in req),
                "ensures": "".join("        if (!%s) throw new ApBroken();\n" % c for c in ens),
                "zeros": ", ".join("false" if t.kind == "bool" else "(%s) 0" % java(t) for t in types)}}
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None

    @staticmethod
    def compile(d, work, text, made):
        """None when compiled into work/cls, or why not."""
        os.mkdir(os.path.join(work, "cls"))
        _, tops, public, _ = plug.Java.layout(text)
        files = [((public or tops[0]) + ".java", text), ("ApSpf.java", made["body"])]
        for name, body in files:
            with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                fh.write(body)
        r, why = shared.run([os.path.join(d, "jdk8", "bin", "javac"), "-g", "-nowarn", "-proc:none", "-encoding", "UTF-8", "-d",
                             os.path.join(work, "cls")] + [os.path.join(work, n) for n, _ in files], 120, work,
                            jpf.Jpf.environment(d, work))
        return None if r is not None and r.returncode == 0 else why or shared.last_words(r)

    @staticmethod
    def explore(d, work, made, solver, seconds):
        """(SPF's output, None), or (None, why it did not run to its end)."""
        env = jpf.Jpf.environment(d, work)
        lib = os.path.join(d, "src", "lib")
        env["LD_LIBRARY_PATH"] = os.pathsep.join([lib, os.path.join(lib, "64bit")])
        os.makedirs(os.path.join(work, ".jpf"), exist_ok=True)
        with open(os.path.join(work, ".jpf", "site.properties"), "w", encoding="utf-8") as fh:
            fh.write("jpf-core = %s\njpf-symbc = %s\nextensions = ${jpf-core},${jpf-symbc}\n" % (
                os.path.join(d, "core"), os.path.join(d, "src")))
        name = (made["package"] + "." if made["package"] else "") + "ApSpf"
        r, why = shared.run([
            os.path.join(d, "jdk8", "bin", "java"), "-Xmx2g", "-Xss8m", "-XX:+UseSerialGC", "-Duser.home=" + work,
            "-jar", os.path.join(d, "core", "build", "RunJPF.jar"), "+classpath=" + os.path.join(work, "cls"),
            "+symbolic.method=%s.drive(%s)" % (name, "#".join(["sym"] * len(made["types"]))),
            "+listener=gov.nasa.jpf.symbc.SymbolicListener,gov.nasa.jpf.listener.BudgetChecker",
            "+budget.max_time=%d" % (seconds * 1000), "+search.depth_limit=%d" % Spf.DEPTH, "+search.multiple_errors=true",
            "+vm.storage.class=nil", "+vm.enable_assertions=*", "+symbolic.dp=" + solver[0], "+symbolic.bvlength=%d" % solver[1],
            name], seconds + 20, work, env)
        return (r.stdout + r.stderr, None) if r is not None else (None, why)

    @staticmethod
    def proposed(said, types):
        """The inputs in SPF's output: those of failing paths first, then one for every path that returned. An
        argument that a path condition does not mention may be anything; 0 is taken."""
        out = []

        def add(values):
            case = []
            for k, t in enumerate(types):
                lo, hi = RANGE["bool" if t.kind == "bool" else t.width]
                v = values.get(k, 0)
                if not lo <= v <= hi:
                    return
                case.append(bool(v) if t.kind == "bool" else v)
            if repr(case) not in map(repr, out):
                out.append(case)
        for part in re.split(r"^Property Violated: PC is ", said, flags=re.M)[1:]:
            part = part.split("Property Violated: result is")[0]
            add({int(k) - 1: int(v) for k, v in re.findall(r"\w+?_(\d+)_SYM\w+\[(-?\d+)\]", part)})
        for row in re.findall(r"ApSpf\.drive\(([^()\n]*)\)\s+-->", said):
            cells = [{"true": "1", "false": "0"}.get(c.strip(), c.strip().rstrip("lL")) for c in row.split(",")]
            if len(cells) == len(types):
                add({k: int(c) for k, c in enumerate(cells) if re.fullmatch(r"-?\d+", c)})
        return out[:MOST]

    def check(self, text, lang, func, spec, options):
        d = self.home()
        if lang != "java" or not d or jpf.AWARE.search(text) or jpf.CATCHES.search(text) or re.search(r"\bApSpf\b", text):
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        made = st and self.driver(text, func, spec)
        if not made:
            return None                 # never check a different claim from the one written
        seconds, ran, troubles = int(options.get("seconds", self.SECONDS)), 0, []
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            why = self.compile(d, work, text, made)
            if why:
                return shared.open_("the method and its harness could not be compiled as Java 8, the newest version "
                                    "Symbolic PathFinder reads: %s" % why)
            for solver in SOLVERS:
                said, why = self.explore(d, work, made, solver, seconds)
                if said is None or START not in said:
                    troubles.append(why or "it did not start")
                    continue
                m = re.search(r"^(?:\[SEVERE\].*|java\.lang\.\w+: ## Error.*)$", said, re.M)
                if m:
                    troubles.append("with %s it stopped early: %s" % (solver[0], m.group(0).strip()[:120]))
                cases = self.proposed(said, made["types"])
                ran += len(cases)
                if not cases:
                    continue
                f = langtest.test(st.lang, text, func, spec, given=cases).get("failure")
                if f:
                    return shared.reproduced(self.title, st, text, func, spec, [[f["inputs"][p] for p in st.params]], f["outcome"])
        if len(troubles) == len(SOLVERS) and not ran:
            return shared.open_("Symbolic PathFinder did not explore the method: %s" % troubles[0])
        return backends.nothing_found(self.title, "%d inputs it proposed were run and none failed%s" % (
            ran, "; " + troubles[0] if troubles else ""))


BACKEND = Spf()
