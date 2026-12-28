"""The real compiled method of a project, called through the harness of java_inputs in a process of its own."""
import os
import re
import subprocess
import time

from . import classfile, java_project, procs
from .java_inputs import PRIMITIVE
from .java_project import No

# a library method whose purpose is to refuse an argument or a result
ON_PURPOSE = re.compile(r"java\.util\.Objects\.|java\.lang\.(Strict)?Math\.\w+Exact$")
# a rerun must not reach the machine: code that names any of these is not run
OUTSIDE = re.compile(r"java/(io/(File|RandomAccess|Object|Console)|nio/file|nio/channels|net/|rmi|sql|awt|lang/(Runtime|Process|ClassLoader|Thread|"
                     r"reflect/|invoke/(?!LambdaMeta|StringConcat)|Shutdown|ref/)|util/(Timer|prefs|logging|concurrent/(Exec|Fork|Thread)|jar|zip/ZipFile|ServiceLoader))|"
                     r"javax/|sun/|com/sun/|jdk/")
SYSTEM = {"arraycopy", "nanoTime", "currentTimeMillis", "identityHashCode", "lineSeparator", "getProperty"}


RERUN = """%s
class AnyProofRun {
    public static void main(java.lang.String[] a) throws java.lang.Throwable {
        java.lang.StringBuilder b = new java.lang.StringBuilder();
        try { AnyProofHarness.check(%s); b.append("stopped\\n"); }
        catch (java.lang.Throwable t) {
            b.append(t.getClass().getName()).append('\\n');
            java.lang.StackTraceElement[] s = t.getStackTrace();
            for (int i = 0; i < s.length && i < 60; i++) b.append(s[i].getClassName()).append('|').append(s[i].getMethodName()).append('|').append(s[i].getLineNumber()).append('\\n');
        }
        java.nio.file.Files.write(java.nio.file.Path.of(a[0]), b.toString().getBytes(java.nio.charset.StandardCharsets.UTF_8));
        java.lang.Runtime.getRuntime().halt(0);
    }
}
"""


def literal(kind, value):
    if kind == "s":
        return '"%s"' % "".join(c if 32 <= ord(c) < 127 and c not in '"\\' else {
            '"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r"}.get(c) or "\\u%04x" % ord(c) for c in value)
    if kind == "C":
        return "(char) %d" % value
    if kind == "Z":
        return "true" if value else "false"
    if kind in ("F", "D"):
        return value
    return "(%s) (%d%s)" % (PRIMITIVE[kind], value, "L" if kind == "J" else "")


class Real:
    """A method where it stands in its project, and what a run of it means."""

    def __init__(self, path, text, name, line, spec, options, library=(), whole=60.0):
        self.spec, self.options, self.end = spec, options, time.time() + whole
        self.made = java_project.compiled(path, text)
        self.m = java_project.methods_at(self.made, text, name, line)
        self.library = list(library)
        self.package = java_project.package_of(text)
        if re.match(r"(java|org\.cprover)(\.|$)", self.package):
            raise No("the class is declared in a package of the library")
        self.text, self.name = text, name
        self.classes = [self.made.out] + self.made.others
        self.path = classfile.Path(self.classes + self.library)
        if self.path.get((self.package.replace(".", "/") + "/" if self.package else "") + "AnyProofHarness"):
            raise No("the project has a class AnyProofHarness of its own")

    def left(self, most=20):
        return max(1, min(most, int(self.options.get("timeout", most)), self.end - time.time()))

    def inside(self, folder, name):
        return os.path.join(folder, *(self.package.split(".") if self.package else []), name)

    def compile(self, h, work):
        os.makedirs(work, exist_ok=True)
        source = os.path.join(work, "AnyProofHarness.java")
        with open(source, "w", encoding="utf-8") as fh:
            fh.write(h.text)
        r = procs.call(["javac", "-proc:none", "-nowarn", "-g", "-encoding", "UTF-8", "-XDstringConcat=inline", "-implicit:none", "-d", os.path.join(work, "cls"),
                        "-cp", os.pathsep.join([self.made.opened] + self.made.others), source], 60, text=True, errors="replace")
        if r.returncode:
            raise No("the harness for this method does not compile: %s" % (re.findall(r"error: (.*)", r.stderr + r.stdout) or ["no reason"])[0][:140])
        h.classes = os.path.join(work, "cls")
        with open(self.inside(h.classes, "AnyProofHarness.class"), "rb") as fh:
            c = classfile.Class(fh.read())
        used = [ref for m in c.methods if m.name == "check" for _, op, ref in m.ops() if classfile.VIRTUAL <= op <= classfile.INTERFACES]
        if (self.m.owner.name, self.m.name, self.m.desc) not in used:
            raise No("the harness would call another method than the one asked for")

    # ---- the real method

    def harmful(self, h):
        """What the code that a rerun can reach names outside its process, or None."""
        path = classfile.Path([h.classes] + self.classes)
        front = self.package.replace(".", "/") + "/" if self.package else ""
        todo, seen, made, asked, started = [], set(), {}, {("toString", "()Ljava/lang/String;"), ("hashCode", "()I"), ("equals", "(Ljava/lang/Object;)Z")}, set()
        for f in os.listdir(self.inside(h.classes, "")):
            todo += path.get(front + f[:-6]).methods if f.startswith("AnyProofHarness") else []

        def above(c):
            """The class and what it extends in the project, and whether something of the library is among them."""
            out, foreign, more = [], False, [c]
            while more:
                k = more.pop()
                out.append(k)
                for n in ([k.super] if k.super else []) + k.interfaces:
                    up = path.get(n)
                    more += [up] if up else []
                    foreign = foreign or up is None and n != "java/lang/Object"
            return out, foreign
        while todo:
            m = todo.pop()
            if m.flags & classfile.NATIVE:
                return "native code"
            if (m.owner.name, m.name, m.desc) in seen or m.code is None:
                continue
            seen.add((m.owner.name, m.name, m.desc))
            if len(seen) > 20000:
                return "too much code to look through"
            for _, op, ref in m.ops():
                if ref is None:
                    continue
                name = ref if isinstance(ref, str) else ref[0]
                if name.startswith("[") or name == "<dynamic>":
                    todo += [x for x in m.owner.methods if x.name.startswith("lambda$")]
                    if name == "<dynamic>":         # a method reference names a method of any class: the pool lists them
                        for k in m.owner.pool:
                            if k and k[0] == 15 and k[1] >= 5:
                                r = m.owner.ref(k[2])
                                if OUTSIDE.match(r[0]) and not r[0].startswith("java/lang/invoke/"):
                                    return r[0].replace("/", ".")
                                c = path.get(r[0])
                                todo += [x for x in c.methods if x.name == r[1]] if c else []
                    continue
                if OUTSIDE.match(name) or name == "java/lang/System" and op not in (178, 179) and ref[1] not in SYSTEM:
                    return name.replace("/", ".") + ("." + ref[1] if name == "java/lang/System" else "")
                c = path.get(name)
                if c is None:
                    continue
                if name not in started:
                    started.add(name)
                    todo += [x for k in above(c)[0] for x in k.methods if x.name == "<clinit>"]
                if op == classfile.NEW and name not in made:
                    ups, foreign = above(c)
                    made[name] = ups        # the library may call what overrides a method of its own
                    todo += [x for k in ups for x in k.methods if (x.name, x.desc) in asked or foreign and x.flags & 5 and not x.static and x.name != "<init>"]
                if not isinstance(ref, str) and op >= classfile.VIRTUAL:
                    if op in (classfile.VIRTUAL, classfile.INTERFACES) and ref[1:] not in asked:
                        asked.add(ref[1:])
                        todo += [x for ups in made.values() for k in ups for x in k.methods if (x.name, x.desc) == ref[1:]]
                    todo += [x for k in above(c)[0] for x in k.methods if (x.name, x.desc) == ref[1:]]
        return None

    def rerun(self, h, values, work):
        """[exception or 'stopped', (class, method, line), ...] of the real method, or a text that says why not."""
        why = self.harmful(h)
        if why:
            return "the method was not rerun, since its code can reach %s" % why
        args = ", ".join(literal(k, values[p]) for k, p in h.b.params)
        source, result, away = (os.path.join(work, x) for x in ("AnyProofRun.java", "result", "away"))
        with open(source, "w", encoding="utf-8") as fh:
            fh.write(RERUN % ("package %s;" % self.package if self.package else "", args))
        places = [os.path.join(work, "run"), h.classes, self.made.opened] + self.made.others
        try:
            r = procs.call(["javac", "-proc:none", "-nowarn", "-d", places[0], "-cp", os.pathsep.join(places[1:]), source], 60, text=True, errors="replace")
            if r.returncode:
                return "the rerun could not be compiled"
            os.makedirs(away, exist_ok=True)
            if os.path.exists(result):
                os.remove(result)
            procs.call(["java", "-ea", "-Xmx512m", "-Xss1m", "-XX:TieredStopAtLevel=1", "-Djava.awt.headless=true", "-Djava.io.tmpdir=" + away,
                        "-cp", os.pathsep.join(places), (self.package + "." if self.package else "") + "AnyProofRun", result], 10, cwd=away,
                       text=True, errors="replace")
            with open(result, encoding="utf-8") as fh:
                rows = fh.read().split("\n")
        except subprocess.TimeoutExpired:
            return "the real method did not return within 10 seconds"
        except OSError:
            return "the rerun gave no result"
        return [rows[0]] + [tuple(x.rsplit("|", 2)) for x in rows[1:] if x.count("|") >= 2]

    def mine(self, name):
        hit = self.path.where(name.replace(".", "/"))
        return bool(hit) and hit[0] in self.classes

    def same_file(self, name):
        return name.split("$")[0] == self.m.owner.name.replace("/", ".").split("$")[0]

    def met(self, frames):
        """The first frame when the project's own code failed, or else the library method that the project called."""
        own = next((i for i, f in enumerate(frames) if self.mine(f[0])), 0)
        return frames[max(own - 1, 0)]

    def thrown_on_purpose(self, name, frames):
        """Whether the exception was made by a statement of the project, or by a library method that only refuses."""
        if not frames:
            return False
        cls, method, line = self.met(frames)
        if ON_PURPOSE.match("%s.%s" % (cls, method)):
            return True
        c = self.path.get(cls) if self.mine(cls) else None
        for m in c.methods if c else []:
            for pc, op, ref in m.ops() if m.name == method and m.code else []:
                if str(m.line(pc)) == line and (op == classfile.NEW and ref.replace("/", ".") == name or op == classfile.ATHROW):
                    return not name.endswith("Error")
        return False

    def judge(self, h, values, work):
        """(failed | purpose | fine | unknown, what, outcome, line) for a run of the real method on these values."""
        return self.classified(h, self.rerun(h, values, work))

    def classified(self, h, got):
        if isinstance(got, str):
            return ("unknown", got)
        name, frames = got[0], got[1:]
        if name == "stopped":
            return ("fine", "the arguments could not be made, or do not meet the requires clauses")
        if name == "java.lang.OutOfMemoryError":
            return ("unknown", "the real method ran out of the 512 MB it was given")
        if frames and frames[0][0] == h.name:
            line = int(frames[0][2])
            if line == h.end:
                return ("fine", "it returned")
            if line in h.at:
                return ("failed", "ensures clause violated: " + self.spec["ensures"][h.at[line]], "clause", None)
            return ("unknown", "the harness itself failed: %s" % name)
        if h.b.guess and name == "java.lang.ClassCastException":
            return ("fine", "a guessed type did not fit")
        own = next((f for f in frames if self.mine(f[0])), None)
        line = int(own[2]) if own and self.same_file(own[0]) else None
        what = "%s in %s.%s" % ((name,) + self.met(frames)[:2]) if frames else name
        if own and own is not frames[0]:
            what += ", called from line %s of %s" % (own[2], own[0].rpartition(".")[2])
        return ("purpose" if self.thrown_on_purpose(name, frames) else "failed", what, name, line)
