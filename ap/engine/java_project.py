"""A Java file compiled where it stands in its project, without writing into the project and without downloading.

The compiler reads the project's own sources (-sourcepath), classes its build already made, and archives found on this
machine. The classes go to a folder outside the project, one for each file and state of the sources."""
import hashlib
import json
import os
import re
import shutil
import tempfile
import time

from . import classfile, front_ts, procs

SKIP = {"target", "build", "out", "bin", "node_modules", "dist"}
KEEP = 60               # compiled files kept
SECONDS = 90
FILES = 20000           # sources of a project that are looked at
# annotations that say something to a reader or a checker and change no code. One of another library may stand for code that a
# processor writes into the class (Lombok), so a file that needs it is refused when the library is missing.
INERT = ("javax.annotation", "jakarta.annotation", "com.google.errorprone.annotations", "com.google.j2objc.annotations", "com.google.common.annotations",
         "org.checkerframework", "org.jspecify", "org.jetbrains.annotations", "edu.umd.cs.findbugs.annotations", "net.jcip.annotations",
         "org.osgi.annotation", "org.codehaus.mojo.animal_sniffer", "androidx.annotation", "android.annotation", "org.apiguardian.api")


class No(Exception):
    """Something this route cannot do; the text says what."""


def home():
    base = os.environ.get("ANYPROOF_CACHE") or os.path.join(os.path.expanduser("~"), ".cache", "anyproof")
    for d in (os.path.join(base, "java"), os.path.join(tempfile.gettempdir(), "anyproof-java-%d" % os.getuid())):
        try:
            os.makedirs(d, mode=0o700, exist_ok=True)
            if os.access(d, os.W_OK) and os.stat(d).st_uid == os.getuid():
                return d
        except OSError:
            pass
    raise No("no folder for compiled classes can be written")


def package_of(text):
    root = front_ts.parser("java").parse(text.encode()).root_node
    for c in root.children:
        if c.type == "package_declaration":
            return "".join(x.text.decode() for x in c.children if x.type in ("scoped_identifier", "identifier")).replace(" ", "")
    return ""


def top_of(folder):
    """The outermost folder that still belongs to the project."""
    best, d = folder, folder
    for _ in range(12):
        if any(os.path.exists(os.path.join(d, m)) for m in ("pom.xml", "build.gradle", "build.gradle.kts", "settings.gradle",
                                                            "settings.gradle.kts", "build.xml", "WORKSPACE")):
            best = d
        if os.path.exists(os.path.join(d, ".git")):
            return d
        if os.path.dirname(d) == d or d == os.path.expanduser("~"):
            break
        d = os.path.dirname(d)
    return best


def layout(path, package):
    """(source folders with the file's own first, class folders, archives of the project, the project's folder)."""
    own = os.path.dirname(path)
    parts = package.split(".") if package else []
    for p in reversed(parts):
        if os.path.basename(own) != p:
            return [], [], [], os.path.dirname(path)       # the file does not stand where its package says
        own = os.path.dirname(own)
    top = top_of(own)
    sources, classes, archives, seen = [own], [], [], 0
    test = "/src/test/" in own + "/"
    for base, dirs, files in os.walk(top):
        seen += 1
        if seen > 5000:
            break
        rel = os.path.relpath(base, top)
        if rel.count(os.sep) > 6:
            dirs[:] = []
        for sub in ("target/classes", "build/classes/java/main", "out/production/classes"):
            if os.path.isdir(os.path.join(base, sub)):
                classes.append(os.path.join(base, sub))
        for sub in ("target/generated-sources", "build/generated/sources"):
            at = os.path.join(base, sub)
            if os.path.isdir(at):
                sources += sorted(os.path.join(at, x) for x in os.listdir(at) if os.path.isdir(os.path.join(at, x)))
        if os.path.basename(base) in ("lib", "libs") or base.endswith("target/dependency"):
            archives += sorted(os.path.join(base, f) for f in files if f.endswith(".jar"))
        dirs[:] = sorted(d for d in dirs if d not in SKIP and not d.startswith("."))
        if base.replace(os.sep, "/").endswith("src/main/java") or test and base.replace(os.sep, "/").endswith("src/test/java"):
            sources.append(base)
            dirs[:] = []
    return list(dict.fromkeys(sources)), classes, archives, top


def state_of(sources):
    """Name, size and time of every source that the compiler could read."""
    out, n = hashlib.sha256(), 0
    for root in sources:
        for base, dirs, files in os.walk(root):
            dirs[:] = sorted(d for d in dirs if not d.startswith("."))
            for f in sorted(files):
                if f.endswith(".java"):
                    n += 1
                    if n > FILES:
                        return out.hexdigest() + "+"
                    st = os.stat(os.path.join(base, f))
                    out.update(("%s\0%d\0%d\n" % (os.path.join(base, f), st.st_size, st.st_mtime_ns)).encode())
    return out.hexdigest()


def inputs(path):
    """What a result about a file depends on besides the file: for the key of a stored result."""
    try:
        with open(path, encoding="utf-8") as fh:
            sources, classes, archives, _ = layout(os.path.abspath(path), package_of(fh.read()))
        return [state_of(sources), sorted(classes), sorted(archives)] if sources else []
    except (OSError, ValueError):
        return []


def dependencies(top):
    """Archives on this machine for what the project's build files name: ~/.m2 and ~/.gradle. Nothing is fetched."""
    user, wanted = os.path.expanduser("~"), {}
    n = 0
    for base, dirs, files in os.walk(top):
        dirs[:] = [d for d in dirs if d not in SKIP and d != "src" and not d.startswith(".")]
        n += 1
        if n > 400:
            break
        for f in files:
            if f != "pom.xml" and not f.endswith((".gradle", ".gradle.kts", ".toml")):
                continue
            try:
                with open(os.path.join(base, f), encoding="utf-8", errors="replace") as fh:
                    text = fh.read(1 << 20)
            except OSError:
                continue
            if f == "pom.xml":
                for d in re.findall(r"<dependency>(.*?)</dependency>", text, re.S):
                    g, a, v = (re.search(r"<%s>\s*([^<\s]+)\s*</%s>" % (t, t), d) for t in ("groupId", "artifactId", "version"))
                    if g and a:
                        wanted.setdefault((g[1], a[1]), v[1] if v else "")
            else:
                for g, a, v in re.findall(r"""["']([\w.\-]+):([\w.\-]+)(?::([\w.\-]+))?""", text):
                    wanted.setdefault((g, a), v)
    out = []
    for (g, a), v in sorted(wanted.items()):
        for at in (os.path.join(user, ".m2", "repository", *g.split("."), a),
                   os.path.join(user, ".gradle", "caches", "modules-2", "files-2.1", g, a)):
            if not os.path.isdir(at):
                continue
            found = [v] if v and os.path.isdir(os.path.join(at, v)) else sorted(
                (x for x in os.listdir(at) if os.path.isdir(os.path.join(at, x))),
                key=lambda x: [int(y) if y.isdigit() else -1 for y in re.split(r"[.\-]", x)])[-1:]
            for x in found:
                for base, _, files in os.walk(os.path.join(at, x)):
                    out += [os.path.join(base, f) for f in sorted(files) if f.endswith(".jar") and not re.search(
                        r"-(sources|javadoc|tests)\.jar$", f)]
    return list(dict.fromkeys(out))


MISSING = re.compile(r"^(/[^\n:]+\.java):\d+: error: (?:package ([\w.]+) does not exist|cannot find symbol|static import only.*)\n([^\n]*)\n", re.M)


def without_annotations(text, names):
    """The source with the annotations of these names, and their imports, replaced by spaces: every line stays where it
    is. An annotation whose class is missing has no effect when a program runs; the JVM ignores it as well."""
    code = text.encode()
    bare, hit = bytearray(code), False

    def blank(n, end=None):
        nonlocal hit
        hit = True
        for i in range(n.start_byte, end or n.end_byte):
            if bare[i] not in (10, 13):
                bare[i] = 32
    root = front_ts.parser("java").parse(code).root_node
    imports = [re.sub(r"\s", "", re.sub(r"^\s*import\s+(static\s+)?", "", n.text.decode())).rstrip(";") for n in root.children if n.type == "import_declaration"]
    fine = {x.split(".")[-1] for x in imports if x.startswith(INERT)} & names
    if any(x.startswith(INERT) and x.endswith(".*") for x in imports):
        fine |= names - {x.split(".")[-1] for x in imports}
    todo = [root]
    while todo:
        n = todo.pop()
        if n.type in ("marker_annotation", "annotation"):
            # the parser takes the dots of `Object @Nullable ... rest` for a part of the name
            m = re.match(rb"@\s*(\w+(?:\s*\.\s*\w+)*)", code[n.start_byte:n.end_byte])
            name = re.sub(r"\s", "", m[1].decode()) if m else ""
            if name.startswith(INERT) and name.split(".")[-1] in names or name.split(".")[0] in fine:
                blank(n, n.start_byte + m.end() if n.type == "marker_annotation" else None)
                continue
        elif n.type == "import_declaration":
            what = re.sub(r"\s", "", re.sub(r"^\s*import\s+(static\s+)?", "", n.text.decode())).rstrip(";")
            if what.startswith(INERT) and (what.split(".")[-1] in names or what.endswith(".*") and fine):
                blank(n)
                continue
        todo += n.children
    return bytes(bare).decode() if hit else None


class Compiled:
    """out: the classes; opened: the same with private members package-private, for harness and rerun."""

    def __init__(self, place, said):
        self.place, self.out, self.opened = place, os.path.join(place, "out"), os.path.join(place, "opened")
        self.others = said["others"]        # class folders and archives of the project
        self.source = said["source"]
        self.notes = said["notes"]
        self.roots, self.folders = said["roots"], said["folders"]      # source folders; class folders of an earlier build


def compiled(path, text):
    """The classes of the file and of what it needs. Raises No with the compiler's reason."""
    path = os.path.realpath(path)
    javac = shutil.which("javac")
    if not javac:
        raise No("no Java compiler is installed")
    package = package_of(text)
    sources, classes, archives, top = layout(path, package)
    st = os.stat(os.path.realpath(javac))
    where = hashlib.sha256(path.encode()).hexdigest()[:16]
    now = hashlib.sha256(json.dumps(["5", text, state_of(sources) if sources else "", classes, [os.stat(c).st_mtime_ns for c in classes], archives,
                                     os.path.realpath(javac), st.st_mtime_ns]).encode()).hexdigest()[:24]
    base = home()
    place = os.path.join(base, "%s-%s" % (where, now))
    try:
        with open(os.path.join(place, "said.json"), encoding="utf-8") as fh:
            said = json.load(fh)
        os.utime(place)
        if said.get("no"):
            raise No(said["no"])
        return Compiled(place, said)
    except (OSError, ValueError):
        pass
    work = tempfile.mkdtemp(prefix="new-", dir=base)
    try:
        said = build(work, path, text, package, sources, classes, archives, top)
        with open(os.path.join(work, "said.json"), "w", encoding="utf-8") as fh:
            json.dump(said, fh)
        for old in os.listdir(base):        # builds of earlier texts of this file; another check may be using one of the last minutes, or this very one
            if old.startswith(where + "-") and old != os.path.basename(place):
                try:
                    unused = time.time() - os.path.getmtime(os.path.join(base, old)) > 900
                except OSError:
                    continue
                if unused:
                    shutil.rmtree(os.path.join(base, old), ignore_errors=True)
        try:
            os.rename(work, place)
        except OSError:
            if not os.path.exists(os.path.join(place, "said.json")):
                raise No("the compiled classes could not be stored")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    old = sorted((d for d in os.listdir(base) if re.fullmatch(r"[0-9a-f]{16}-[0-9a-f]{24}", d)),
                 key=lambda d: os.path.getmtime(os.path.join(base, d)))
    for d in old[:-KEEP]:
        shutil.rmtree(os.path.join(base, d), ignore_errors=True)
    if said.get("no"):
        raise No(said["no"])
    return Compiled(place, said)


def build(work, path, text, package, sources, classes, archives, top):
    out, over = os.path.join(work, "out"), os.path.join(work, "over")
    os.makedirs(out)
    notes, here = [], path
    if not sources:         # a file on its own
        front = re.search(r"\bpublic\s+(?:(?:final|abstract|sealed|strictfp|non-sealed)\s+)*(?:class|interface|enum|record|@interface)\s+(\w+)", text)
        here = os.path.join(over, *(package.split(".") if package else []), (front[1] if front else "ApUnit") + ".java")
        os.makedirs(os.path.dirname(here))
        with open(here, "w", encoding="utf-8") as fh:
            fh.write(text)
    places = []             # with a module-info.java beside its packages javac would want the modules it names; the class path has none
    for k, s in enumerate(sources):
        if os.path.exists(os.path.join(s, "module-info.java")):
            beside = os.path.join(work, "links", str(k))
            os.makedirs(beside)
            for x in os.listdir(s):
                if x != "module-info.java" and not x.startswith("."):
                    os.symlink(os.path.join(s, x), os.path.join(beside, x))
            s = beside
        places.append(s)
    others, copies, asked = classes + archives, {}, False
    if places and places[0] != sources[0]:
        here = os.path.join(places[0], os.path.relpath(path, sources[0]))
    end = time.time() + SECONDS
    for _ in range(12):
        cmd = ["javac", "-proc:none", "-nowarn", "-g", "-encoding", "UTF-8", "-XDstringConcat=inline", "-Xmaxerrs", "5000", "-implicit:class",
               "-Xprefer:source", "-d", out, "-sourcepath", os.pathsep.join(([over] if copies or not places else []) + places) or over]
        cmd += ["-cp", os.pathsep.join(others) if others else out]
        try:
            r = procs.call(cmd + [copies.get(here, here)], max(5, end - time.time()), text=True, errors="replace")
        except (OSError, procs.subprocess.TimeoutExpired):
            return {"no": "the project's sources could not be compiled within %d seconds" % SECONDS}
        if r.returncode == 0:
            break
        said = r.stderr + r.stdout
        if not asked:           # first the archives of this machine, then annotations that nothing here defines
            asked, more = True, dependencies(top) if sources else []
            if more:
                others = others + more
                continue
        changed = False
        back = {v: k for k, v in copies.items()}
        wrong = {}
        for f, pack, line in MISSING.findall(said):
            m = re.match(r"\s*import\s+(?:static\s+)?[\w.]*?\.?(\w+)\s*;", line)
            if m and not re.sub(r"\s*import\s+(static\s+)?", "", line).startswith(INERT):
                continue
            names = {m[1]} if m else {x.split(".")[-1] for x in re.findall(r"@([\w.]+)", line)}
            wrong.setdefault(f, set()).update(names)
        for f, names in wrong.items():
            real = back.get(f, f)
            try:
                with open(f, encoding="utf-8") as fh:
                    new = without_annotations(fh.read(), names)
            except (OSError, UnicodeDecodeError):
                continue
            if new is None:
                continue
            root = next((s for s in places if real.startswith(s + os.sep)), None)
            if root is None and sources:
                continue
            copy = f if f in back or not sources else os.path.join(over, os.path.relpath(real, root))
            os.makedirs(os.path.dirname(copy), exist_ok=True)
            with open(copy, "w", encoding="utf-8") as fh:
                fh.write(new)
            if copy != f:
                copies[real] = copy
            changed = True
        if not changed:
            first = re.search(r"error: ([^\n]*)", said)
            return {"no": "the file does not compile here with its project's sources and the libraries on this machine: %s" % (
                first[1][:160] if first else said.strip()[-160:])}
    else:
        return {"no": "the file does not compile here: too many missing libraries"}
    if copies:
        notes.append("annotations of libraries that are not on this machine were left out when compiling")
    opened = os.path.join(work, "opened")
    for base, _, files in os.walk(out):
        os.makedirs(os.path.join(opened, os.path.relpath(base, out)), exist_ok=True)
        for f in files:
            if f.endswith(".class"):
                with open(os.path.join(base, f), "rb") as fh:
                    c = classfile.Class(fh.read())
                with open(os.path.join(opened, os.path.relpath(base, out), f), "wb") as fh:
                    fh.write(c.opened())
    shutil.rmtree(over, ignore_errors=True)
    shutil.rmtree(os.path.join(work, "links"), ignore_errors=True)
    return {"others": others, "source": os.path.basename(here), "notes": notes, "roots": sources, "folders": classes}


def methods_at(made, text, name, line):
    """The compiled methods for the declaration of `name` at this line of the file: one, or none."""
    package = package_of(text).replace(".", "/")
    root = front_ts.parser("java").parse(text.encode()).root_node
    spans, around, every, todo = [], [], [], [root]
    while todo:
        n = todo.pop()
        if n.type == "method_declaration" and n.child_by_field_name("name").text.decode() == name:
            at = n.child_by_field_name("name").start_point[0] + 1
            here = line in (at, n.start_point[0] + 1) or n.start_point[0] + 1 <= (line or 0) <= at
            body, given = n.child_by_field_name("body"), n.child_by_field_name("parameters")
            if body is None:
                if here:
                    raise No("the method has no body")
                every.append(None)
                continue
            every.append((body.start_point[0] + 1, body.end_point[0] + 1, None if given.has_error else len([
                    p for p in given.named_children if p.type in ("formal_parameter", "spread_parameter")])))
            spans += every[-1:] if here else []
            around += every[-1:] if n.start_point[0] + 1 <= (line or 0) <= n.end_point[0] + 1 else []
        todo += n.children
    # the engine gives the line of what it could not read, inside the method; without any, one method must have the name
    spans = spans or around or (every if every != [None] else [])
    if len(spans) != 1:
        raise No("the method was not found once at its line")
    lo, hi, many = spans[0]
    found = []
    folder = os.path.join(made.out, package)
    for f in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
        if not f.endswith(".class"):
            continue
        with open(os.path.join(folder, f), "rb") as fh:
            c = classfile.Class(fh.read())
        if c.source != made.source:
            continue
        for m in c.methods:
            if m.name == name and m.code is not None and not m.flags & 0x1040 and m.lines and many in (None, len(classfile.types(m.desc)[0])) \
                    and all(lo <= n <= hi for _, n in m.lines):
                found.append(m)
    if len(found) != 1:
        raise No("the method could not be told apart from another one in the compiled classes")
    return found[0]
