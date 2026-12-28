"""Why a run of a Java method may differ from the one a tool looked at: another build, another call, another machine.

A tool that compiles the file in its project is asked although `names.reason` and `state.reason` would keep other tools
away. So it has to make their checks itself, and more: the answer here is read from the compiled code that the tool really
followed, in every file, not from the text of one. A reason means: no pass."""
import os
import re
import zipfile

from . import classfile, front_ts, names, state

PLAIN = ("Ljava/lang/String;", "Ljava/lang/Integer;", "Ljava/lang/Long;", "Ljava/lang/Short;", "Ljava/lang/Byte;", "Ljava/lang/Character;",
         "Ljava/lang/Boolean;", "Ljava/lang/Double;", "Ljava/lang/Float;", "Ljava/math/BigInteger;", "Ljava/math/BigDecimal;", "Ljava/lang/Class;")
# (class, method or None for all, descriptor pattern, what it depends on)
OUTSIDE = [
    ("java/lang/System", r"getProperty|getProperties|setProperty|lineSeparator|getenv", "", "the system's properties or environment"),
    ("java/lang/(Integer|Long|Boolean)", r"getInteger|getLong|getBoolean", "", "the system's properties or environment"),
    ("java/lang/System", r"nanoTime|currentTimeMillis", "", "the time"),
    ("java/time/.*", r"now|system.*|tick.*", "", "the time"),
    ("java/util/(Date|GregorianCalendar)", "<init>", r"\(\)V", "the time"),
    ("java/util/Calendar", "getInstance", "", "the time"),
    ("java/lang/System", "identityHashCode", "", "the identity hash of an object"),
    ("java/lang/(Object|Enum|Class)", "hashCode", "", "the identity hash of an object"),
    ("java/lang/Object", "toString", "", "the identity hash of an object"),
    ("java/util/(Random|SplittableRandom|UUID|concurrent/ThreadLocalRandom|random/.*)|java/security/SecureRandom", r"<init>|random.*|current|next.*|getDefault|of",
     "", "random numbers"),
    ("java/lang/Math", "random", "", "random numbers"),
    ("java/util/Collections", "shuffle", "", "random numbers"),
    ("java/lang/reflect/.*|java/lang/invoke/(MethodHandle|VarHandle).*|java/lang/(ClassLoader|Module|Package|StackWalker|Thread|Runtime|Process.*)|"
     "java/util/ServiceLoader|sun/.*|jdk/.*Unsafe", ".*", "", "reflection, threads or the running JVM"),
    ("java/lang/Class", r"forName|get(Declared|Resource|Method|Field|Constructor|Annotation|ClassLoader|Module|Package|EnumConstants).*|newInstance|"
                        r"isAnnotationPresent", "", "reflection, threads or the running JVM"),
    ("java/lang/Throwable|java/lang/.*(Exception|Error)", "getStackTrace|printStackTrace", "", "reflection, threads or the running JVM"),
    ("java/lang/String", "toLowerCase|toUpperCase", r"\(\).*", "the default locale"),
    ("java/lang/String", "format", r"\(Ljava/lang/String;\[.*", "the default locale"),
    ("java/lang/String", "formatted", "", "the default locale"),
    ("java/util/(Formatter|Scanner)|java/text/.*", "<init>|get.*Instance", "", "the default locale"),
    ("java/util/(Locale|TimeZone)|java/nio/charset/Charset|java/time/ZoneId", "getDefault|defaultCharset|systemDefault|getAvailable.*", "", "the default locale, zone or encoding"),
    ("java/lang/String", "getBytes", r"\(\).*", "the default encoding"),
    ("java/lang/String", "<init>", r"\(\[B(II)?\)V", "the default encoding"),
    ("java/io/(File|FileInputStream|FileOutputStream|FileReader|FileWriter|RandomAccessFile|Console)|java/nio/file/.*|java/net/.*", ".*", "", "files or the network"),
    ("org/cprover/.*", ".*", "", "a check for the tool itself"),
]
OUTSIDE = [(re.compile(c + r"\Z"), re.compile("(?:%s)\\Z" % m), re.compile(d) if d else None, what) for c, m, d, what in OUTSIDE]
WEAVERS = re.compile(r"\blombok\b|\baspectj\b|\bmanifold\b", re.I)
WRITES = set(range(54, 87)) | {132, classfile.PUTSTATIC, classfile.PUTFIELD, 194, 195} | set(range(classfile.VIRTUAL, classfile.NEW))


def outside(m):
    """What a compiled method asks of the machine or the JVM, from the calls in its code."""
    for _, op, ref in m.ops():
        if ref is None or isinstance(ref, str) or not classfile.VIRTUAL <= op <= classfile.INTERFACES:
            continue
        for c, name, desc, what in OUTSIDE:
            if c.match(ref[0]) and name.match(ref[1]) and (desc is None or desc.match(ref[2])):
                if ref[1] == "<init>" and ref[0] == "java/util/Random" and ref[2] == "(J)V":
                    continue
                if ref[1] == "hashCode" and ref[0] == "java/lang/Object" and op != classfile.SPECIAL:
                    continue        # the class of the object decides; its own method is looked at where it is followed
                return "%s, which it asks for with %s.%s" % (what, ref[0].rpartition("/")[2], ref[1])
    return None


def assertions(m):
    """Whether the method does something else with -ea than without it, apart from failing. javac turns `assert c` into: if
    assertions are on and not c, throw. That is the same program when c changes nothing and calls nothing."""
    ops = m.ops()
    for i, (pc, op, ref) in enumerate(ops):
        if ref is None or isinstance(ref, str):
            continue
        if ref[1] == "desiredAssertionStatus" and m.name != "<clinit>":
            return "it asks whether assertions are on"
        if op != classfile.GETSTATIC or ref[1] != "$assertionsDisabled":
            continue
        if i + 1 >= len(ops) or ops[i + 1][1] != 154:
            return "it asks whether assertions are on"
        at = ops[i + 1][0]
        end = at + int.from_bytes(m.code[at + 1:at + 3], "big", signed=True)
        thrown = next((p for p, o, r in ops[i + 2:] if o == classfile.NEW and r == "java/lang/AssertionError"), None)
        for p, o, r in ops[i + 2:]:
            if p >= end or thrown is not None and p >= thrown:
                break
            if o in WRITES:
                return "an assert statement in it calls a method or changes something, which only happens with -ea"
    return None


def fixed(desc, path, deep=0):
    """Whether a value of this type can never change: numbers, texts, and final classes made of such fields only."""
    if len(desc) == 1 or desc in PLAIN:
        return True
    if desc[0] == "[" or deep > 3:
        return False
    c = path.get(desc[1:-1])
    if c is None or c.name.startswith(("java/", "javax/")) or not c.flags & (classfile.FINAL | classfile.ENUM):
        return False
    while c is not None and c.name not in ("java/lang/Object", "java/lang/Enum"):
        for d, fl in c.fields.values():
            if not fl & classfile.STATIC and (not fl & classfile.FINAL or not fixed(d, path, deep + 1)):
                return False
        if c.super in ("java/lang/Object", "java/lang/Enum", None):
            return True
        c = path.get(c.super)
    return c is not None


def declared(text):
    """The names of the classes that a file declares outside any other class."""
    root = front_ts.parser("java").parse(text.encode()).root_node
    return {n.child_by_field_name("name").text.decode() for n in root.children if n.child_by_field_name("name") is not None}


class Sources:
    """The project's source files of the classes that were followed."""

    def __init__(self, made, path, text):
        self.made, self.path, self.own, self.kept = made, path, text, {}

    def places(self, c):
        package = os.path.dirname(c.name)
        return [f for f in (os.path.join(r, package, c.source or "?") for r in self.made.roots) if os.path.isfile(f)]

    def text(self, c):
        if c.source == self.made.source and self.path.where(c.name) and not self.made.roots:
            return self.own
        for f in self.places(c)[:1]:
            if f not in self.kept:
                with open(f, encoding="utf-8", errors="replace") as fh:
                    self.kept[f] = fh.read()
            return self.kept[f]
        return None

    def twice(self, c):
        """Another class of the same name that a class path may hold before this one."""
        if len(self.places(c)) > 1:
            return "two source folders of the project declare %s, and the class path decides which one is used" % c.name.replace("/", ".")
        found = [p for p in self.path.places if p in self.made.others and p not in self.made.folders and classfile.Path([p]).where(c.name)]
        if len(found) > 1 or found and self.path.where(c.name)[0] == self.made.out:
            return "a library also holds a class %s, and the class path decides which one is used" % c.name.replace("/", ".")
        top = c.name.rpartition("/")[2].split("$")[0]
        rule = re.compile(r"\b(?:class|interface|enum|record)\s+%s\b" % re.escape(top))
        for r in self.made.roots if c.source else []:
            d = os.path.join(r, os.path.dirname(c.name))
            for f in sorted(os.listdir(d)) if os.path.isdir(d) else []:
                if not f.endswith(".java") or f == c.source:
                    continue
                full = os.path.join(d, f)
                if full not in self.kept:
                    with open(full, encoding="utf-8", errors="replace") as fh:
                        self.kept[full] = fh.read()
                if rule.search(self.kept[full]) and top in declared(self.kept[full]):
                    return "%s and %s both declare %s, and the class path decides which one is used" % (c.source, f, top)
        return None

    def rewritten(self, c, text):
        """A tool that changes code while the project is built, which was not run here."""
        if WEAVERS.search(re.sub(r"//[^\n]*|/\*.*?\*/", " ", text, flags=re.S)):
            return "%s uses a tool that changes the code when the project is built (Lombok or a weaver)" % c.source
        imports = {x.rpartition(".")[0] for x in re.findall(r"\bimport\s+(?:static\s+)?([\w.]+)\s*;", text)}
        for p in self.made.others:
            if not p.endswith(".jar"):
                continue
            if p not in self.kept:
                try:
                    with zipfile.ZipFile(p) as z:
                        inside = z.namelist()
                    self.kept[p] = {os.path.dirname(n).replace("/", ".") for n in inside if n.endswith(".class")} if (
                        "META-INF/services/javax.annotation.processing.Processor" in inside) else set()
                except (OSError, zipfile.BadZipFile):
                    self.kept[p] = set()
            if self.kept[p] & imports:
                return "%s uses %s, which holds an annotation processor that was not run here" % (c.source, os.path.basename(p))
        return None


def reason(run_methods, mine, made, path, text):
    """Why the followed methods may do something else elsewhere, or None. `run_methods`: {JBMC's name: compiled method};
    `mine(m)`: whether a method is the project's."""
    why = names.spelling(text, "java")
    if why:
        return why
    sources, classes = Sources(made, path, text), {}
    methods = [m for m in run_methods.values() if m is not None and m.code is not None and mine(m)]
    for key, m in run_methods.items():
        if re.match(r"java\.lang\.(Object\.hashCode|System\.identityHashCode|Object\.toString|Enum\.hashCode):", key):
            return "its result depends on the identity hash of an object"
    for m in methods:
        at = "%s.%s" % (m.owner.name.rpartition("/")[2], m.name)
        what = outside(m)
        if what:
            return "%s depends on %s" % (at, what)
        what = assertions(m)
        if what:
            return "%s can behave differently with assertions on and off: %s" % (at, what)
        classes[m.owner.name] = m.owner
    for c in classes.values():
        hit = path.where(c.name)
        if hit and hit[0] in made.folders:
            return "only an earlier build of %s is there, without its source, and it may be out of date" % c.name.replace("/", ".")
        why = sources.twice(c)
        if why:
            return why
        body = sources.text(c)
        if body is None and hit and hit[0] == made.out and made.roots:
            return "the source of %s was not found again" % c.name.replace("/", ".")
        if body is not None:
            why = sources.rewritten(c, body)
            if why:
                return why
    return held(methods, sources, path)


def held(methods, sources, path):
    """A static field that can hold another value at another call."""
    known = {}
    for m in methods:
        for _, op, ref in m.ops():
            if op not in (classfile.GETSTATIC, classfile.PUTSTATIC) or ref[1] == "$assertionsDisabled":
                continue
            if m.name == "<clinit>" and ref[0] == m.owner.name:
                continue
            c = path.get(ref[0])
            while c is not None and ref[1] not in c.fields:
                c = path.get(c.super) if c.super else None
            at = "%s.%s" % (ref[0].rpartition("/")[2].replace("$", "."), ref[1])
            if c is None:
                return "the static field %s was not found" % at
            desc, fl = c.fields[ref[1]]
            if fl & classfile.FINAL and (fixed(desc, path) or fl & classfile.SYNTHETIC):
                continue
            if c.name.startswith("java/") and fl & classfile.FINAL:
                continue            # a constant of the library
            if fl & classfile.FINAL and desc[0] == "[" and fixed(desc.lstrip("["), path):
                # a table: its file only reads it, element by element, and no other file can name it
                body = sources.text(c)
                if body is not None and fl & classfile.PRIVATE:
                    if c.name not in known:
                        code, bare = body.encode(), bytearray(body.encode())
                        root = front_ts.parser("java").parse(code).root_node
                        for n in state._walk(root):
                            if "comment" in n.type or n.type in ("string_literal", "character_literal"):
                                for i in range(n.start_byte, n.end_byte):
                                    if bare[i] != 10:
                                        bare[i] = 32
                        known[c.name] = state._java(root, bytes(bare).decode("utf-8", "replace"))[0]
                    if ref[1] not in known[c.name]:
                        continue
            return "it uses the static field %s, which can hold another value at another call" % at
    return None
