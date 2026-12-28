"""A Java harness that builds the arguments of a method from numbers and texts alone, so that the same code serves a tool
that chooses them freely and a rerun of the real method with the ones it chose. Types come from class files."""
import ast
import re

from . import classfile, translate
from .ir import Ty
from .java_project import No

PRIMITIVE = {"Z": "boolean", "B": "byte", "S": "short", "C": "char", "I": "int", "J": "long", "F": "float", "D": "double"}
BOXED = {"java/lang/Boolean": "Z", "java/lang/Byte": "B", "java/lang/Short": "S", "java/lang/Character": "C", "java/lang/Integer": "I",
         "java/lang/Long": "J", "java/lang/Float": "F", "java/lang/Double": "D", "java/lang/Number": "I"}
TEXTS = ("java/lang/String", "java/lang/CharSequence", "java/lang/Comparable", "java/io/Serializable")
LISTS = {"java/util/List": "ArrayList", "java/util/Collection": "ArrayList", "java/lang/Iterable": "ArrayList", "java/util/ArrayList": "ArrayList",
         "java/util/Set": "HashSet", "java/util/HashSet": "HashSet", "java/util/Map": "HashMap", "java/util/HashMap": "HashMap"}


def generic(sig):
    """The parameter types of a Signature attribute as trees, or None."""
    i = 0

    def one():
        nonlocal i
        c = sig[i]
        i += 1
        if c in PRIMITIVE or c == "V":
            return (c,)
        if c == "[":
            return ("[", one())
        if c == "T":
            j = sig.index(";", i)
            name, i = sig[i:j], j + 1
            return ("T", name)
        if c != "L":
            raise ValueError(c)
        name, args = "", []
        while sig[i] != ";":
            if sig[i] == "<":
                i += 1
                args = []
                while sig[i] != ">":
                    if sig[i] == "*":
                        i += 1
                        args.append(("T", "?"))
                        continue
                    i += sig[i] in "+-"
                    args.append(one())
                i += 1
            else:
                name += "$" if sig[i] == "." else sig[i]
                i += 1
        i += 1
        return ("L", name, args)
    try:
        i = sig.index("(") + 1
        out = []
        while sig[i] != ")":
            out.append(one())
        return out
    except (ValueError, IndexError):
        return None


def tree(desc):
    return ("[", tree(desc[1:])) if desc[0] == "[" else ("L", desc[1:-1], []) if desc[0] == "L" else (desc,)


def erased(t):
    return "[" + erased(t[1]) if t[0] == "[" else "L%s;" % t[1] if t[0] == "L" else "Ljava/lang/Object;" if t[0] == "T" else t[0]


class Inputs:
    def __init__(self, path, package, size, anything=False):
        self.path, self.package, self.size, self.anything = path, package, size, anything
        self.params, self.lines, self.said, self.guess, self.n = [], [], [], False, 0
        self.free = False           # an object whose fields the tool fills

    def name(self, kind):
        self.n += 1
        return "ap%s%d" % (kind, self.n)

    def param(self, kind):
        p = self.name("p")
        self.params.append((kind, p))
        return p

    def note(self, text):
        if text not in self.said:
            self.said.append(text)

    def let(self, kind, e):
        v = self.name("v")
        self.lines.append("final %s %s = %s;" % (kind, v, e))
        return v

    def source(self, name):
        """How Java source of the package names a class."""
        c = self.path.get(name)
        if c is None:
            if name.startswith("java/") and "$" not in name:
                return name.replace("/", ".")
            raise No("the class %s has no class file here" % name.replace("/", "."))
        if name in c.inner:
            outer, simple, _ = c.inner[name]
            if not simple or not outer:
                raise No("%s is a local or anonymous class" % name.replace("/", "."))
            return self.source(outer) + "." + simple
        if not c.flags & 1 and name.rpartition("/")[0] != self.package.replace(".", "/"):
            raise No("the class %s is not visible from the method's package" % name.replace("/", "."))
        return name.replace("/", ".")

    def type(self, desc):
        many = len(desc) - len(desc.lstrip("["))
        base = desc[many:]
        return (PRIMITIVE.get(base) or self.source(base[1:-1])) + "[]" * many

    def value(self, desc, sig=None, depth=0):
        """An expression for a value of this type."""
        sig = sig if sig and (sig[0] == "T" or sig[0] == desc[0]) else tree(desc)
        if desc in PRIMITIVE:
            return self.param(desc)
        if sig[0] == "T":
            self.guess = True
            self.note("values of a type parameter are texts")
            if desc == "Ljava/lang/Object;":
                return self.value("Ljava/lang/String;", None, depth)
            sig = tree(desc)
        if desc[0] == "[":
            return self.array(desc, sig, depth)
        name = desc[1:-1]
        if name in TEXTS:
            self.note("texts have at most %d characters" % self.size)
            if name != "java/lang/String":
                self.guess = self.guess or name == "java/lang/Comparable"
                self.note("a %s is a String" % name.rpartition("/")[2])
            return self.param("s")
        if name in BOXED:
            if name == "java/lang/Number":
                self.note("a Number is an Integer")
                name = "java/lang/Integer"
            return "%s.valueOf(%s)" % (name.replace("/", "."), self.param(BOXED[name]))
        if name == "java/lang/Object":
            self.note("an Object is a String or an Integer")
            which, a, b = self.param("Z"), self.value("Ljava/lang/String;", None, depth), self.param("I")
            return self.let("java.lang.Object", "%s ? (java.lang.Object) %s : (java.lang.Object) java.lang.Integer.valueOf(%s)" % (which, a, b))
        if name == "java/lang/Class":
            self.note("a Class is String.class")
            return "java.lang.String.class"
        if name in LISTS:
            return self.collection(LISTS[name], sig[2] if sig[0] == "L" else [], depth)
        return self.object(name, depth)

    def array(self, desc, sig, depth):
        base = desc[1:]
        self.note("arrays have at most %d elements" % self.size)
        if self.anything:
            self.free = self.free or base[0] == "L" and base[1:-1] not in TEXTS
            return self.param(desc)
        n, size = self.param("I"), self.size if base in PRIMITIVE else min(self.size, 2)
        self.lines.append("if (%s < 0 || %s > %d) return null;" % (n, n, size))
        dims = self.type(base)
        at = dims.index("[") if "[" in dims else len(dims)
        v = self.let(self.type(desc), "new %s[%s]%s" % (dims[:at], n, dims[at:]))
        for k in range(size):
            e = self.value(base, sig[1], depth + 1)
            self.lines.append("if (%s > %d) %s[%d] = %s;" % (n, k, v, k, e))
        return v

    def collection(self, kind, args, depth):
        if depth > 1:
            raise No("collections inside collections")
        self.note("collections have at most 2 elements")
        self.guess = self.guess or not args
        args = args or [("L", "java/lang/String", [])] * 2
        kind, two = "java.util." + kind, kind == "HashMap"
        n = self.param("I")
        self.lines.append("if (%s < 0 || %s > 2) return null;" % (n, n))
        each = [", ".join(self.value(erased(a), a, depth + 1) for a in args[:1 + two]) for _ in range(2)]
        made = []           # one for each size: then the size is a fixed number in each, and no code for growing it is followed
        for size in range(3):
            made.append(self.let(kind, "new %s()" % kind))
            self.lines += ["%s.%s(%s);" % (made[-1], "put" if two else "add", e) for e in each[:size]]
        return self.let(kind, "%s == 0 ? %s : %s == 1 ? %s : %s" % (n, made[0], n, made[1], made[2]))

    def object(self, name, depth, avoid=None):
        c = self.path.get(name)
        if c is None:
            raise No("no code of the class %s was found here" % name.replace("/", "."))
        src, want = self.source(name), "L%s;" % name
        if c.super == "java/lang/Enum":
            many = sum(1 for _, fl in c.fields.values() if fl & classfile.ENUM)
            if not many:
                raise No("the enum %s has no constants" % src)
            k = self.param("I")
            self.lines.append("if (%s < 0 || %s >= %d) return null;" % (k, k, many))
            return "%s.values()[%s]" % (src, k)
        if c.flags & (classfile.INTERFACE | classfile.ABSTRACT):
            return self.stand_in(c, src, depth)
        if self.anything:
            self.free = self.free or any(not fl & classfile.STATIC for _, fl in c.fields.values())
            return self.param(want)
        if depth > 2:
            raise No("objects inside objects more than 2 deep")
        made = self.constructor(c, src, depth)
        if made:
            return self.let(src, made)
        for m in sorted((m for m in c.methods if m.static and not m.flags & (classfile.PRIVATE | classfile.SYNTHETIC) and m is not avoid and
                         classfile.types(m.desc)[1] == want), key=lambda m: len(classfile.types(m.desc)[0])):
            kinds = classfile.types(m.desc)[0]
            if len(kinds) > 4 or want in kinds:
                continue
            got = self.attempt(lambda: "%s.%s(%s)" % (src, m.name, ", ".join("(%s) %s" % (self.type(d), self.value(d, None, depth + 1)) for d in kinds)))
            if got:
                self.note("a %s comes from its method %s" % (src.rpartition(".")[2], m.name))
                v = self.let(src, got)
                self.lines.append("if (%s == null) return null;" % v)
                return v
        for f, (d, fl) in c.fields.items():
            if d == want and fl & classfile.STATIC and fl & classfile.FINAL and not fl & classfile.PRIVATE:
                self.note("a %s is its constant %s" % (src.rpartition(".")[2], f))
                return "%s.%s" % (src, f)
        raise No("no way was found to make a %s: no constructor, factory or constant that takes simple arguments" % src)

    def attempt(self, make):
        kept = (list(self.params), list(self.lines), list(self.said), self.guess, self.n)
        try:
            return make()
        except No:
            self.params, self.lines, self.said, self.guess, self.n = kept
            return None

    def constructor(self, c, src, depth):
        """`new C(...)` with a constructor that its package may call; one with more arguments makes more kinds of object."""
        inner = c.inner.get(c.name)
        bound = bool(inner and inner[0] and not inner[2] & classfile.STATIC)
        own = [m for m in c.methods if m.name == "<init>" and not m.flags & (classfile.PRIVATE | classfile.SYNTHETIC)]
        for m in sorted(own, key=lambda m: (not m.flags & 1, -len(classfile.types(m.desc)[0]))):
            kinds = classfile.types(m.desc)[0]
            if len(kinds) > 4 + bound or "L%s;" % c.name in kinds:
                continue

            def make():
                values = ["(%s) %s" % (self.type(d), self.value(d, None, depth + 1)) for d in kinds]
                if bound:
                    return "(%s).new %s(%s)" % (values[0], inner[1], ", ".join(values[1:]))
                return "new %s(%s)" % (src, ", ".join(values))
            got = self.attempt(make)
            if got:
                self.note("a %s is as its constructor (%s) makes it" % (src.rpartition(".")[2], ", ".join(self.type(d).rpartition(".")[2] for d in kinds)))
                return got
        return None

    def stand_in(self, c, src, depth):
        """An object of an interface or abstract class whose methods return one value each, the same at every call."""
        if depth > 1:
            raise No("interfaces inside objects more than 1 deep")
        done, todo, body = set(), [c], []
        while todo:
            k = todo.pop(0)
            if k is None:
                raise No("a class above %s has no code here" % src)
            for m in k.methods:
                kinds, back = classfile.types(m.desc)
                if m.name == "<init>" or m.static or (m.name, len(kinds)) in done:
                    continue
                done.add((m.name, len(kinds)))
                if not m.flags & classfile.ABSTRACT or (m.name, m.desc) in (
                        ("equals", "(Ljava/lang/Object;)Z"), ("hashCode", "()I"), ("toString", "()Ljava/lang/String;")):
                    continue
                text = "" if back == "V" else "return %s;" % self.let(self.type(back), self.value(back, None, depth + 1))
                body.append("%s %s %s(%s) { %s }" % ("public" if m.flags & 1 else "protected" if m.flags & 4 else "", "void" if back == "V" else self.type(back), m.name,
                                                     ", ".join("%s apq%d" % (self.type(d), i) for i, d in enumerate(kinds)), text))
            todo += [self.path.get(k.super)] if k.super and k.super != "java/lang/Object" else []
            todo += [self.path.get(i) for i in k.interfaces]
        if len(body) > 8:
            raise No("the interface %s has more than 8 methods to stand in for" % src)
        self.guess = True
        self.note("a %s is a stand-in: each of its methods returns one value, the same at every call" % src.rpartition(".")[2])
        made = "new %s()" % src if c.flags & classfile.INTERFACE else self.constructor(c, src, depth)
        if not made:
            raise No("no constructor of %s takes simple arguments" % src)
        return self.let(src, "%s { %s }" % (made, " ".join(body)))


class Clauses(translate.Java):
    """The shared Java target; a long may also be compared as it is, char is a number, and len is the length of an array or
    text parameter. Elements of arrays are read when the clause is evaluated, so an ensures clause sees the last ones. A read
    outside an array throws in a method of the harness, which is never a pass. A range is a method with a loop."""

    def __init__(self, params, ret, sized, elements=None, head=(), names=(), made=None):
        self.params, self.ret, self.sized = params, ret, sized
        self.elements, self.head, self.names = elements or {}, list(head), list(names)
        self.bound, self.made = {}, made if made is not None else []

    def name(self, ident):
        if ident in self.bound:
            return self.bound[ident][0], "int", self.bound[ident][1]
        ty = self.ret if ident == "result" else self.params.get(ident)
        if ty is not None and ty.kind == "bv" and ty.width == 64:
            return self.intvar(ident), "int", 65
        return super().name(ident)

    def go(self, n):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "len" and len(n.args) == 1 and not n.keywords:
            a = n.args[0]
            if isinstance(a, ast.Name) and a.id in self.sized:
                return "((long) %s.%s)" % (a.id, self.sized[a.id]), "int", 33
            raise translate.Untranslatable("the length of something that is not a parameter")
        if isinstance(n, ast.Subscript):
            a = n.value
            ty = self.elements.get(a.id) if isinstance(a, ast.Name) and a.id not in self.bound else None
            if ty is None:
                raise translate.Untranslatable("an element of something that is not an array of numbers")
            t = "apAt(%s, %s)" % (a.id, self.want(n.slice, "int")[0])
            return (t, "bool", 1) if ty.kind == "bool" else ("((long) %s)" % t, "int", ty.width + 1)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and any(isinstance(x, ast.Subscript) for x in ast.walk(n)):
                raise translate.Untranslatable("old() of an array's element, which the method can change")
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return self.loop(f == "forall", a[0].id, a[1], a[2], a[3])
        return super().go(n)

    def loop(self, every, var, lo, hi, body):
        (lo, bl), (hi, bh) = self.want(lo, "int"), self.want(hi, "int")
        outer = list(dict.fromkeys(x for x, _ in self.bound.values()))
        me, bits, before = len(self.made), max(bl, bh) + 1, self.bound.get(var)
        q = "apb%d" % me
        self.fit("", bits)
        self.made.append(None)
        self.bound[var] = q, bits
        inner = self.want(body, "bool")[0]
        self.bound.pop(var)
        if before:
            self.bound[var] = before
        self.made[me] = "    static boolean apQ%d(%s) { final long ape = %s; for (long %s = %s; %s < ape; %s++) { if (%s(%s)) return %s; } return %s; }" % (
            me, ", ".join(self.head + ["long %s" % x for x in outer]), hi, q, lo, q, q, "!" if every else "", inner,
            "false" if every else "true", "true" if every else "false")
        return "apQ%d(%s)" % (me, ", ".join(self.names + outer)), "bool", 1


def scalar(desc):
    return Ty("bool") if desc == "Z" else Ty("bv", {"B": 8, "S": 16, "C": 16, "I": 32, "J": 64}[desc], desc != "C") if desc in "BSCIJ" else None


class Harness:
    """The harness for one method, one way to build inputs and one size."""

    def __init__(self, method, path, package, spec, size, anything=False):
        self.m, self.at = method, {}
        b = self.b = Inputs(path, package, size, anything)
        kinds, back = classfile.types(method.desc)
        names, slot = [], 0 if method.static else 1
        for d in kinds:
            names.append(method.names.get(slot, "arg%d" % len(names)))
            slot += 2 if d in ("J", "D") else 1
        sigs = generic(method.signature or "") or []
        sigs = sigs if len(sigs) == len(kinds) else [None] * len(kinds)
        target = b.source(method.owner.name)
        this, args, direct, kept = None, [], [], []       # kept: (type, name) of what make() hands over
        self.shown = []
        if not method.static:
            this = b.name("t")
            e = b.object(method.owner.name, 0, method)
            b.lines.append("final %s %s = %s;" % (target, this, e))
            kept.append((target, this))
            self.shown.append(("this", this))
        for d, s, n in zip(kinds, sigs, names):
            v, e = b.name("a"), b.value(d, s)
            text = "final %s %s = (%s) %s;" % (b.type(d), v, b.type(d), e)
            if d in PRIMITIVE:
                direct.append(text)
            else:
                b.lines.append(text)
                kept.append((b.type(d), v))
            args.append(v)
            self.shown.append((n, v))
        self.direct = direct
        helpers, inside, call = self.clauses(spec, list(zip(kinds, names, args)), back)
        kind = lambda k: "java.lang.String" if k == "s" else b.type(k)
        head = ", ".join("%s %s" % (kind(k), p) for k, p in b.params)
        rows = ["package %s;" % package if package else "", '@SuppressWarnings({"unchecked", "rawtypes"})', "class AnyProofHarness {"] + helpers
        rows.append("    static void check(%s) throws java.lang.Throwable {" % head)
        rows.append("        " + " ".join("final %s aprec_%s = %s;" % (PRIMITIVE[k], p, p) for k, p in b.params if k in PRIMITIVE))
        for k, p in b.params:
            if k == "s":
                rows.append("        if (%s.length() > %d) return;" % (p, size))
                rows.append("        final int aprec_%s_n = %s.length(); " % (p, p) + " ".join(
                    "final char aprec_%s_%d = %s.length() > %d ? %s.charAt(%d) : 0;" % (p, i, p, i, p, i) for i in range(size)))
        rows += ["        " + x for x in direct]
        if kept:        # what is built may refuse its arguments: that says nothing about the method
            rows.append("        final java.lang.Object[] apall = make(%s);" % ", ".join(p for _, p in b.params))
            rows.append("        if (apall == null) return;")
            rows += ["        final %s %s = (%s) apall[%d];" % (t, v, t, i) for i, (t, v) in enumerate(kept)]
        rows += ["        if (!apPre%d(%s)) return;" % (k, call) for k in range(len(self.texts["requires"]))]
        invoke = "%s.%s(%s)" % (target if method.static else this, method.name, ", ".join(args))
        rows.append("        " + (invoke + ";" if back == "V" else "final %s apr = %s;" % (b.type(back), invoke)))
        for k in range(len(self.texts["ensures"])):
            rows.append("        assert apPost%d(%s);" % (k, ", ".join(([call] if call else []) + (["apr"] if back != "V" and scalar(back) else []))))
            self.at[len(rows)] = k
        rows.append("        assert false;")
        self.end = len(rows)
        rows.append("    }")
        if kept:
            rows.append("    static java.lang.Object[] make(%s) {" % head)
            rows.append("        try {")
            rows += ["            " + x for x in b.lines]
            rows.append("            return new java.lang.Object[] {%s};" % ", ".join(v for _, v in kept))
            rows.append("        } catch (java.lang.Throwable apx) { return null; }")
            rows.append("    }")
        self.text = "\n".join(rows + ["}"]) + "\n"
        self.name, self.entry = (package + "." if package else "") + "AnyProofHarness", "check"

    def clauses(self, spec, params, back):
        """The clauses as methods of their own over the parameters, so that no parameter's name hides a package."""
        from .universal import c_ops
        self.texts = {"requires": [], "ensures": []}
        if not spec.get("requires") and not spec.get("ensures"):
            return [], [], ""
        names = [n for _, n, _ in params]
        if len(set(names)) != len(names) or "result" in names or any(n.startswith("ap") and n[-1:].isdigit() for n in names):
            raise translate.Untranslatable("the names of the parameters")
        numbers = {n: scalar(d) for d, n, _ in params if scalar(d)}
        sized = {n: "length" if d[0] == "[" else "length()" for d, n, _ in params if d[0] == "[" or d == "Ljava/lang/String;"}
        inside = [(self.b.type(d), n, v) for d, n, v in params if n in numbers or n in sized]
        head, call = ["%s %s" % (t, n) for t, n, _ in inside], ", ".join(v for _, _, v in inside)
        out = translate.Java.HELPERS.rstrip("\n").split("\n")
        result = scalar(back) if back != "V" and scalar(back) else Ty("void")
        elements = {n: scalar(d[1:]) for d, n, _ in params if d[0] == "[" and scalar(d[1:])}
        for d in sorted({d[1:] for d, n, _ in params if n in elements}):
            out.append("    static %s apAt(%s[] a, long i) { return a[i < 0 || i > 2147483647L ? -1 : (int) i]; }" % (PRIMITIVE[d], PRIMITIVE[d]))
        made, own = [], [n for _, n, _ in inside]
        for key, name, back_ in (("requires", "apPre", Ty("void")), ("ensures", "apPost", result)):
            more = ["%s result" % PRIMITIVE[back]] if key == "ensures" and result.kind != "void" else []
            c = Clauses(numbers, back_, sized, elements, head + more, own + (["result"] if more else []), made)
            for k, x in enumerate(spec.get(key, [])):
                t = c.clause(c_ops(x))
                self.texts[key].append(t)
                out.append("    static boolean %s%d(%s) { return %s; }" % (name, k, ", ".join(head + more), t))
        return out + made, inside, call

    def show(self, values, literal):
        """The inputs for a reader: each parameter as it was built from the numbers and texts."""
        text = {p: literal(k, values[p]) for k, p in self.b.params}
        lines, filled = {}, {}
        for x in self.b.lines + self.direct:
            m = re.match(r"final (.+?) (ap[vta]\d+) = (.*);$", x)
            if m:
                lines[m[2]] = m[3]
            m = re.match(r"if \((\w+) > (\d+)\) (\w+)\[\d+\] = (.*);$", x)
            if m and values[m[1]] > int(m[2]):
                filled.setdefault(m[3], []).append(m[4])
            m = re.match(r"(\w+)\.(?:add|put)\((.*)\);$", x)
            if m:
                filled.setdefault(m[1], []).append(m[2])

        def put(e, deep=0):
            def one(m):
                w = m[0]
                if w in text:
                    return re.sub(r"^\((?:int|byte|short|long)\) \((-?\d+)L?\)$", r"\1", text[w])
                if re.match(r"new (java\.util\.\w+\(\)|[\w.]+\[ap)", lines.get(w, "")):
                    return "{%s}" % ", ".join(put(y, deep + 1) for y in filled.get(w, []))
                m = re.match(r"(ap\w+) == 0 \? (\w+) : \w+ == 1 \? (\w+) : (\w+)$", lines.get(w, ""))
                if m:
                    return put(m[2 + values[m[1]]], deep + 1)
                return put(lines[w], deep + 1) if w in lines and deep < 8 else w
            return re.sub(r"\bap[pvta]\d+\b", one, e)
        return {n: re.sub(r"^\((?:[\w.]+)(?:\[\])*\) ", "", put(lines[v]))[:200] for n, v in self.shown}
