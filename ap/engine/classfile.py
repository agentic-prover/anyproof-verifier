"""Reading Java class files: which methods have code, at which lines, what they call and which static fields they use.

Class files are the compiler's own account of a program, so overloads, inner classes and erased types need no guessing."""
import os
import struct
import zipfile

PRIVATE, STATIC, FINAL, SYNCHRONIZED, NATIVE, INTERFACE, ABSTRACT, SYNTHETIC, ENUM = (
    0x2, 0x8, 0x10, 0x20, 0x100, 0x200, 0x400, 0x1000, 0x4000)
# operand bytes of every instruction, but for tableswitch, lookupswitch and wide
SIZE = [0] * 16 + [1, 2, 1, 2, 2] + [1] * 5 + [0] * 28 + [1] * 5 + [0] * 73 + [2] + [0] * 20 + [2] * 16 + [1, None, None] + [0] * 6 + [
    2] * 7 + [4, 4, 2, 1, 2, 0, 0, 2, 2, 0, 0, None, 3, 2, 2, 4, 4]
GETSTATIC, PUTSTATIC, GETFIELD, PUTFIELD, VIRTUAL, SPECIAL, STATICALLY, INTERFACES, DYNAMIC, NEW, ATHROW, MONITOR = (
    178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 191, 194)


class Method:
    __slots__ = ("owner", "name", "desc", "flags", "code", "lines", "handlers", "names", "at", "signature", "_ops")

    def __init__(self, owner, name, desc, flags, at):
        self.owner, self.name, self.desc, self.flags, self.at = owner, name, desc, flags, at
        self.code, self.lines, self.handlers, self.names, self.signature, self._ops = None, [], [], {}, None, None

    @property
    def key(self):
        return "%s.%s:%s" % (self.owner.name.replace("/", "."), self.name, self.desc)

    @property
    def static(self):
        return bool(self.flags & STATIC)

    def line(self, pc):
        got = None
        for start, n in self.lines:
            if start <= pc:
                got = n
        return got

    def ops(self):
        """[(pc, opcode, reference or None)]; a reference is (class, name, descriptor) or a class name."""
        if self._ops is None:
            self._ops = out = []
            c, i = self.code or b"", 0
            while i < len(c):
                op, ref, size = c[i], None, None
                if op < len(SIZE):
                    size = SIZE[op]
                if op == 0xaa:
                    k = (i + 4) & ~3
                    lo, hi = struct.unpack(">ii", c[k + 4:k + 12])
                    size = k + 12 + 4 * (hi - lo + 1) - i - 1
                elif op == 0xab:
                    k = (i + 4) & ~3
                    size = k + 8 + 8 * struct.unpack(">i", c[k + 4:k + 8])[0] - i - 1
                elif op == 0xc4:
                    size = 5 if c[i + 1] == 0x84 else 3
                if size is None:
                    raise ValueError("instruction %d" % op)
                if GETSTATIC <= op <= DYNAMIC or op in (NEW, 189, 192, 193):
                    ref = self.owner.ref(struct.unpack(">H", c[i + 1:i + 3])[0])
                out.append((i, op, ref))
                i += size + 1
        return self._ops


class Class:
    def __init__(self, data):
        self.data = data
        if data[:4] != b"\xca\xfe\xba\xbe":
            raise ValueError("not a class file")
        n, at = struct.unpack(">H", data[8:10])[0], 10
        self.pool = pool = [None] * n
        i = 1
        while i < n:
            tag = data[at]
            if tag == 1:
                size = struct.unpack(">H", data[at + 1:at + 3])[0]
                pool[i] = (1, data[at + 3:at + 3 + size].decode("utf-8", "replace"))
                at += 3 + size
            elif tag in (3, 4, 9, 10, 11, 12, 17, 18):
                pool[i] = (tag,) + struct.unpack(">HH", data[at + 1:at + 5])
                at += 5
            elif tag in (5, 6):
                pool[i] = (tag,)
                at += 9
                i += 1
            elif tag in (7, 8, 16, 19, 20):
                pool[i] = (tag, struct.unpack(">H", data[at + 1:at + 3])[0])
                at += 3
            elif tag == 15:
                pool[i] = (tag, data[at + 1], struct.unpack(">H", data[at + 2:at + 4])[0])
                at += 4
            else:
                raise ValueError("constant %d" % tag)
            i += 1
        u2 = lambda k: struct.unpack(">H", data[k:k + 2])[0]
        self.flags, self.name = u2(at), self.text(pool[u2(at + 2)][1])
        self.super = self.text(pool[u2(at + 4)][1]) if u2(at + 4) else None
        k = u2(at + 6)
        self.interfaces = [self.text(pool[u2(at + 8 + 2 * j)][1]) for j in range(k)]
        at += 8 + 2 * k
        self.fields, self.methods, self.inner, self.source, self.boot, self.private_at = {}, [], {}, None, [], []
        for kind in (0, 1):
            count, at = u2(at), at + 2
            for _ in range(count):
                flags, name, desc = u2(at), self.text(u2(at + 2)), self.text(u2(at + 4))
                m = Method(self, name, desc, flags, at)
                if kind:
                    self.methods.append(m)
                else:
                    self.fields[name] = (desc, flags)
                many, at = u2(at + 6), at + 8
                for _ in range(many):
                    what, size = self.text(u2(at)), struct.unpack(">I", data[at + 2:at + 6])[0]
                    if what == "Code" and kind:
                        self.read_code(m, at + 6, u2)
                    elif what == "Signature" and kind:
                        m.signature = self.text(u2(at + 6))
                    at += 6 + size
        many, at = u2(at), at + 2
        for _ in range(many):
            what, size, b = self.text(u2(at)), struct.unpack(">I", data[at + 2:at + 6])[0], at + 6
            if what == "InnerClasses":
                for j in range(u2(b)):
                    c, outer, name, fl = (u2(b + 2 + 8 * j + 2 * q) for q in range(4))
                    # (outer class or None, simple name or None, flags)
                    self.inner[self.text(pool[c][1])] = (outer and self.text(pool[outer][1]), name and self.text(name), fl)
                    self.private_at.append(b + 2 + 8 * j + 6)
            elif what == "SourceFile":
                self.source = self.text(u2(b))
            elif what == "BootstrapMethods":
                k = b + 2
                for j in range(u2(b)):
                    h, args = pool[u2(k)], u2(k + 2)
                    self.boot.append(self.ref(h[2]))
                    k += 4 + 2 * args
            at += 6 + size

    def read_code(self, m, at, u2):
        size = struct.unpack(">I", self.data[at + 4:at + 8])[0]
        m.code = self.data[at + 8:at + 8 + size]
        at += 8 + size
        for j in range(u2(at)):
            a, b, h, t = (u2(at + 2 + 8 * j + 2 * q) for q in range(4))
            m.handlers.append((a, b, h, t and self.text(self.pool[t][1])))
        at += 2 + 8 * u2(at)
        many, at = u2(at), at + 2
        for _ in range(many):
            what, size = self.text(u2(at)), struct.unpack(">I", self.data[at + 2:at + 6])[0]
            if what == "LineNumberTable":
                m.lines += [(u2(at + 8 + 4 * j), u2(at + 10 + 4 * j)) for j in range(u2(at + 6))]
            elif what == "LocalVariableTable":
                for j in range(u2(at + 6)):
                    start, _, name, _, slot = (u2(at + 8 + 10 * j + 2 * q) for q in range(5))
                    if start == 0:
                        m.names[slot] = self.text(name)
            at += 6 + size
        m.lines.sort()

    def text(self, i):
        return self.pool[i][1]

    def ref(self, i):
        c = self.pool[i]
        if c[0] == 7:
            return self.text(c[1])
        if c[0] in (17, 18):
            nt = self.pool[c[2]]
            return ("<dynamic>", c[1], self.text(nt[2]))
        nt = self.pool[c[2]]
        return (self.text(self.pool[c[1]][1]), self.text(nt[1]), self.text(nt[2]))

    def opened(self):
        """The class file with private members package-private, so that a harness of the package can name them. A
        private method becomes final: were a subclass to declare the same one, loading it would fail."""
        data = bytearray(self.data)

        def put(at, flags):
            data[at:at + 2] = struct.pack(">H", flags)
        for m in self.methods:
            if m.flags & PRIVATE:
                put(m.at, m.flags & ~PRIVATE | (FINAL if not m.static and m.name != "<init>" and not self.flags & INTERFACE else 0))
        for at in self.private_at:
            put(at, struct.unpack(">H", data[at:at + 2])[0] & ~PRIVATE)
        return bytes(data)


def types(desc):
    """(parameter descriptors, result descriptor)."""
    out, i = [], 1
    while desc[i] != ")":
        j = i
        while desc[j] == "[":
            j += 1
        j = desc.index(";", j) + 1 if desc[j] == "L" else j + 1
        out.append(desc[i:j])
        i = j
    return out, desc[i + 1:]


class Path:
    """A class path: directories and archives, asked in order."""

    def __init__(self, places):
        self.places, self.seen, self.zips = [p for p in places if os.path.exists(p)], {}, {}

    def where(self, name):
        """(place, bytes) of a class by its internal name, or None."""
        for p in self.places:
            if os.path.isdir(p):
                full = os.path.join(p, name + ".class")
                if os.path.isfile(full):
                    with open(full, "rb") as fh:
                        return p, fh.read()
            else:
                try:
                    if p not in self.zips:
                        self.zips[p] = zipfile.ZipFile(p)
                    return p, self.zips[p].read(name + ".class")
                except (KeyError, zipfile.BadZipFile, OSError):
                    pass
        return None

    def get(self, name):
        name = name.replace(".", "/")
        if name not in self.seen:
            hit = self.where(name)
            try:
                self.seen[name] = Class(hit[1]) if hit else None
            except (ValueError, IndexError, struct.error, TypeError):
                self.seen[name] = None
        return self.seen[name]

    def method(self, key):
        """The method for JBMC's name of it, pkg.Class$Inner.name:(desc)ret."""
        head, _, desc = key.partition(":")
        cls, _, name = head.rpartition(".")
        c = self.get(cls)
        return next((m for m in c.methods if m.name == name and m.desc == desc), None) if c else None
