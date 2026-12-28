"""Ada (GNAT), tested against its contract. The proof tool for Ada is the plug-in `gnatprove`.

    -- requires: lo <= hi
    -- ensures: result >= lo && result <= hi
    function Clamp (X, Lo, Hi : Integer) return Integer is ...

What is read and what can be called
-----------------------------------
AnyProof sees one file, never its partner. A file has one of three shapes, after its `with`, `use`
and `pragma` lines:

* `package body P is ... end P;` (an .adb file). Every function or procedure declared directly in
  the body can be called, also one that the specification does not show. The specification is in
  another file, so a type declared there is not known here: a function that needs it is reported
  unsupported, and if other text of the body needs it the file does not compile and nothing is run.
* `package P is ... end P;` (an .ads file). Only expression functions, `function F (X : T) return T
  is (...)`, have their code here. A declaration whose body is elsewhere is reported unsupported,
  and the file is run only if every subprogram of it has its code here.
* one or more library-level functions or procedures (an .adb file, no package).

Not called: a generic subprogram or one in a generic package, an overloaded name, an operator, a
body that is `separate`, a renaming, an instance, a subprogram inside another subprogram or inside
a nested package (listed only when a contract is written above it), a parameter of mode `out` (it
has no value before the call). A procedure is called when its parameters are `in` or `in out`; in
its clauses `x` is the value after the call and `old(x)` the one before; `result` has no value.
Every parameter is given a value, so a default value is not used.

Types of parameters: Integer, Natural, Positive, Short_Integer, Short_Short_Integer, Long_Integer,
Long_Long_Integer, the sized integers of Interfaces, Boolean, Float, Long_Float, String, integer
types and subtypes that the file declares with static bounds (`range 1 .. 100`, `mod 256`), and
unconstrained one-dimensional arrays of these scalars that the file declares. Any other type (an
enumeration, a record, an access type, a constrained array, a type with a predicate) is refused.

Names are compared without case, as in Ada: `x` in a clause is the parameter X. Clauses count list
elements from 0: `xs[k]` is the element Xs (Xs'First + k). The arrays passed start at the first
value of their index type (1 for Positive and String, 0 for Natural) or at 1 if that value is
negative; other lower bounds are not tried.

How a run is made, and who evaluates what
-----------------------------------------
The text is compiled as a package body: unchanged for the first shape; `package P` becomes `package
body P` and the word `private` is blanked for the second; `package body Ap_Unit is` and `end
Ap_Unit;` are put around the third. One procedure, Ap_Run, is added after the last declaration. It
reads the inputs, calls the real function and prints what came back. No clause is written in Ada:
`requires` and `ensures` are evaluated by Python with unbounded integers and exact fractions.

The compiler is run with -gnat2022 -gnato11 -gnata: arithmetic overflow, range, index, division and
access checks are on, and so are assertions, preconditions and postconditions. An overflow of a
signed type is therefore an error of the function; a modular type wraps silently, as the language
says, and shows as a violated clause.

Failures and declining
----------------------
* A failure (clause -1): Constraint_Error, Program_Error or Storage_Error (stack overflow included)
  raised by a check of the compiler or by the run-time library, a failed `pragma Assert`,
  postcondition, predicate or loop invariant, and a failed precondition of a called subprogram.
* Declining: an exception that a `raise` in the file raised, predefined or not. GNAT marks `raise E;`
  with the message "explicit raise"; `raise E with "text"` is recognised by that text. An exception
  that could be either ends the run as not tested. A failed `Pre` aspect of the function itself also
  counts as declining: the input is outside what the function accepts.

A file is not run when it names a library unit other than those in `PURE` below, uses tasks,
protected objects, `delay`, imported or machine code, addresses or `pragma Suppress`, or has a
variable at package level (state kept between calls). A failure is run a second time, alone, in a
new process, and is reported only if it repeats.
"""
import ast
import json
import math
import os
import random
import re
import struct
import subprocess
import sys

from ..langtest import Language, Unreadable
from .lua import NoValue, Opaque, check, evaluate, truth
from .. import procs

WANTED = 200
RUN_SECONDS = 20
BUILD_SECONDS = 90
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

# library units with nothing but computation
PURE = re.compile(r"^(?:ada|interfaces|ada\.numerics(?:\.(?!.*random).*)?|ada\.characters(?:\..*)?|ada\.strings"
                  r"(?:\.(?!.*text_io).*)?|ada\.containers(?:\..*)?|ada\.assertions|ada\.iterator_interfaces)$")
# words that reach outside the function or switch the checks off (reserved words and names)
OUTSIDE = {"task", "protected", "delay", "select", "accept", "abort", "requeue", "entry", "import", "machine_code", "asm",
           "suppress", "suppress_all", "unchecked_conversion", "unchecked_deallocation", "address", "unrestricted_access",
           "unchecked_access", "external_name", "link_name", "linker_options", "volatile", "atomic", "code_address"}
RESERVED = set("""abort abs abstract accept access aliased all and array at begin body case constant declare delay delta
digits do else elsif end entry exception exit for function generic goto if in interface is limited loop mod new not null of
or others out overriding package parallel pragma private procedure protected raise range record rem renames requeue return
reverse select separate some subtype synchronized tagged task terminate then type until use when while with xor""".split())


class No(Exception):
    """The text is not read with certainty."""


# ------------------------------------------------------------------ tokens

TOKEN = re.compile(r'\s+|--[^\n]*|(?P<str>"(?:[^"\n]|"")*")|(?P<num>\d[\d_]*(?:#[0-9A-Fa-f_.]+#|\.\d[\d_]*)?(?:[eE][+-]?\d+)?)|'
                   r"(?P<id>[^\W\d]\w*)|(?P<sym>=>|\.\.|\*\*|:=|/=|>=|<=|<<|>>|<>|[^\s\w])")


class Tok:
    __slots__ = ("kind", "text", "low", "at", "end")

    def __init__(self, kind, text, at, end):
        self.kind, self.text, self.at, self.end = kind, text, at, end
        self.low = text.lower() if kind == "id" else text


def tokens(text):
    out, i = [], 0
    while i < len(text):
        if text[i] == "'" and i + 2 < len(text) and text[i + 2] == "'":
            last = out[-1] if out else None
            name = last is not None and (last.kind == "id" and (last.low not in RESERVED or last.low == "all")
                                         or last.text in (")", "]") or last.kind == "str")
            if not name:        # after a name, ' starts an attribute or a qualified expression
                out.append(Tok("chr", text[i:i + 3], i, i + 3))
                i += 3
                continue
        m = TOKEN.match(text, i)
        if m is None:
            raise No("a character that is not Ada text")
        if m.lastgroup:
            if m.lastgroup == "sym" and m.group(0) == '"':
                raise No("a string that is not closed")
            out.append(Tok(m.lastgroup, m.group(0), i, m.end()))
        i = m.end()
    return out


# ------------------------------------------------------------------ structure

class Sub:
    """One declaration of a function or procedure: token positions, and where it stands."""

    def __init__(self, **k):
        self.name = self.word = self.form = None    # form: body, decl, expr, or a word for what it is
        self.params, self.ret, self.aspects, self.inside, self.generic = [], None, None, [], False
        self.private = False
        self.__dict__.update(k)


class File:
    """The structure of a file; raises No when it is not one of the shapes above."""

    def __init__(self, text):
        self.text, self.t = text, tokens(text)
        self.withs, self.uses, self.subs, self.state, self.types, self.numbers = [], [], [], [], [], {}
        self.unit = self.shape = self.start = self.end = self.begin = self.private = self.is_ = None
        self.aspects_of_unit = None
        self.units = 0
        self.walk(self.context())

    def tok(self, i):
        return self.t[i] if 0 <= i < len(self.t) else Tok("end", "", len(self.text), len(self.text))

    def to(self, i, *stop):
        """The first token at or after i, outside brackets, whose text is one of `stop`."""
        depth = 0
        while i < len(self.t):
            x = self.t[i]
            if depth == 0 and x.low in stop and x.kind in ("id", "sym"):
                return i
            if x.kind == "sym":
                depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(x.text, 0)
                if depth < 0:
                    raise No("brackets that do not match")
            i += 1
        raise No("a declaration that does not end")

    def context(self):
        i = 0
        while True:
            x = self.tok(i)
            if x.low in ("limited", "private") and self.tok(i + 1).low in ("with", "private"):
                i += 1
                continue
            if x.low in ("with", "use", "pragma"):
                e = self.to(i, ";")
                if x.low == "with" or x.low == "use" and self.tok(i + 1).low not in ("type", "all"):
                    names = "".join(y.low for y in self.t[i + 1:e]).split(",")
                    (self.withs if x.low == "with" else self.uses).extend(names)
                i = e + 1
                continue
            break
        self.start = self.tok(i).at
        return i

    def walk(self, i):
        frames = []         # [kind, name, begun, generic]
        generic, since = False, None
        n = len(self.t)
        while i < n:
            x = self.t[i]
            prev = self.tok(i - 1).low if i else ""
            top = frames[-1] if frames else None
            if x.kind == "sym" and x.text in "([":
                i = self.close(i) + 1
                continue
            if x.kind != "id":
                i += 1
                continue
            w = x.low
            if not frames and w not in ("package", "function", "procedure", "generic", "separate", "overriding", "not",
                                        "pragma", "with", "private", "type", "use"):
                raise No("text outside a compilation unit")
            if w == "separate" and not frames:
                raise No("a separate body, whose parent is in another file")
            if w == "pragma":
                i = self.to(i, ";") + 1
                continue
            if w == "generic":
                generic, since = True, x.at
                i += 1
                continue
            if w in ("function", "procedure") and prev not in ("access", "with") and not (
                    prev == "protected" and self.tok(i - 2).low == "access"):
                i = self.subprogram(i, frames, generic)
                if generic:         # its text starts at the word generic
                    next(s for s in reversed(self.subs) if s.generic and s.at == x.at).start = since
                generic = False
                continue
            if w in ("function", "procedure"):      # an access type or a formal subprogram
                i += 1
                continue
            if w == "package" and prev != "with":
                i = self.package(i, frames, generic)
                generic = False
                continue
            if w == "package":
                i = self.to(i, ";") + 1
                continue
            if w in ("task", "protected"):
                raise No("tasks or protected objects")
            if w == "end":
                if not frames:
                    raise No("an end without a beginning")
                kind = frames.pop()
                j = i + 1
                if kind[0] == "record":
                    if self.tok(j).low != "record":
                        raise No("an end that does not match")
                    i = j + 1
                    continue
                word = self.tok(j).low
                if (word if word in ("if", "case", "loop", "select", "return") else None) != (
                        kind[0] if kind[0] in ("if", "case", "loop", "select", "return") else None):
                    raise No("an end that does not match")
                e = self.to(j, ";")
                if kind[0] in ("body", "package") and kind[4] is not None:
                    kind[4].end = self.t[e].end
                if kind[0] == "package" and not frames:
                    self.end = x.at
                    if kind[2] is not None:
                        self.begin = kind[2]
                i = e + 1
                continue
            if w == "begin":
                if top and top[0] in ("body", "package", "declare") and top[2] is None:
                    top[2] = x.at
                else:
                    frames.append(["block", None, x.at, False, None])
            elif w in ("declare", "if", "case", "loop", "select"):
                frames.append([w, None, None, False, None])
            elif w == "do":
                frames.append(["return" if self.returns(i) else "block", None, x.at, False, None])
            elif w == "record" and prev != "null":
                frames.append(["record", None, None, False, None])
            elif w == "private" and top and top[0] == "package" and len(frames) == 1 and self.tok(i + 1).low not in (
                    "with",) and prev not in ("is", "limited", "tagged", "abstract", "with", "and", "new"):
                self.private = x.at
            elif top and top[0] == "package" and top[2] is None and not generic:
                done = self.declaration(i, frames)
                if done:
                    i = done
                    continue
            i += 1
        if frames:
            raise No("a unit that does not end")
        if not self.units:
            raise No("no package, function or procedure")
        if self.units > 1 and self.shape != "subprograms":
            raise No("more than one compilation unit in the file")

    def returns(self, i):
        """Whether the `do` at i belongs to an extended return statement."""
        depth = 0
        for x in reversed(self.t[:i]):
            if x.kind == "sym":
                depth += {")": 1, "]": 1, "(": -1, "[": -1}.get(x.text, 0)
                if depth == 0 and x.text == ";":
                    return False
            elif depth == 0 and x.low == "return":
                return True
        return False

    def close(self, i):
        depth = 0
        for j in range(i, len(self.t)):
            if self.t[j].kind == "sym":
                depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(self.t[j].text, 0)
                if depth == 0:
                    return j
        raise No("brackets that do not match")

    def unit_seen(self, shape, name, generic):
        self.units += 1
        if self.shape and self.shape != shape:
            raise No("more than one compilation unit in the file")
        self.shape = shape
        self.unit = name
        if generic and shape != "subprograms":
            raise No("a generic package")

    def package(self, i, frames, generic):
        j = i + 1
        body = self.tok(j).low == "body"
        j += 1 if body else 0
        k = self.to(j, "is", ";", "renames", "with")
        name = "".join(x.text for x in self.t[j:k])
        head = k
        if self.tok(k).low == "with":
            k = self.to(k, "is", ";")
        if self.tok(k).low != "is" or self.tok(k + 1).low in ("new", "separate"):
            if not frames:
                raise No("an instance or a renaming as the unit")
            return self.to(k, ";") + 1
        if not frames:
            self.unit_seen("body" if body else "spec", name, generic)
            self.is_ = self.t[k].at
            self.package_word = self.t[i].end
            if head != k:
                self.aspects_of_unit = (self.t[head].at, self.t[k].at)
        frames.append(["package", name, None, generic or bool(frames and frames[-1][3]), None])
        return k + 1

    def subprogram(self, i, frames, generic):
        s = Sub(word=self.t[i].low, at=self.t[i].at, start=self.t[i].at)
        for back in ("overriding", "not"):
            if self.tok(i - 1).low == back:
                i -= 1
                s.start = self.t[i].at
        i = next(k for k in range(i, len(self.t)) if self.t[k].low == s.word)
        j = i + 1
        name = []
        while self.tok(j).kind in ("id", "str") and self.tok(j).low not in ("is", "return", "with", "renames") or self.tok(j).text == ".":
            name.append(self.tok(j).text)
            j += 1
        s.name = "".join(name)
        if not s.name:
            raise No("a subprogram without a name")
        if self.tok(j).text == "(":
            e = self.close(j)
            s.params = self.parameters(j + 1, e)
            j = e + 1
        if self.tok(j).low == "return":
            k = self.to(j, "is", ";", "with", "renames")
            s.ret = self.span(j + 1, k)
            j = k
        s.inside = [(f[0], f[1]) for f in frames]
        s.generic = generic or any(f[3] for f in frames)
        s.private = self.private is not None
        k = self.to(j, "is", ";", "with", "renames")
        s.header = self.t[k].at         # where aspects go when the header has none
        if self.tok(k).low == "with":
            s.aspects = (self.t[k].at, k)
            k = self.to(k + 1, "is", ";")
            s.aspects += (k,)
        s.stop = self.t[k].at
        self.subs.append(s)
        after = self.tok(k + 1).low
        if self.tok(k).text == ";":
            s.form = "decl"
        elif self.tok(k).low == "renames":
            s.form = "renaming"
        elif after in ("new", "separate", "abstract", "null", "<>"):
            s.form = {"new": "instance", "null": "null procedure"}.get(after, after)
        elif after == "(":
            s.form = "expr"
        else:
            s.form = "body"
        if not frames:
            if s.form != "body" and s.form != "expr":
                raise No("a library-level subprogram without its body")
            self.unit_seen("subprograms", s.name, generic)
        if s.form != "body":
            if s.form == "expr":
                e = self.close(k + 1) + 1
                if self.tok(e).low == "with":
                    s.aspects = (self.t[e].at, e, self.to(e + 1, ";"))
                elif self.tok(e).text != ";":
                    raise No("an expression function that is not read")
                s.header = self.tok(e).at
            e = self.to(k, ";")
            s.end = self.t[e].end
            return e + 1
        frames.append(["body", s.name, None, s.generic, s])
        return k + 1

    def span(self, i, j):
        """The source text of tokens i..j-1 without comments."""
        return " ".join(x.text for x in self.t[i:j]).replace(" . ", ".").replace(" ' ", "'")

    def parameters(self, i, e):
        out = []
        while i < e:
            j = self.to(i, ";") if any(x.text == ";" for x in self.t[i:e]) else e
            j = min(j, e)
            c = next((k for k in range(i, j) if self.t[k].text == ":"), None)
            if c is None:
                raise No("a parameter list that is not read")
            names = [x.text for x in self.t[i:c] if x.kind == "id"]
            k, mode = c + 1, []
            while self.tok(k).low in ("aliased", "in", "out", "not", "null", "access", "constant"):
                mode.append(self.tok(k).low)
                k += 1
            d = next((m for m in range(k, j) if self.t[m].text == ":="), j)
            mode = "access" if "access" in mode else "in out" if "in" in mode and "out" in mode else "out" if "out" in mode else "in"
            out += [(name, mode, self.span(k, d)) for name in names]
            i = j + 1
        return out

    def declaration(self, i, frames):
        """A type, a subtype, a constant or a variable declared in a package; the token after it, or None."""
        x = self.t[i]
        if x.low in ("type", "subtype"):
            name = self.tok(i + 1).text
            if self.tok(i + 2).low != "is":
                e = self.to(i, "is", ";")
                self.types.append((name, None, len(frames)))
                return None if self.tok(e).low == "is" else e + 1
            j = i + 3
            depth, e = 0, j
            if any(y.low == "record" for y in self.t[j:j + 6]):
                self.types.append((name, None, len(frames)))
                return i + 3        # the record itself is walked over
            e = self.to(j, ";")
            self.types.append((name, (x.low, j, e), len(frames)))
            return e + 1
        if x.low in RESERVED:
            return None
        j = i
        while self.tok(j).kind == "id" and self.tok(j + 1).text == ",":
            j += 2
        if self.tok(j).kind == "id" and self.tok(j + 1).text == ":":
            e = self.to(j, ";")
            word = self.tok(j + 2).low
            if word == "aliased":
                word = self.tok(j + 3).low
            if word == "constant":
                if any(y.low in ("access", "new") for y in self.t[j:e]):
                    self.state.append(x.text)
                a = next((k for k in range(j, e) if self.t[k].text == ":="), None)
                if a is not None and i == j and len(frames) == 1:
                    self.numbers[x.low] = None if x.low in self.numbers else (a + 1, e)
            elif word != "exception":
                self.state.append(x.text)
            return e + 1
        return None

    def calls_itself(self, name):
        """Whether a call of the subprogram can lead back to it, judged by the names in the bodies."""
        used = {}
        for s in self.subs:
            words = [x.low for x in self.t if x.kind == "id" and s.stop <= x.at < s.end]
            if words and words[-1] == s.name.lower() and s.form == "body":
                words.pop()                 # `end Name;`
            used.setdefault(s.name.lower(), set()).update(words)
        seen, todo = set(), list(used.get(name.lower(), ()))
        while todo:
            w = todo.pop()
            if w == name.lower():
                return True
            if w in used and w not in seen:
                seen.add(w)
                todo += used[w]
        return False

    def line(self, at):
        return self.text.count("\n", 0, at) + 1


# ------------------------------------------------------------------ types

def _int(lo, hi, mod=False):
    return {"kind": "int", "lo": lo, "hi": hi, "mod": mod}


def _signed(bits):
    return _int(-(2 ** (bits - 1)), 2 ** (bits - 1) - 1)


STANDARD = {"integer": _signed(32), "natural": _int(0, 2 ** 31 - 1), "positive": _int(1, 2 ** 31 - 1),
            "short_integer": _signed(16), "short_short_integer": _signed(8), "long_integer": _signed(64),
            "long_long_integer": _signed(64), "boolean": {"kind": "bool"}, "float": {"kind": "float", "bits": 32},
            "long_float": {"kind": "float", "bits": 64},
            "string": {"kind": "str", "index": "Standard.Positive", "lo": 1, "ilo": 1, "ihi": 2 ** 31 - 1}}
INTERFACES = {"integer_%d" % b: _signed(b) for b in (8, 16, 32, 64)}
INTERFACES.update({"unsigned_%d" % b: _int(0, 2 ** b - 1, True) for b in (8, 16, 32, 64)})


class Types:
    """The types a file can name at package level."""

    def __init__(self, f):
        self.f, self.known, self.busy = f, {}, set()
        self.count = {}
        for name, _, depth in f.types:
            if depth == 1:
                self.count[name.lower()] = self.count.get(name.lower(), 0) + 1
        self.source = {name.lower(): d for name, d, depth in f.types if depth == 1}

    def get(self, text):
        """What is known of the type a text names, or None."""
        low = re.sub(r"\s+", "", text or "").lower()
        if low in self.source:
            if low not in self.known:
                if low in self.busy or self.count[low] > 1 or self.source[low] is None:
                    return None
                self.busy.add(low)
                try:
                    self.known[low] = self.read(*self.source[low])
                except (No, ValueError, ZeroDivisionError, OverflowError, SyntaxError):
                    self.known[low] = None
                self.busy.discard(low)
            return self.known[low]
        if low.startswith("standard."):
            return STANDARD.get(low[9:])
        if low.startswith("interfaces."):
            return INTERFACES.get(low[11:]) if "interfaces" in self.f.withs else None
        if low in INTERFACES and "interfaces" in self.f.uses:
            return INTERFACES[low]
        return STANDARD.get(low)

    def read(self, word, i, e):
        t = self.f.t[i:e]
        k = next((n for n in range(len(t)) if t[n].low == "with" and t[n].kind == "id"), len(t))
        if any("predicate" in x.low or "invariant" in x.low for x in t[k:] if x.kind == "id"):
            return None
        t = t[:k]
        if word == "type" and t and t[0].low == "range":
            lo, hi = self.range(t[1:])
            return _int(lo, hi) if lo <= hi and -(2 ** 63) <= lo and hi < 2 ** 63 else None
        if word == "type" and t and t[0].low == "mod":
            m = self.value(t[1:])
            return _int(0, m - 1, True) if 1 <= m <= 2 ** 64 else None
        if word == "type" and t and t[0].low == "array":
            return self.array(t)
        if word == "subtype" or t and t[0].low == "new":
            t = t[1:] if t[0].low == "new" else t
            r = next((n for n in range(len(t)) if t[n].low == "range"), len(t))
            base = self.get("".join(x.text for x in t[:r]))
            if base is None:
                return None
            if r == len(t):
                return base
            if base["kind"] != "int":
                return None
            lo, hi = self.range(t[r + 1:])
            return dict(base, lo=lo, hi=hi) if base["lo"] <= lo <= hi <= base["hi"] else None
        return None

    def array(self, t):
        close = next((n for n in range(len(t)) if t[n].text == ")"), None)
        if close is None or t[1].text != "(" or t[close + 1].low != "of":
            return None
        index = t[2:close]
        if [x.text.lower() for x in index[-2:]] != ["range", "<>"]:
            return None
        ix = self.get("".join(x.text for x in index[:-2]))
        rest = t[close + 2:]
        if rest and rest[0].low == "aliased":
            rest = rest[1:]
        elem = self.get("".join(x.text for x in rest))
        if not ix or not elem or ix["kind"] != "int" or ix["mod"] or elem["kind"] not in ("int", "bool", "float"):
            return None
        return {"kind": "list", "elem": elem, "elem_name": "".join(x.text for x in rest), "index": "".join(x.text for x in index[:-2]),
                "ilo": ix["lo"], "ihi": ix["hi"], "lo": ix["lo"] if ix["lo"] >= 0 else 1 if ix["hi"] >= 1 else ix["lo"]}

    def range(self, t):
        depth = 0
        for n, x in enumerate(t):
            depth += {"(": 1, ")": -1}.get(x.text, 0)
            if x.text == ".." and depth == 0:
                return self.value(t[:n]), self.value(t[n + 1:])
        raise No("a range that is not read")

    def value(self, t, depth=0):
        """The value of a static integer expression."""
        if depth > 8 or not t:
            raise No("a bound that is not read")
        out, i = [], 0
        while i < len(t):
            x = t[i]
            if x.kind == "num":
                out.append("(%d)" % number(x.text))
            elif x.kind == "id" and i + 2 < len(t) and t[i + 1].text == "'" and t[i + 2].low in ("first", "last", "modulus"):
                ty = self.get(x.text)
                if not ty or ty["kind"] != "int" or t[i + 2].low == "modulus" and not ty["mod"]:
                    raise No("a bound that is not read")
                out.append("(%d)" % {"first": ty["lo"], "last": ty["hi"], "modulus": ty["hi"] + 1}[t[i + 2].low])
                i += 2
            elif x.kind == "id" and self.f.numbers.get(x.low):
                a, e = self.f.numbers[x.low]
                out.append("(%d)" % self.value(self.f.t[a:e], depth + 1))
            elif x.text in ("+", "-", "*", "**", "(", ")"):
                out.append(x.text)
            else:
                raise No("a bound that is not read")
            i += 1
        tree = ast.parse("".join(out), mode="eval").body
        return self.eval(tree)

    def eval(self, n):
        if isinstance(n, ast.Constant):
            return n.value
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
            v = self.eval(n.operand)
            return -v if isinstance(n.op, ast.USub) else v
        if isinstance(n, ast.BinOp):
            a, b = self.eval(n.left), self.eval(n.right)
            if isinstance(n.op, ast.Pow):
                if not 0 <= b <= 256:
                    raise No("a bound that is not read")
                return a ** b
            return a + b if isinstance(n.op, ast.Add) else a - b if isinstance(n.op, ast.Sub) else a * b
        raise No("a bound that is not read")


def number(text):
    s = text.replace("_", "").lower()
    if "." in s:
        raise No("a number that is not an integer")
    m = re.match(r"^(\d+)#([0-9a-f]+)#(?:e\+?(\d+))?$", s)
    if m:
        return int(m.group(2), int(m.group(1))) * int(m.group(1)) ** int(m.group(3) or 0)
    m = re.match(r"^(\d+)(?:e\+?(\d+))?$", s)
    if not m:
        raise No("a number that is not read")
    return int(m.group(1)) * 10 ** int(m.group(2) or 0)


class Ty(str):
    """The text of a parameter type, with what the file says about it."""
    info = None


def shape(info):
    return None if info is None else "list:" + shape(info["elem"]) if info["kind"] == "list" else info["kind"]


# ------------------------------------------------------------------ what is not run

def outside(f):
    """Why the file is not run on generated inputs, or None."""
    for w in f.withs:
        if not PURE.match(w):
            return "with %s" % w
    for x in f.t:
        if x.kind == "id" and x.low in OUTSIDE:
            return x.text
    if f.state:
        return "the package variable %s, which is state kept between calls" % f.state[0]
    return None


def as_body(f, name="Ap_Unit"):
    """(package name, text before the declarations end, text after): the file as one package body with
    every line at its number."""
    text = f.text
    if f.shape == "subprograms":
        return name, text[:f.start] + "package body %s is " % name + text[f.start:].rstrip(" \t") + "\n", "end %s;\n" % name
    if "." in f.unit:
        raise No("a child package, whose parent is in another file")
    cut = f.begin if f.begin is not None else f.end
    head = text[:cut]
    if f.shape == "spec":
        if f.private is not None:
            head = head[:f.private] + "       " + head[f.private + 7:]
        if f.aspects_of_unit:
            a, b = f.aspects_of_unit
            head = head[:a] + re.sub(r"[^\n]", " ", head[a:b]) + head[b:]
        head = head[:f.package_word] + " body" + head[f.package_word:]
    return f.unit, head, text[cut:]


# ------------------------------------------------------------------ the run step

IO_SPEC = """with Ada.Exceptions;
package Ap_Io is
   function More return Boolean;
   function Next return String;
   function Next_Float return Long_Float;
   function Next_Short return Float;
   function Next_Text return String;
   procedure Put (S : String);
   procedure Put_Float (V : Long_Float);
   procedure Put_Text (S : String);
   procedure Ended (Id : String; Stage : Integer; E : Ada.Exceptions.Exception_Occurrence);
   procedure Line;
end Ap_Io;
"""
IO_BODY = '''with Ada.Text_IO, Ada.Unchecked_Conversion, Interfaces;
package body Ap_Io is
   use Ada.Text_IO;
   function Bits is new Ada.Unchecked_Conversion (Long_Float, Interfaces.Unsigned_64);
   function Real is new Ada.Unchecked_Conversion (Interfaces.Unsigned_64, Long_Float);
   Full : Boolean := False;     --  after a Storage_Error nothing more is run
   function More return Boolean is (not Full and then not End_Of_File);
   function Next return String is (Get_Line);
   function Next_Float return Long_Float is (Real (Interfaces.Unsigned_64'Value (Get_Line)));
   function Next_Short return Float is (Float (Next_Float));
   function Next_Text return String is
      N : constant Natural := Natural'Value (Get_Line);
      S : String (1 .. N);
   begin
      for I in S'Range loop
         S (I) := Character'Val (Natural'Value (Get_Line));
      end loop;
      return S;
   end Next_Text;
   procedure Put (S : String) is
   begin
      Ada.Text_IO.Put (S);
   end Put;
   procedure Put_Float (V : Long_Float) is
   begin
      Put ("{""b"":" & Interfaces.Unsigned_64'Image (Bits (V)) & "}");
   end Put_Float;
   procedure Put_Text (S : String) is
      First : Boolean := True;
   begin
      Put ("{""c"":[");
      for C of S loop
         if not First then
            Put (",");
         end if;
         First := False;
         Put (Natural'Image (Character'Pos (C)));
      end loop;
      Put ("]}");
   end Put_Text;
   procedure Ended (Id : String; Stage : Integer; E : Ada.Exceptions.Exception_Occurrence) is
   begin
      if Stage /= 1 then
         New_Line;       --  a line cut short is not read
      end if;
      Put ("{""i"":" & Id & ",""st"":""exc"",""stage"":" & Integer'Image (Stage) & ",""name"":""" &
           Ada.Exceptions.Exception_Name (E) & """,""msg"":");
      Full := Ada.Exceptions.Exception_Name (E) = "STORAGE_ERROR";
      Put_Text (Ada.Exceptions.Exception_Message (E));
      Put ("}");
      Line;
   end Ended;
   procedure Line is
   begin
      New_Line;
      Flush;
   end Line;
end Ap_Io;
'''


def put(value, name, info):
    """Ada statements that print a value of a type as JSON."""
    if info is None:
        return 'Ap_Io.Put ("{""x"":0}");'
    k = info["kind"]
    if k == "int":
        return "Ap_Io.Put (%s'Image (%s));" % (name, value)
    if k == "bool":
        return 'Ap_Io.Put (if %s then "true" else "false");' % value
    if k == "float":
        return "Ap_Io.Put_Float (Standard.Long_Float (%s));" % value
    if k == "str":
        return "Ap_Io.Put_Text (Standard.String (%s));" % value
    return ('Ap_Io.Put ("["); for Ap_K in %s\'Range loop if Ap_K /= %s\'First then Ap_Io.Put (","); end if; %s end loop; '
            'Ap_Io.Put ("]");' % (value, value, put("%s (Ap_K)" % value, info["elem_name"], info["elem"])))


def get(name, info):
    k = info["kind"]
    if k == "int":
        return "%s'Value (Ap_Io.Next)" % name
    if k == "bool":
        return "Standard.Boolean'Value (Ap_Io.Next)"
    if k == "float":
        return "%s (Ap_Io.%s)" % (name, "Next_Short" if info["bits"] == 32 else "Next_Float")
    return "%s (Ap_Io.Next_Text)" % name


def runner(fn):
    """The procedure Ap_Run for one function."""
    decl, fill, outs = [], [], []
    for i, (p, ty) in enumerate(fn["params"]):
        v, info = "Ap_V%d" % i, ty.info
        if info["kind"] == "list":
            decl.append("Ap_N%d : constant Standard.Long_Long_Integer := Standard.Long_Long_Integer'Value (Ap_Io.Next);" % i)
            # the bounds of an empty array need not be values of the index subtype
            decl.append("%s : %s (%s'Base (%d) .. %s'Base (%d + Ap_N%d - 1));" % (
                v, ty, info["index"], info["lo"], info["index"], info["lo"], i))
            decl.append("Ap_F%d : constant Standard.Boolean := Ap_Fill%d;" % (i, i))
            decl.insert(len(decl) - 1, "function Ap_Fill%d return Standard.Boolean is begin for Ap_K in %s'Range loop %s (Ap_K) := %s; "
                        "end loop; return True; end Ap_Fill%d;" % (i, v, v, get(info["elem_name"], info["elem"]), i))
        else:
            decl.append("%s : %s := %s;" % (v, ty, get(ty, info)))
        if fn["modes"][i] == "in out":
            outs.append(put(v, ty, info))
        else:
            outs.append('Ap_Io.Put ("null");')
    call = fn["name"] + (" (%s)" % ", ".join("Ap_V%d" % i for i in range(len(fn["params"]))) if fn["params"] else "")
    show = ' Ap_Io.Put (","); '.join(outs)
    head = "Ap_Io.Put (\"{\"\"i\"\":\" & Ap_Id & \",\"\"st\"\":\"\"ok\"\",\"\"r\"\":\");"
    if fn["ret"]:
        body = "declare Ap_R : constant %s := %s; begin Ap_Stage := 2; %s %s" % (fn["ret"], call, head, put("Ap_R", fn["ret"], fn["ret"].info))
    else:
        body = "%s; begin Ap_Stage := 2; %s Ap_Io.Put (\"null\");" % (call, head)
    return """
procedure Ap_Run is
begin
   while Ap_Io.More loop
      declare
         Ap_Id : constant Standard.String := Ap_Io.Next;
         Ap_Stage : Standard.Integer := 0;
      begin
         declare
            %s
         begin
            Ap_Stage := 1;
            %s
            Ap_Io.Put (",""out"":["); %s Ap_Io.Put ("]}"); Ap_Io.Line; end;
         end;
      exception
         when Ap_E : others => Ap_Io.Ended (Ap_Id, Ap_Stage, Ap_E);
      end;
   end loop;
end Ap_Run;
""" % ("\n            ".join(decl) or "null_: constant Standard.Integer := 0;".replace("null_", "Ap_None"), body, show or "null;")


def fits(v, info):
    k = info["kind"]
    if k == "int":
        return type(v) is int and info["lo"] <= v <= info["hi"]
    if k == "bool":
        return isinstance(v, bool)
    if k == "float":
        if type(v) not in (int, float) or not math.isfinite(v):
            return False
        try:
            return info["bits"] == 64 or struct.unpack("f", struct.pack("f", v))[0] == v
        except OverflowError:
            return False
    if not isinstance(v, str if k == "str" else list) or info["lo"] + len(v) - 1 > info["ihi"]:
        return False
    return all(ord(c) < 256 for c in v) if k == "str" else all(fits(x, info["elem"]) for x in v)


def feed(v, info):
    k = info["kind"]
    if k == "int":
        return [str(v)]
    if k == "bool":
        return ["TRUE" if v else "FALSE"]
    if k == "float":
        return [str(struct.unpack("<Q", struct.pack("<d", float(v)))[0])]
    if k == "str":
        return [str(len(v))] + [str(ord(c)) for c in v]
    return [str(len(v))] + [y for x in v for y in feed(x, info["elem"])]


def as_kind(v, kind):
    return float(v) if kind == "float" else [as_kind(x, kind[5:]) for x in v] if kind.startswith("list:") else v


def decode(v):
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, dict):
        if "b" in v:
            return struct.unpack("<d", struct.pack("<Q", v["b"]))[0]
        if "c" in v:
            return "".join(chr(c) for c in v["c"])
        return Opaque("a value of a type that is not read")
    return v


def show(v):
    if isinstance(v, bool):
        return "True" if v else "False"
    if isinstance(v, str):
        return '"%s"' % v.replace('"', '""')
    if isinstance(v, list):
        s = "(%s)" % ", ".join(show(x) for x in v)
        return s if len(s) < 300 else s[:300] + "..."
    if isinstance(v, Opaque):
        return v.what
    return "nothing" if v is None else str(v)


PREDEFINED = {"CONSTRAINT_ERROR": "Constraint_Error", "PROGRAM_ERROR": "Program_Error", "STORAGE_ERROR": "Storage_Error",
              "TASKING_ERROR": "Tasking_Error", "ADA.ASSERTIONS.ASSERTION_ERROR": "Assertion_Error",
              "SYSTEM.ASSERTIONS.ASSERT_FAILURE": "Assertion_Error"}
PLACE = re.compile(r"^\S+\.ad[sb]:(\d+)(?::\d+)?\s*(.*)$", re.S)


def blame(name, msg, meta):
    """What an exception that left the function means: "declined", "fail", or why that cannot be told."""
    known = PREDEFINED.get(name)
    if known == "Assertion_Error":
        m = re.match(r"^failed precondition from \S+?:(\d+)", msg)
        if m and meta["pre"]:
            if int(m.group(1)) in range(meta["pre"][0], meta["pre"][1] + 1):
                return "declined" if meta["pre"][2] else "a failed precondition that may be the function's own or one of a call it makes"
            return "fail"
        if m or re.match(r"^(?:failed|Loop_|predicate|invariant)", msg, re.I) or PLACE.match(msg):
            return "fail"
    m = PLACE.match(msg)
    if m:
        return "declined" if m.group(2).strip() == "explicit raise" else "fail"
    if "erroneous memory access" in msg or msg.startswith("stack overflow"):
        return "fail"
    simple = (known or name).split(".")[-1].lower()
    if known is None and simple not in meta["raised"] and not name.lower().startswith(meta["unit"].lower() + "."):
        return "fail"           # an exception of a library unit that no statement of the file raises
    if known is None:
        return "declined"
    texts = meta["raised"].get(simple)
    if any(t and msg.startswith(t) for t in texts or ()):
        return "declined"
    if not texts or None not in texts:
        return "fail"           # raised by the run-time library, for example by 'Value
    return "an exception (%s: %s) that may come from a raise statement of the file or from the run-time library" % (name, msg[:80])


def raised(f):
    """simple exception name -> the texts that its `raise E with "text"` statements start with, None for
    a text that is computed. A plain `raise E;` adds nothing: GNAT marks it in the message."""
    out = {}
    for i, x in enumerate(f.t):
        if x.kind == "id" and x.low == "raise" and f.tok(i + 1).kind == "id":
            j = i + 1
            while f.tok(j + 1).text == "." and f.tok(j + 2).kind == "id":
                j += 2
            texts = out.setdefault(f.tok(j).low, [])
            if f.tok(j + 1).low == "with":
                k = f.tok(j + 2)
                texts.append(k.text[1:-1].replace('""', '"') or None if k.kind == "str" else None)
        if x.kind == "id" and x.low in ("raise_exception", "reraise_occurrence"):
            for name in PREDEFINED.values():
                out.setdefault(name.lower(), []).append(None)
    return out


def judge(row, meta, trees):
    """("ok", [clause j held]) | ("declined", text) | ("fail", clause, outcome) | ("stop", why)"""
    if row["st"] == "exc":
        msg = decode(row["msg"])
        if row["stage"] != 1:
            return ("stop", "the test program failed around a call: %s %s" % (row["name"], msg[:120]))
        said = blame(row["name"], msg, meta)
        name = PREDEFINED.get(row["name"], row["name"])
        if said == "declined":
            return ("declined", "%s: %s" % (name, msg))
        return ("fail", -1, ("raises %s: %s" % (name, msg))[:300]) if said == "fail" else ("stop", said)
    case = meta["cases"][str(row["i"])]
    before = dict(zip(meta["params"], [as_kind(v, k) for v, k in zip(case, meta["kinds"])]))
    after = dict(before)
    for p, mode, v in zip(meta["params"], meta["modes"], row["out"]):
        if mode == "in out":
            after[p] = decode(v)
    env = {"now": after, "old": before}
    if meta["ret"]:
        env["result"] = decode(row["r"])
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(0)
            continue
        if not value:
            said = show(env["result"]) if meta["ret"] else "normally"
            changed = ["%s = %s" % (p, show(after[p])) for p, m in zip(meta["params"], meta["modes"]) if m == "in out"]
            said += " with %s after the call" % ", ".join(changed) if changed else ""
            if any(isinstance(x, ast.Subscript) for x in ast.walk(tree)):
                said += " (clauses count from 0: xs[k] is the element Xs (Xs'First + k))"
            return ("fail", j, said)
        seen.append(1)
    return ("ok", seen)


def step(path, *args):
    """The command that runs `run(path, *args)` in a Python process of its own."""
    code = ("import sys; sys.path.insert(0, sys.argv[1]); from ap.engine import langtest; "
            "from ap.engine.langplugins import ada as m; sys.exit(m.run(*sys.argv[2:]))")
    return [sys.executable, "-I", "-c", code, ROOT, path] + list(args)


def limits():
    try:
        import resource
        hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
        want = 16 << 20
        resource.setrlimit(resource.RLIMIT_STACK, (want if hard == resource.RLIM_INFINITY else min(want, hard), hard))
        resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    except Exception:
        pass


def calls(exe, work, ids, meta):
    """The rows the program prints for the cases with these numbers, or (None, why)."""
    rows = []
    for i in ids:
        rows += [i] + [y for v, info in zip(meta["cases"][i], meta["infos"]) for y in feed(v, info)]
    try:
        r = procs.call([exe], input=("\n".join(rows) + "\n").encode(), capture_output=True, timeout=RUN_SECONDS, cwd=work,
                           preexec_fn=limits if os.name == "posix" else None)
    except subprocess.TimeoutExpired:
        return None, "the calls did not finish in %d seconds" % RUN_SECONDS
    out = []
    for line in r.stdout.decode("latin-1").split("\n")[:-1]:
        if line.startswith("{") and line.endswith("}"):
            try:
                out.append(json.loads(line))
            except ValueError:
                return None, "the test program printed a line that is not read"
    if r.returncode != 0:
        return None, "the test program ended with exit code %d: %s" % (r.returncode, r.stderr.decode("latin-1").strip()[:160])
    full = bool(out) and out[-1].get("name") == "STORAGE_ERROR"
    if [str(x["i"]) for x in out] != list(ids)[:len(out) if full else None]:
        return None, "the test program did not answer for every input"
    return out, None


def run(path, gnatmake):
    """Builds the program, runs it, evaluates the clauses and prints the one JSON line."""
    def stop(why):
        sys.stderr.write("not tested: %s\n" % " ".join(why.split()))
        return 3
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work = os.path.dirname(os.path.abspath(path))
    for name, text in meta["files"].items():
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(text)
    gnatmake = os.path.realpath(gnatmake)
    env = dict(os.environ, PATH=os.pathsep.join([os.path.dirname(gnatmake), os.environ.get("PATH", "")]))
    for key in ("ADA_INCLUDE_PATH", "ADA_OBJECTS_PATH", "ADA_PROJECT_PATH", "GCC_EXEC_PREFIX"):
        env.pop(key, None)
    try:
        r = procs.call([gnatmake, "-q", "-f", "-gnat2022", "-gnata", "-gnato11", "-gnatws", "-fstack-check", "ap_main.adb",
                            "-o", "ap_main"], capture_output=True, text=True, errors="replace", cwd=work, env=env, timeout=BUILD_SECONDS)
    except subprocess.TimeoutExpired:
        return stop("the compiler did not finish in %d seconds" % BUILD_SECONDS)
    if r.returncode != 0:
        rows = [x for x in (r.stderr + "\n" + r.stdout).split("\n") if x.strip()]
        first = [x for x in rows if "error" in x.lower()] or rows[:1]
        return stop("the file does not compile on its own with GNAT%s: %s" % (
            " (the specification of the package is in another file and is not known here)" if meta["shape"] == "body" else "",
            first[0].strip()[:200] if first else ""))
    exe = os.path.join(work, "ap_main")
    ids = list(meta["cases"])
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    ran, declined, held = 0, None, [0] * len(trees)
    if ids:
        rows, why = calls(exe, work, ids, meta)
        if rows is None:
            return stop(why)
        for row in rows:
            got = judge(row, meta, trees)
            if got[0] == "stop":
                return stop(got[1])
            if got[0] == "declined":
                declined = got[1]
                continue
            if got[0] == "fail":
                # alone, in a new process: a failure that needs earlier calls is not one of this input
                again, why = calls(exe, work, [str(row["i"])], meta)
                if again is None or judge(again[0], meta, trees)[:2] != got[:2]:
                    return stop("a failure was not repeated when its input was run alone")
                print(json.dumps({"ran": ran + 1, "failure": {"case": row["i"], "clause": got[1], "outcome": got[2]}, "held": held}))
                return 0
            ran += 1
            held = [a + b for a, b in zip(held, got[1])]
            if ran >= WANTED:
                break
    if not ran and declined is not None:
        return stop("the function raised an exception of its own (%s) on every input that satisfies the requires clauses" % declined[:120])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


# ------------------------------------------------------------------ the plug-in

def rename(n, names, bound=()):
    """The clause tree with every name spelled as the file declares it (Ada does not tell x from X)."""
    lower = {p.lower(): p for p in names}

    class Names(ast.NodeTransformer):
        def visit_Name(self, x):
            if x.id not in names and x.id not in bound and x.id not in quantified and x.id.lower() in lower:
                return ast.copy_location(ast.Name(lower[x.id.lower()], x.ctx), x)
            return x
    quantified = {a.args[0].id for a in ast.walk(n) if isinstance(a, ast.Call) and isinstance(a.func, ast.Name)
                  and a.func.id in ("forall", "exists") and a.args and isinstance(a.args[0], ast.Name)}
    quantified |= {g.target.id for g in ast.walk(n) if isinstance(g, ast.comprehension) and isinstance(g.target, ast.Name)}
    if any(q.lower() in lower for q in quantified):
        raise Unreadable("a quantified name that is also a parameter")

    class Funcs(Names):
        def visit_Call(self, x):        # the name of a called function of the clause language stays
            x.args = [self.visit(a) for a in x.args]
            return x
    return Funcs().visit(n)


CLAUSE = re.compile(r"^\s*--+\s*(?:anyproof\s*:?\s*)?(?:requires|ensures|raises\b[^:]*)\s*:")
WHY = {"separate": "its body is in another file (separate)", "instance": "an instance of a generic", "renaming": "a renaming",
       "abstract": "an abstract subprogram", "null procedure": "a null procedure", "decl": "its body is in another file"}


class Ada(Language):
    name = "ada"
    suffixes = (".adb", ".ads")
    needs = ("gnatmake",)
    file = "unit.json"

    def contract_above(self, rows, line):
        i = line - 2
        while i >= 0 and re.match(r"^\s*--", rows[i]):
            if CLAUSE.match(rows[i]):
                return True
            i -= 1
        return False

    def functions(self, text):
        try:
            f = File(text)
        except (No, RecursionError) as e:
            return self.unread(text, str(e) or "it is nested too deeply")
        rows, types, out = text.split("\n"), Types(f), []
        level = 0 if f.shape == "subprograms" else 1
        groups = {}
        for s in f.subs:
            if len(s.inside) == level:
                groups.setdefault(s.name.lower(), []).append(s)
            elif self.contract_above(rows, f.line(s.at)):
                where = s.inside[-1]
                out.append(self.entry(f, s, s, None, "it is declared inside %s, so it cannot be called from outside" % (where[1] or "a block")))
        for subs in groups.values():
            code = [s for s in subs if s.form in ("body", "expr")]
            decls = [s for s in subs if s.form == "decl"]
            why = None
            if len(code) > 1 or len(decls) > 1 or len(subs) > len(code) + len(decls) and len(subs) > 1 or (
                    code and decls and not self.same(code[0], decls[0])):
                why = "the name is declared more than once"
            main = code[0] if code else subs[0]
            above = [s for s in ([main] + decls) if self.contract_above(rows, f.line(s.at))]
            if len({s.at for s in above}) > 1:
                why = why or "a contract is written both above its declaration and above its body"
            if not code:
                why = why or WHY.get(main.form, "it has no body here")
            if any(s.generic for s in subs):
                why = why or "it is generic"
            if main.name.startswith('"') or "." in main.name:
                why = why or "an operator or a child unit"
            out.append(self.entry(f, main, above[0] if above else main, types, why, decls))
        return sorted(out, key=lambda e: e["line"])

    @staticmethod
    def same(a, b):
        clean = lambda s: ([(n.lower(), m, re.sub(r"\s", "", t).lower()) for n, m, t in s.params], re.sub(r"\s", "", s.ret or "").lower())
        return a.word == b.word and clean(a) == clean(b)

    def entry(self, f, s, shown, types, why, decls=()):
        params, modes = [], []
        for p, mode, t in s.params:
            ty = Ty(t)
            ty.info = types.get(t) if types else None
            if ty.info is None:
                params.append(("%s (the type %s is not one that inputs are made for, or is not declared in this file)" % (p, t), None))
            elif mode in ("out", "access"):
                params.append(("%s (mode %s)" % (p, mode), None))
            elif p.lower() in ("result", "old", "len"):
                params.append(("%s (the name has another meaning in a clause)" % p, None))
            else:
                params.append((p, ty))
            modes.append(mode)
        if why:
            params = [("%s (%s)" % (s.name, why), None)] + params
        ret = None
        if s.ret:
            ret = Ty(s.ret)
            ret.info = types.get(s.ret) if types else None
        return {"name": s.name, "line": f.line(shown.at), "params": params, "ret": ret, "modes": modes, "why": why,
                "sub": s.name}

    def unread(self, text, why):
        """A file whose structure is not read: its subprograms are listed, and none is called."""
        code = re.sub(r"--[^\n]*", lambda m: " " * len(m.group(0)), text)
        out, seen = [], set()
        for m in re.finditer(r"^[ \t]*(?:function|procedure)[ \t]+([A-Za-z][\w.]*)", code, re.M | re.I):
            if m.group(1).lower() not in seen:
                seen.add(m.group(1).lower())
                out.append({"name": m.group(1), "line": text.count("\n", 0, m.start()) + 1, "ret": None, "modes": [], "why": why,
                            "params": [("%s (the file is not read: %s)" % (m.group(1), why), None)]})
        return out

    def kind(self, t):
        info = getattr(t, "info", None) or STANDARD.get(str(t).strip().lower())
        return shape(info)

    def expr(self, n, params, bound=(), old=False):
        """A clause is not printed as Ada: it is checked to be one that Python evaluates here, and handed on."""
        n = rename(n, list(params))
        check(n, params, tuple(bound))
        return ast.unparse(n)

    def harness(self, source, fn, cases, kinds, requires, ensures):
        try:
            f = File(source)
            why = outside(f)
            if why:
                raise Unreadable("not run on generated inputs: the file uses %s" % why)
            unit, head, tail = as_body(f)
        except No as e:
            raise Unreadable(str(e))
        level = 0 if f.shape == "subprograms" else 1
        coded = {s.name.lower() for s in f.subs if s.form in ("body", "expr") and len(s.inside) == level}
        for s in f.subs:
            if s.form in ("decl", "separate") and len(s.inside) == level and not (s.form == "decl" and s.name.lower() in coded):
                raise Unreadable("the body of %s is in another file" % s.name)
        params = [p for p, _ in fn["params"]]
        infos = [t.info for _, t in fn["params"]]
        trees = [ast.parse(t, mode="eval").body for t in requires]
        made = len(cases)
        if made > WANTED and any(x["kind"] == "int" for x in infos):
            # the generator does not know the limits of the declared types: 100 cases at them are added
            rng = random.Random(1983)
            for _ in range(100):
                cases.append([rng.choice((x["lo"], x["lo"] + 1, x["hi"] - 1, x["hi"], v)) if x["kind"] == "int" else v
                              for x, v in zip(infos, cases[rng.randrange(made)])])
        chosen, limits_ = {}, {}
        for i, case in enumerate(cases):
            if not all(fits(v, info) for v, info in zip(case, infos)):
                continue
            values = dict(zip(params, [as_kind(v, k) for v, k in zip(case, kinds)]))
            try:
                if not all(truth(evaluate(t, {"now": values, "old": values})) for t in trees):
                    continue
            except (NoValue, RecursionError):
                continue
            (chosen if i < made else limits_)[str(i)] = case
        # 200 calls are counted: the cases at the limits are among them
        ids = list(chosen)
        ids = (ids[:WANTED // 2] + list(limits_) + ids[WANTED // 2:])[:WANTED * 3]
        kept = {i: chosen.get(i) or limits_.get(i) or [] for i in ids}
        mine = [s for s in f.subs if s.name.lower() == fn["name"].lower() and len(s.inside) == level]
        pre = None
        for s in mine:
            if s.aspects and any(x.low in ("pre", "contract_cases") for x in f.t[s.aspects[1]:s.aspects[2]] if x.kind == "id"):
                a, b = f.line(s.start), f.line(max(f.t[s.aspects[2]].at, s.stop))
                other = any(o not in mine and o.aspects and f.line(f.t[o.aspects[1]].at) <= b and f.line(f.t[o.aspects[2]].at) >= a
                            for o in f.subs)
                pre = [a, b, not other and not f.calls_itself(fn["name"])]
        meta = {"params": params, "kinds": kinds, "modes": fn["modes"], "infos": infos, "ret": bool(fn["ret"]), "ensures": list(ensures),
                "cases": kept, "pre": pre, "raised": raised(f), "unit": unit, "shape": f.shape, "files": {
                    unit.lower() + ".ads": "package %s is\n   pragma Elaborate_Body;\n   procedure Ap_Run;\nend %s;\n" % (unit, unit),
                    unit.lower() + ".adb": "with Ap_Io; " + head + runner(fn) + tail,
                    "ap_io.ads": IO_SPEC, "ap_io.adb": IO_BODY,
                    "ap_main.adb": "with %s;\nprocedure Ap_Main is\nbegin\n   %s.Ap_Run;\nend Ap_Main;\n" % (unit, unit)}}
        return json.dumps(meta)

    def command(self, path, work):
        from ..backends import find_tool
        return [(step(path, find_tool("gnatmake") or "gnatmake"), BUILD_SECONDS + 2 * RUN_SECONDS + 15)]


LANGUAGE = Ada()
