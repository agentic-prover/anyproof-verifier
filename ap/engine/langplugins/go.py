"""Go: contracts are tested, not proved.

The harness is the user's file with one change, the package clause, which becomes
`package main` followed on the same line by the harness's own imports under `ap_` aliases (a Go
file may import one package twice under two names, so the file's own imports are left alone and
line numbers stay as they were). Everything the harness adds is named `ap_...`; a file that uses
such a name is refused.

How a clause is evaluated. Clauses are about mathematical integers and lists, so they are not
evaluated on the Go values directly: every integer becomes an `int64`, every slice a fresh slice
of such values, and `+`, `-`, `*`, unary minus, `abs` and the division helpers stop the program
when a 64-bit result would wrap. A clause that cannot be evaluated on an input that was run (an
index outside a slice, a division by zero) ends the run as "not tested"; it is never counted as
holding. Where the clause only leaves 64 bits, and its values are integers and booleans, the values
are handed to `sym/go_exact.py`, which evaluates it with exact integers. A case whose `requires` cannot be evaluated is not run.

What counts as a failure. An `ensures` clause that is false after the call, or a run-time panic of
the Go runtime in the function (index out of range, nil map write, integer division by zero). A
panic the function raises itself with a value of its own, and a non-nil `error` in a `(T, error)`
result, are the function declining the input: the case is not counted as run and nothing is
checked on it.
"""
import ast
import json
import os
import re
import sys

from .. import langtest
from ..langtest import Unreadable

# Packages that only compute.
ALLOWED = ("sort", "strings", "math", "strconv", "unicode", "errors", "fmt", "cmp", "bytes", "slices", "maps", "math/bits", "math/cmplx", "unicode/utf8", "unicode/utf16", "path", "html",
           "container/list", "container/heap", "container/ring", "encoding/hex", "hash/crc32", "hash/adler32", "hash/fnv")
KEYWORDS = {"break", "default", "func", "interface", "select", "case", "defer", "go", "map", "struct", "chan", "else",
            "goto", "package", "switch", "const", "fallthrough", "if", "range", "type", "continue", "for", "import",
            "return", "var", "result"}
MARK = "//ap-refused: "
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))        # ap/engine

# comments, strings and rune literals, so that signatures are not read out of them
QUIET = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\\n])*"|`[^`]*`|\'(?:\\.|[^\'\\\n])*\'', re.S)
SPACE = re.compile(r"(?:\s|;|//[^\n]*|/\*.*?\*/)*", re.S)
PACKAGE = re.compile(r"package[ \t]+([A-Za-z_]\w*)")
IMPORT = re.compile(r"import\b")
IMPORT_SPEC = re.compile(r'(?:([A-Za-z_]\w*|\.)[ \t]*)?(?:"([^"\\\n]*)"|`([^`\n]*)`)')
FUNC = re.compile(r"^[ \t]*func\b", re.M)
IDENT = re.compile(r"[A-Za-z_]\w*")
NAMED = re.compile(r"^([A-Za-z_]\w*)\s+(\S.*)$", re.S)
CLOSE = {"(": ")", "[": "]", "{": "}"}


def blank(text):
    """The text with comments and literals replaced by spaces, every offset and line kept."""
    return QUIET.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def header(text):
    """((start, end) of the package name, [import paths]). ValueError when the top of the file is
    not a package clause followed by import declarations of the plain forms."""
    i = SPACE.match(text, 0).end()
    m = PACKAGE.match(text, i)
    if not m:
        raise ValueError("no package clause was found")
    span, i, paths = m.span(1), m.end(), []

    def spec(at):
        s = IMPORT_SPEC.match(text, at)
        if not s:
            raise ValueError("an import declaration could not be read")
        paths.append(s.group(2) if s.group(2) is not None else s.group(3))
        return s.end()
    while True:
        i = SPACE.match(text, i).end()
        m = IMPORT.match(text, i)
        if not m:
            return span, paths
        i = SPACE.match(text, m.end()).end()
        if text[i:i + 1] == "(":
            i += 1
            while True:
                i = SPACE.match(text, i).end()
                if text[i:i + 1] == ")":
                    i += 1
                    break
                i = spec(i)
        else:
            i = spec(i)


START = re.compile(r"(?:func|type|var|const)\b")


def declarations(quiet, at):
    """[(start, end)] of the declarations after the imports. Between two of them only a new line at no depth can stand; a line
    that goes on after an operator belongs to the one before."""
    out, depth, begin, k = [], 0, None, at
    while k < len(quiet):
        c = quiet[k]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if depth == 0 and (k == at or quiet[k - 1] in "\n;" or quiet[k - 1].isspace()) and START.match(quiet, k):
            before = quiet[at:k].rstrip(" \t")
            if begin is None or before[-1:] in ("\n", ";") and before.rstrip()[-1:] not in tuple("=,+-*/%&|^<>!.:"):
                if begin is not None:
                    out.append((begin, k))
                begin = k
        k += 1
    if depth:
        raise ValueError("brackets that do not match")
    return out + [(begin, len(quiet))] if begin is not None else out


def needed(text, name):
    """The file with the package clause, the function, what it uses and the imports of that, everything else blanked out."""
    (_, stop), _ = header(text)
    quiet = blank(text)
    i, specs = stop, []
    while True:                     # the imports with their names
        i = SPACE.match(text, i).end()
        m = IMPORT.match(text, i)
        if not m:
            break
        i = SPACE.match(text, m.end()).end()
        group = text[i:i + 1] == "("
        i += group
        while True:
            i = SPACE.match(text, i).end()
            if group and text[i:i + 1] == ")":
                i += 1
                break
            s = IMPORT_SPEC.match(text, i)
            if not s:
                raise ValueError("an import declaration could not be read")
            path, i = s.group(2) if s.group(2) is not None else s.group(3), s.end()
            last = [x for x in path.split("/") if not re.fullmatch(r"v\d+", x)] or [path]
            specs.append((s.group(1), s.group(1) or last[-1], path))
            if not group:
                break
    if re.search(r"^//(?:go:(?:embed|linkname|wasm)|export\b)", text, re.M):
        raise ValueError("a //go: line in the file gives a name its value or its code from elsewhere")
    if any(alias == "." for alias, _, _ in specs):
        raise ValueError("the file imports the names of another package without naming it")
    parts, by = [], {}
    for a, b in declarations(quiet, i):
        body = quiet[a:b]
        kind = START.match(body).group(0)
        rest = body[len(kind):]
        if kind == "func":
            recv = re.match(r"\s*\(([^)]*)\)", rest)
            if recv:
                base = re.findall(r"[A-Za-z_]\w*", recv.group(1).split("[")[0])
                names = [".%s" % base[-1]] if base else []
            else:
                names = IDENT.findall(rest)[:1]
        else:
            group = re.match(r"\s*\(", rest)
            names, depth = [], 0
            for row in re.split(r"[\n;]", rest[group.end():] if group else rest):
                m = re.match(r"\s*([A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*)", row)
                if m and depth == 0:
                    names += IDENT.findall(m.group(1))
                depth += sum(row.count(x) for x in "([{") - sum(row.count(x) for x in ")]}")
                if not group:
                    break
        used = {m.group(0) for m in re.finditer(r"(?<![\w.])[A-Za-z_]\w*", body)}
        parts.append((a, b, kind, names, used))
        for n in names:
            if n != "_":
                by.setdefault(n, []).append(len(parts) - 1)
    base, _, method = name.rpartition(".")
    if base:
        roots = [j for j in by.get("." + base, []) if re.match(r"func\s*\([^)]*\)\s*%s\b" % re.escape(method), quiet[parts[j][0]:parts[j][1]])]
        roots = roots if len(roots) == 1 and len(by.get(base, [])) == 1 else []
    else:
        roots = by.get(name, []) if len(by.get(name, [])) == 1 else []
    if not roots:
        raise ValueError("%s is not declared once" % name)

    def reach(words):
        seen, todo = set(), list(words)
        while todo:
            w = todo.pop()
            if w in by and w not in seen:
                seen.add(w)
                for j in by[w] + by.get("." + w, []):
                    todo += parts[j][4]
        return seen
    # what runs before the function and can change a variable: init, and the first values that call something
    first = {j: reach(p[4]) for j, p in enumerate(parts) if p[2] == "func" and p[3] == ["init"] or p[2] == "var" and "(" in quiet[p[0] + 3:p[1]].lstrip()[1:]}
    # and what changes a variable of another package
    outer = re.compile(r"(?<![\w.])(?:%s)\s*\.\s*\w+[^\n;=(]*(?:[-+*/%%&|^]|<<|>>|&\^)?=(?!=)|&\s*(?:%s)\s*\." % (("|".join(n for _, n, _ in specs) or "$^",) * 2))
    away = {k for k, r in first.items() if any(outer.search(quiet[parts[j][0]:parts[j][1]]) for j in {k} | {j for w in r for j in by[w] + by.get("." + w, [])})}
    keep, todo = set(), roots + [j for j in by.get(base, []) if base] + sorted(away)
    while todo:
        j = todo.pop()
        if j in keep:
            continue
        keep.add(j)
        for w in parts[j][4]:       # a type comes with all its methods: a method can be called without being named
            todo += [k for k in by.get(w, []) + by.get("." + w, []) if parts[k][3] != ["init"]]
        state = {n for k in keep if parts[k][2] == "var" for n in parts[k][3]}
        todo += [k for k, r in first.items() if r & state and k not in keep]
    out = [c if c == "\n" or k < stop else " " for k, c in enumerate(text)]
    for j in keep:
        out[parts[j][0]:parts[j][1]] = text[parts[j][0]:parts[j][1]]
    words = {m.group(1) for j in keep for m in re.finditer(r"(?<![\w.])([A-Za-z_]\w*)\s*\.", quiet[parts[j][0]:parts[j][1]])}
    lines = ["%s%s" % (alias + " " if alias else "", json.dumps(path)) for alias, n, path in specs if n in words and alias != "_"]
    return "".join(out[:stop]) + ("; import (%s)" % "; ".join(lines) if lines else "") + "".join(out[stop:])


PLATFORM = re.compile(r"_(?:%s)\.go$|_test\.go$" % "|".join((
    "aix android darwin dragonfly freebsd illumos ios js linux netbsd openbsd plan9 solaris wasip1 windows zos 386 amd64 arm arm64 loong64 mips mips64 mips64le mipsle ppc64 "
    "ppc64le riscv64 s390x wasm").split()))


def neighbours(text, path):
    """[(name, text)] of the other files of the package. A file for one platform or under a build condition is left out:
    a name it declares stays unknown, and what uses it is not run."""
    where, own = os.path.dirname(os.path.abspath(str(path))), os.path.basename(str(path))
    try:
        rows = sorted(f for f in os.listdir(where) if f.endswith(".go") and f != own)
        package = text[slice(*header(text)[0])]
    except (OSError, ValueError):
        return []
    out = []
    for f in rows[:200]:
        if PLATFORM.search(f):
            continue
        try:
            with open(os.path.join(where, f), encoding="utf-8") as fh:
                body = fh.read(400001)
            if len(body) <= 400000 and body[slice(*header(body)[0])] == package and not re.search(
                    r"^//(?:go:(?:build|embed|linkname|wasm)|export|[ \t]*\+build)\b", body, re.M):
                out.append((f, body))
        except (OSError, UnicodeDecodeError, ValueError):
            continue
    return out


def imports(text):
    """({name in the file: (alias or None, path)}, where the imports end)."""
    (_, i), _ = header(text)
    out = {}
    while True:
        i = SPACE.match(text, i).end()
        m = IMPORT.match(text, i)
        if not m:
            return out, i
        i = SPACE.match(text, m.end()).end()
        group = text[i:i + 1] == "("
        i += group
        while True:
            i = SPACE.match(text, i).end()
            if group and text[i:i + 1] == ")":
                i += 1
                break
            s = IMPORT_SPEC.match(text, i)
            path, i = s.group(2) if s.group(2) is not None else s.group(3), s.end()
            last = [x for x in path.split("/") if not re.fullmatch(r"v\d+", x)] or [path]
            name = s.group(1) or last[-1]
            if name in (".", "_"):
                raise ValueError("an import without a name")
            out[name] = (s.group(1), path)
            if not group:
                break


def package(text, path):
    """The file with the declarations of the other files of its package after it; every line of the file keeps its number.
    The file alone when the files cannot be put together: two of them use one import name for two packages."""
    if not path:
        return text
    try:
        known, _ = imports(text)
        (_, stop), _ = header(text)
        more, bodies = {}, []
        for _, body in neighbours(text, path):
            theirs, end = imports(body)
            for name, (alias, target) in theirs.items():
                if known.get(name, more.get(name, (alias, target)))[1] != target:
                    return text
                if name not in known:
                    more[name] = (alias, target)
            bodies.append(body[end:])
    except (ValueError, AttributeError):
        return text
    if not bodies:
        return text
    lines = "; ".join("%s%s" % (alias + " " if alias else "", json.dumps(target)) for alias, target in more.values())
    return text[:stop] + ("; import (%s)" % lines if lines else "") + text[stop:].rstrip("\n") + "\n\n" + "\n\n".join(bodies)


def closing(text, at):
    """The offset after the bracket that closes the one at `at`, or -1."""
    depth = 0
    for k in range(at, len(text)):
        c = text[k]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return k + 1
    return -1


def pieces(text):
    out, depth, start = [], 0, 0
    for k, c in enumerate(text):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "," and depth == 0:
            out.append(text[start:k])
            start = k + 1
    out.append(text[start:])
    return [" ".join(p.split()) for p in out if p.strip()]


def fields(text):
    """[(name or None, type text or None)] of a parameter or result list, groups (`a, b int`) spread."""
    parts = pieces(text)
    named = [NAMED.match(p) for p in parts]
    named = [m if m and m.group(1) not in KEYWORDS - {"result"} else None for m in named]
    if not any(named):
        return [(None, p) for p in parts]
    out, waiting = [], []
    for p, m in zip(parts, named):
        if m:
            out += [(w, m.group(2)) for w in waiting] + [(m.group(1), m.group(2))]
            waiting = []
        else:
            waiting.append(p)
    return out + [(w if IDENT.fullmatch(w) else None, None) for w in waiting]


def instance(generic):
    """{type parameter: a type it can stand for}, or None: int where numbers are allowed, and lists and maps of that."""
    out, left = {}, dict(fields(generic[1:-1]))
    if None in left or None in left.values():
        return None
    for name, asks in left.items():
        if not re.match(r"~?(?:\[\]|map\[)", asks):
            if not re.fullmatch(r"any|comparable|(?:cmp|constraints)\.(?:Ordered|Integer|Signed)|(?:~?\w+\s*\|\s*)*~?int(?:\s*\|\s*~?\w+)*", asks):
                return None
            out[name] = "int"
    for name, asks in left.items():
        if name not in out:
            t = re.sub(r"\w+", lambda m: out.get(m.group(0), m.group(0)), asks.lstrip("~"))
            if set(IDENT.findall(t)) - {"int", "map"}:
                return None
            out[name] = "".join(t.split())
    return {n: out[n] for n in left}


class Printed(str):
    """A printed clause that remembers the clause it came from."""
    clause = None


def whole(kind):
    """Integers, booleans and lists of them: values that Go and the exact evaluator read alike."""
    return kind.split(":")[-1] in ("int", "bool")


class Go(langtest.Language):
    name = "go"
    suffixes = (".go",)
    needs = ("go",)
    file = "unit.go"
    int_range = (-(2 ** 31), 2 ** 31 - 1)        # int32 parameters take every generated value
    KINDS = {"int": "int", "int64": "int", "int32": "int", "rune": "int", "int8": "int", "int16": "int", "uint8": "int", "byte": "int", "uint16": "int", "uint32": "int",
             "uint64": "int", "uint": "int", "bool": "bool", "string": "str", "float64": "float"}
    CANON = {"int": "int64", "bool": "bool", "str": "string", "float": "float64"}
    # Nothing that reaches outside the function is run on generated inputs. These give the
    # reason in words for the common cases; `gate` below reads the import declarations exactly.
    refuse = (
        r"\bap_\w+",
        r"^[ \t]*func\s+main\s*\(",
        r"^[ \t]*import\s*\(.*\S", r"^[ \t]*import\b.*;",
        r"\bos\.", r"\bexec\.", r'"net(?:/[\w/]+)?"', r"\bnet\.", r"\bhttp\.", r"\bunsafe\b", r"\bsyscall\b",
        r"\btime\.", r"\brand\.", r"\bruntime\.", r"\bio\.", r"\bioutil\.", r"\breflect\.", r"//go:(?!(?:build|generate|noinline|inline|nosplit|norace|noescape|fix)\b)",
        r"^[ \t]*go\s+\S", r"[;{}]\s*go\s+(?:func\b|\w+\s*[.(])",
        # a file that gives its own meaning to a name the harness relies on
        r"^(?:func|type|var|const)\s+(?:len|make|panic|recover|append|any|error|nil|true|false|"
        r"int|int32|int64|bool|string|float64|result)\b",
    )

    cuts, refuse_part = True, refuse

    def alone(self, text, name, strict=True):
        try:
            return needed(text, name)
        except ValueError as e:
            raise Unreadable(str(e))

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        quiet = blank(text)
        out, types = [], self.declared(quiet)
        for m in FUNC.finditer(quiet):
            line = quiet.count("\n", 0, m.start()) + 1
            i = SPACE.match(quiet, m.end()).end()
            receiver = None
            if quiet[i:i + 1] == "(":
                end = closing(quiet, i)
                if end < 0:
                    continue
                receiver = fields(quiet[i + 1:end - 1])
                i = SPACE.match(quiet, end).end()
            got = IDENT.match(quiet, i)
            if not got:
                continue                         # a function literal that starts a line
            name, i = got.group(0), SPACE.match(quiet, got.end()).end()
            generic = None
            if quiet[i:i + 1] == "[":
                end = closing(quiet, i)
                if end < 0:
                    continue
                generic, i = " ".join(quiet[i:end].split()), SPACE.match(quiet, end).end()
            if quiet[i:i + 1] != "(":
                continue
            end = closing(quiet, i)
            if end < 0:
                continue
            params = [(p or "_", t if p and p != "_" else None) for p, t in fields(quiet[i + 1:end - 1])]
            # the result runs to the brace that opens the body
            k, body = end, -1
            while k < len(quiet):
                c = quiet[k]
                if c == "{":
                    if re.search(r"\b(?:interface|struct)\s*$", quiet[end:k]):
                        k = closing(quiet, k)
                        if k < 0:
                            break
                        continue
                    body = k
                    break
                if c in "([":
                    k = closing(quiet, k)
                    if k < 0:
                        break
                    continue
                if c == "\n":
                    break                        # a declaration without a body
                k += 1
            if body < 0:
                continue
            result = quiet[end:body].strip()
            results = [t for _, t in fields(result[1:-1])] if result.startswith("(") and closing(
                result, 0) == len(result) else ([" ".join(result.split())] if result else [])
            shape, ret = self.shape(results)
            spread = bool(params and (params[-1][1] or "").startswith("..."))
            if spread:
                params[-1] = (params[-1][0], "[]" + params[-1][1][3:].strip())
            if receiver is not None:
                # a method is not called by its plain name: it has no values for its receiver
                recv = receiver[0] if receiver else (None, None)
                base = re.sub(r"[^\w]", "", (recv[1] or "").split("[")[0]) or "receiver"
                name = "%s.%s" % (base, name)
                # Any value of a named number, text or list is one a program can have. The fields of a struct can depend on each other,
                # and values that no program makes would only give false alarms.
                known = self.tree(recv[1] or "", types, 0) if recv[1] and "[" not in recv[1] else None
                known = known[1] if known and known[0] == "pointer" else known
                if known and known[0] != "struct":
                    params = [(recv[0] if recv[0] and recv[0] != "_" else "receiver", recv[1])] + params
                else:
                    params = [(recv[0] if recv[0] and recv[0] != "_" else "receiver", None)] + [(p, None) for p, _ in params]
            elif generic is not None:
                chosen = instance(generic)
                if chosen:
                    put = lambda t: t and re.sub(r"(?<![\w.])(?:%s)\b" % "|".join(chosen), lambda m: chosen[m.group(0)], t)
                    params, results = [(p, put(t)) for p, t in params], [put(t) for t in results]
                    shape, ret = self.shape(results)
                else:
                    params = [("type parameters %s" % generic, None)] + [(p, None) for p, _ in params]
            out.append({"name": name, "line": line, "params": params, "ret": ret, "kinds": [self.composite(t, types) for _, t in params],
                        "go": {"results": results, "shape": shape,
                        "call": "ap_a0.%s" % name.split(".")[-1] if receiver is not None else name + ("[%s]" % ", ".join(chosen.values()) if generic is not None and chosen else ""),
                        "method": receiver is not None, "spread": spread}, "said": "It was run with the type parameters %s and no others" % ", ".join("%s = %s" % x for x in chosen.items()) if generic is not None and chosen else None})
        return out

    # Values that only the function sees: structs, maps and lists of them, and integers of other sizes. A clause can ask for
    # their length and nothing else. The kind is "go:" and [Go type, tree].
    SIZES = {"int8": 7, "int16": 15, "int32": 31, "rune": 31, "int64": 63, "int": 63, "uint8": -8, "byte": -8, "uint16": -16, "uint32": -32,
             "uint64": -64, "uint": -64}

    def declared(self, quiet):
        """{name: the text of its type} for the type declarations at the top of the file; None for a name that is not plain."""
        out = {}
        for m in re.finditer(r"^type[ \t]+([A-Za-z_]\w*)([ \t]*\[[^\]\n]*\])?[ \t]*(=?)[ \t]*", quiet, re.M):
            rest = quiet[m.end():]
            s = re.match(r"struct\s*\{", rest)
            end = closing(rest, s.end() - 1) if s else -1
            text = rest[:end] if s else rest.split("\n")[0].strip()
            generic = m.group(2) and not (m.group(2).strip() == "[]" or re.fullmatch(r"\s*\[\d+\]", m.group(2)))
            if m.group(2) and not generic:
                text = m.group(2).strip() + text
            out[m.group(1)] = None if m.group(1) in out or generic or s and end < 0 else text
        return out

    def composite(self, t, types):
        if not t:
            return None
        t = " ".join(t.split())
        if self.kind(t):
            return None
        tree = self.tree(t, types, 0)
        return "go:" + json.dumps([t, tree]) if tree else None

    def tree(self, t, types, depth):
        t = t.strip()
        if depth > 5:
            return None
        if t in ("string", "bool", "float64"):
            return ["plain", {"string": "str", "bool": "bool", "float64": "float"}[t], t]
        if t in self.SIZES and t not in types:
            return ["int", self.SIZES[t], t]
        if t.startswith("[]"):
            inner = self.tree(t[2:], types, depth + 1)
            return ["list", inner, t] if inner else None
        if t.startswith("map["):
            end = closing(t, 3)
            k, v = self.tree(t[4:end - 1], types, depth + 1), self.tree(t[end:], types, depth + 1)
            return ["map", k, v, t] if k and v and k[0] in ("plain", "int") else None
        if t.startswith("*"):
            inner = self.tree(t[1:], types, depth + 1)
            return ["pointer", inner, t] if inner and inner[0] != "pointer" else None
        if not types.get(t):
            return None
        under = types[t]
        if not under.startswith("struct"):
            inner = self.tree(under, types, depth + 1)
            return inner[:-1] + [t] if inner and inner[0] in ("plain", "int", "list", "map") else None
        rows = []
        for row in re.split(r"[;\n]", under[under.index("{") + 1:-1]):
            row = re.sub(r"[\"`].*$", "", row).strip()
            if not row:
                continue
            m = re.match(r"([A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*)\s+(\S.*)$", row)
            inner = self.tree(m.group(2), types, depth + 1) if m else None
            if inner is None:
                return None             # an embedded type, a function, an interface
            rows += [[n.strip(), inner] for n in m.group(1).split(",") if n.strip() != "_"]
        return ["struct", rows, t]

    def make(self, kind, rng, pool):
        if not kind.startswith("go:"):
            return langtest.make(kind, rng, pool)

        def value(tree, depth):
            if tree[0] == "plain":
                return langtest.make(tree[1], rng, pool)
            if tree[0] == "int":
                v, bits = langtest.make("int", rng, pool), tree[1]
                return max(0, min(2 ** -bits - 1, abs(v))) if bits < 0 else max(-2 ** bits, min(2 ** bits - 1, v))
            many = rng.choice((0, 1, 1, 2, 3, 4)) if depth < 2 else rng.choice((0, 1))
            if tree[0] == "list":
                return [value(tree[1], depth + 1) for _ in range(many)]
            if tree[0] == "map":
                out = {}
                for _ in range(many):
                    k = value(tree[1], depth + 1)
                    out[k] = value(tree[2], depth + 1)
                return out
            if tree[0] == "pointer":
                return value(tree[1], depth)
            return {n: value(x, depth + 1) for n, x in tree[1]}
        return value(json.loads(kind[3:])[1], 0)

    def written(self, v, tree):
        """The value as a Go literal of its own type."""
        if tree[0] in ("plain", "int"):
            text = Go.literal(self, v, tree[1] if tree[0] == "plain" else "int")
            return "%s(%s)" % (tree[2], text)
        if tree[0] == "list":
            return "%s{%s}" % (tree[2], ", ".join(self.written(x, tree[1]) for x in v))
        if tree[0] == "map":
            return "%s{%s}" % (tree[3], ", ".join("%s: %s" % (self.written(k, tree[1]), self.written(x, tree[2])) for k, x in v.items()))
        if tree[0] == "pointer":
            return ("&%s" if tree[1][0] == "struct" else "ap_ptr(%s)") % self.written(v, tree[1])
        return "%s{%s}" % (tree[2], ", ".join("%s: %s" % (n, self.written(v[n], x)) for n, x in tree[1]))

    def shape(self, results):
        """(how the result is taken, the type of `result`): value, value_error, error, void, or None."""
        if not results:
            return "void", None
        if None in results:
            return None, None
        if results == ["error"]:
            return "error", None
        if len(results) == 1 and self.kind(results[0]):
            return "value", results[0]
        if len(results) == 2 and results[1] == "error" and self.kind(results[0]):
            return "value_error", results[0]
        return None, None

    def kind(self, t):
        t = "".join(t.split())
        if t in self.KINDS:
            return self.KINDS[t]
        if t.startswith("[]"):
            inner = self.kind(t[2:])
            return "list:" + inner if inner else None
        return None

    # --- printing values and clauses ---------------------------------------------------
    def canon(self, kind):
        if kind.startswith("go:"):          # made anew by each call: maps and lists are shared by plain copies
            return "func() " + json.loads(kind[3:])[0]
        return "[]" + self.canon(kind[5:]) if kind.startswith("list:") else self.CANON[kind]

    def literal(self, v, kind):
        if kind.startswith("go:"):
            t, tree = json.loads(kind[3:])
            return "func() %s { return %s }" % (t, self.written(v, tree))
        if kind == "str":
            return json.dumps(v, ensure_ascii=False)
        if kind == "float" and (v != v or v in (float("inf"), float("-inf"))):
            raise Unreadable("a float that is not finite")
        return langtest.Language.literal(self, v, kind)

    def list_literal(self, items, kind):
        return "%s{%s}" % (self.canon(kind), ", ".join(items))

    def length(self, x):
        return "int64(len(%s))" % x

    def equal(self, a, b, negate=False):
        return "(%sap_eq(%s, %s))" % ("!" if negate else "", a, b)

    @staticmethod
    def variable(var):
        if var in KEYWORDS or var.startswith(("ap_", "old_")) or not IDENT.fullmatch(var):
            raise Unreadable("the bound name %s" % var)
        return var

    def forall(self, var, lo, hi, body, every=True):
        return "ap_%s(%s, %s, func(%s int64) bool { return %s })" % (
            "all" if every else "any", lo, hi, self.variable(var), body)

    def each(self, var, xs, body, every=True):
        # the element type is not known when the clause is printed: go through the positions
        return "ap_%s(0, int64(len(%s)), func(ap_k int64) bool { %s := %s[ap_k]; _ = %s; return %s })" % (
            "all" if every else "any", xs, self.variable(var), xs, var, body)

    def call(self, f, args):
        if f in ("abs", "tdiv", "rem", "fdiv", "fmod") and len(args) != (1 if f == "abs" else 2):
            raise Unreadable("%s with %d arguments" % (f, len(args)))
        if f in ("min", "max") and not args:
            raise Unreadable("%s of nothing" % f)
        return "ap_%s(%s)" % (f, ", ".join(args))

    def ternary(self, c, a, b):
        raise Unreadable("Go has no conditional expression")

    @staticmethod
    def constant(n):
        """The integer value of a constant expression, or None."""
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return n.value
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            v = Go.constant(n.operand)
            return None if v is None else -v
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
            a, b = Go.constant(n.left), Go.constant(n.right)
            if a is None or b is None:
                return None
            return a + b if isinstance(n.op, ast.Add) else a - b if isinstance(n.op, ast.Sub) else a * b
        return None

    def expr(self, n, params, bound=(), old=False):
        out = Printed(self.print(n, params, bound, old))
        out.clause = n
        return out

    def exact(self, fn, kinds, ensures):
        """The clauses for `sym/go_exact.py`, or None when they are not about whole numbers only."""
        from .lua import check
        ret = self.kind(fn["ret"]) if fn["ret"] else None
        trees = [getattr(c, "clause", None) for c in ensures]
        if None in trees or not all(whole(k) for k in kinds) or (ret and not whole(ret)):
            return None
        if any(isinstance(x, ast.Constant) and type(x.value) not in (int, bool) for t in trees for x in ast.walk(t)):
            return None
        try:
            for t in trees:
                check(t, [p for p, _ in fn["params"]])
        except Unreadable:
            return None
        return {"clauses": [ast.unparse(t) for t in trees], "params": [p for p, _ in fn["params"]], "result": bool(ret)}

    def print(self, n, params, bound=(), old=False):
        go = lambda x: self.expr(x, params, bound, old)
        if isinstance(n, ast.IfExp):
            raise Unreadable("Go has no conditional expression")
        if isinstance(n, (ast.BinOp, ast.UnaryOp)) and not isinstance(getattr(n, "op", None), ast.Not):
            v = self.constant(n)
            if v is not None:
                return self.literal(v, "int")
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
            # checked arithmetic: a clause is about integers, not about 64-bit words
            return "ap_%s(%s, %s)" % ({ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}[type(n.op)], go(n.left), go(n.right))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return "ap_neg(%s)" % go(n.operand)
        return langtest.Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    def gate(self, text, fn, ensures=()):
        """The reason this file or function is not run, or None."""
        try:
            _, paths = header(text)
        except ValueError as e:
            return "not run on generated inputs: %s" % e
        other = [p for p in paths if p not in ALLOWED]
        if other:
            return "not run on generated inputs: the file imports %s" % ", ".join('"%s"' % p for p in other)[:120]
        quiet = blank(text)
        if re.search(r"\bap_\w+", quiet):
            return "not run on generated inputs: the file uses a name that starts with ap_"
        if re.search(r"\bgo\s+(?:func\b|[A-Za-z_][\w.]*\s*\()", quiet):
            return "not run on generated inputs: the file starts goroutines"
        if fn["go"]["shape"] is None and (None in fn["go"]["results"] or any(
                re.search(r"\bresult\b", ast.unparse(c.clause) if getattr(c, "clause", None) else c) for c in ensures)):
            return ("the result (%s) is not one that can be checked: one value of a supported type, the same with "
                    "an error, an error alone, or nothing" % ", ".join(t or "?" for t in fn["go"]["results"]))
        return None

    def to_canon(self, e, t, kind, depth=0):
        """Go code for the clause's view of the Go value `e` of type `t`: always a fresh value."""
        if kind.startswith("go:"):          # a named number, text or truth value is seen as what it is
            tree = json.loads(kind[3:])[1]
            if tree[0] == "int":
                return ("ap_u64(uint64(%s))" if tree[1] == -64 else "int64(%s)") % e
            return "%s(%s)" % (self.CANON[tree[1]], e) if tree[0] == "plain" else e
        if kind == "int":
            return ("ap_u64(uint64(%s))" if "".join(t.split()) in ("uint", "uint64") else "int64(%s)") % e
        if not kind.startswith("list:"):
            return e
        inner, v = "".join(t.split())[2:], "ap_v%d" % depth
        return "ap_map(%s, func(%s %s) %s { return %s })" % (
            e, v, inner, self.canon(kind[5:]), self.to_canon(v, inner, kind[5:], depth + 1))

    def from_canon(self, e, t, kind, depth=0):
        """Go code for a fresh Go value of type `t` from the clause's view `e`."""
        t = "".join(t.split())
        if kind.startswith("go:"):
            return e + "()"
        if kind == "int":
            return "%s(%s)" % (t, e)
        if not kind.startswith("list:"):
            return e
        v = "ap_v%d" % depth
        return "ap_map(%s, func(%s %s) %s { return %s })" % (
            e, v, self.canon(kind[5:]), t[2:], self.from_canon(v, t[2:], kind[5:], depth + 1))

    PRELUDE = r"""
type ap_failure struct {
	Case    int    `json:"case"`
	Clause  int    `json:"clause"`
	Outcome string `json:"outcome"`
}

type ap_number interface{ int | int64 | float64 }

const ap_wrapped = "a number in the clause does not fit in 64 bits"

func ap_map[T, U any](xs []T, f func(T) U) []U {
	out := make([]U, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}
func ap_ptr[T any](v T) *T { return &v }
func ap_u64(v uint64) int64 {
	if v > 9223372036854775807 {
		panic(ap_wrapped)
	}
	return int64(v)
}
func ap_eq[T any](a, b T) bool { return ap_reflect.DeepEqual(a, b) }
func ap_all(lo, hi int64, f func(int64) bool) bool {
	for k := lo; k < hi; k++ {
		if !f(k) {
			return false
		}
	}
	return true
}
func ap_any(lo, hi int64, f func(int64) bool) bool {
	for k := lo; k < hi; k++ {
		if f(k) {
			return true
		}
	}
	return false
}
func ap_add64(a, b int64) int64 {
	s := a + b
	if (b > 0 && s < a) || (b < 0 && s > a) {
		panic(ap_wrapped)
	}
	return s
}
func ap_mul64(a, b int64) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	p := a * b
	if p/b != a || (a == -1 && b == -9223372036854775808) || (b == -1 && a == -9223372036854775808) {
		panic(ap_wrapped)
	}
	return p
}
func ap_int[T any](v int64) T {
	var zero T
	if _, small := any(zero).(int); small {
		if int64(int(v)) != v {
			panic(ap_wrapped)
		}
		return any(int(v)).(T)
	}
	return any(v).(T)
}
func ap_wide(v any) (int64, bool) {
	switch x := v.(type) {
	case int:
		return int64(x), true
	case int64:
		return x, true
	}
	return 0, false
}
func ap_add[T int | int64 | float64 | string](a, b T) T {
	if x, whole := ap_wide(a); whole {
		y, _ := ap_wide(b)
		return ap_int[T](ap_add64(x, y))
	}
	return a + b
}
func ap_sub[T ap_number](a, b T) T {
	if x, whole := ap_wide(a); whole {
		y, _ := ap_wide(b)
		if y == -9223372036854775808 {
			if x >= 0 {
				panic(ap_wrapped)
			}
			return ap_int[T](x - y)
		}
		return ap_int[T](ap_add64(x, -y))
	}
	return a - b
}
func ap_mul[T ap_number](a, b T) T {
	if x, whole := ap_wide(a); whole {
		y, _ := ap_wide(b)
		return ap_int[T](ap_mul64(x, y))
	}
	return a * b
}
func ap_neg[T ap_number](a T) T {
	if a < 0 && -a < 0 {
		panic(ap_wrapped)
	}
	return -a
}
func ap_abs[T ap_number](a T) T {
	if a < 0 {
		return ap_neg(a)
	}
	return a
}
func ap_min[T int | int64 | float64 | string](a T, more ...T) T {
	for _, x := range more {
		if x < a {
			a = x
		}
	}
	return a
}
func ap_max[T int | int64 | float64 | string](a T, more ...T) T {
	for _, x := range more {
		if x > a {
			a = x
		}
	}
	return a
}
func ap_tdiv(a, b int64) int64 {
	if b == -1 && a == -9223372036854775808 {
		panic(ap_wrapped)
	}
	return a / b
}
func ap_rem(a, b int64) int64 {
	if b == -1 {
		return 0
	}
	return a % b
}
func ap_fdiv(a, b int64) int64 {
	q := ap_tdiv(a, b)
	if ap_rem(a, b) != 0 && ((a < 0) != (b < 0)) {
		q--
	}
	return q
}
func ap_fmod(a, b int64) int64 {
	r := ap_rem(a, b)
	if r != 0 && ((r < 0) != (b < 0)) {
		r += b
	}
	return r
}
func ap_show(v any) string {
	b, err := ap_json.Marshal(v)
	if err != nil {
		return ap_fmt.Sprintf("%v", v)
	}
	return string(b)
}
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        why = self.gate(source, fn, ensures)
        if why:
            # `test` has no way to take a refusal from here: `command` reads this line back and
            # fails with the reason, which ends as "not tested"
            return MARK + " ".join(why.split()) + "\n"
        (start, end), _ = header(source)
        imports = ' import (ap_json "encoding/json"; ap_fmt "fmt"; ap_os "os"; ap_reflect "reflect"; ap_runtime "runtime")'
        text = source[:start] + "main;" + imports + source[end:]
        params, types = [p for p, _ in fn["params"]], [t for _, t in fn["params"]]
        for case in cases:          # to the numbers of the type, in the case itself: it is what a failure shows
            for i, (k, t) in enumerate(zip(kinds, types)):
                bits = self.SIZES.get("".join(t.split()).replace("[]", "")) if not k.startswith("go:") else None
                if bits and bits not in (63, 31):
                    low, high = (0, 2 ** min(-bits, 63) - 1) if bits < 0 else (-2 ** bits, 2 ** bits - 1)
                    clip = lambda v: [clip(x) for x in v] if isinstance(v, list) else max(low, min(high, abs(v) if bits < 0 and v > -2 ** 31 else v))
                    case[i] = clip(case[i])
        shape, n = fn["go"]["shape"] or "void", len(params)        # a result that no clause asks about is dropped
        rtype = fn["ret"] if shape in ("value", "value_error") else "struct{}"
        row = "type ap_row struct {%s}\n" % "".join(" P%d %s;" % (i, self.canon(k)) for i, k in enumerate(kinds))
        table = "var ap_cases = []ap_row{\n%s}\n" % "".join(
            "\t{%s},\n" % ", ".join(self.literal(v, k) for v, k in zip(case, kinds)) for case in cases)
        fresh = ["()" if k.startswith("go:") else "" for k in kinds]
        first = ["ap_c.P%d%s" % (i, fresh[i]) for i in range(n)]
        first = [self.to_canon(e, "", k) if k.startswith("go:") else e for e, k in zip(first, kinds)]
        entry = "".join("\t%s := %s\n\t%s := %s\n\t_, _ = %s, %s\n" % (
            p, first[i], self.old_name(p), first[i], p, self.old_name(p)) for i, p in enumerate(params))
        needs = ("func ap_requires(ap_c ap_row) (ap_ok bool) {\n"
                 "\tdefer func() {\n\t\tif recover() != nil {\n\t\t\tap_ok = false\n\t\t}\n\t}()\n"
                 "%s\treturn %s\n}\n" % (entry, " && ".join(requires) or "true"))
        formal = ", ".join("ap_a%d %s" % (i, t) for i, t in enumerate(types))
        actual = ", ".join("ap_a%d" % i for i in range(n))
        invoke = {"void": "\t%s(%s)\n", "value": "\tap_res = %s(%s)\n",
                  "value_error": "\tvar ap_err error\n\tap_res, ap_err = %s(%s)\n\tif ap_err != nil {\n\t\tap_state = 1\n\t}\n",
                  "error": "\tif ap_err := %s(%s); ap_err != nil {\n\t\tap_state = 1\n\t}\n"}[shape] % (fn["go"]["call"], ", ".join("ap_a%d" % i for i in range(fn["go"]["method"], n)) + ("..." if fn["go"]["spread"] else ""))
        # ap_state: 0 the function returned, 1 it declined the input, 2 the Go runtime stopped it
        call = ("func ap_call(%s) (ap_res %s, ap_state int, ap_msg string) {\n"
                "\tdefer func() {\n\t\tif ap_p := recover(); ap_p != nil {\n"
                "\t\t\tif ap_e, ap_is := ap_p.(ap_runtime.Error); ap_is {\n"
                "\t\t\t\tap_state, ap_msg = 2, \"panic: \"+ap_e.Error()\n\t\t\t} else {\n\t\t\t\tap_state = 1\n\t\t\t}\n"
                "\t\t}\n\t}()\n%s\treturn\n}\n" % (formal, rtype, invoke))
        after = "".join("\t%s := %s\n\t%s := %s\n\t_, _ = %s, %s\n" % (
            self.old_name(p), first[i], p, self.to_canon("ap_a%d" % i, types[i], kinds[i]), p, self.old_name(p))
            for i, p in enumerate(params))
        if shape in ("value", "value_error"):
            after += "\tresult := %s\n\t_ = result\n\tap_out = ap_show(result)\n" % self.to_canon(
                "ap_res", rtype, self.kind(rtype))
        else:
            after += "\tap_out = \"nothing; the arguments afterwards are \" + ap_show([]any{%s})\n" % ", ".join(params)
        checks = "".join("\tap_at = %d\n\tif !(%s) {\n\t\treturn %d, ap_out, \"\"\n\t}\n" % (j + 1, c, j)
                         for j, c in enumerate(ensures))
        holds = ("func ap_ensures(ap_c ap_row%s, ap_res %s) (ap_clause int, ap_out string, ap_bad string) {\n"
                 "\tap_at := 0\n\t_ = ap_at\n"
                 "\tdefer func() {\n\t\tif ap_p := recover(); ap_p != nil {\n"
                 "\t\t\tap_clause = -1\n"
                 "\t\t\tap_bad = ap_fmt.Sprintf(\"ensures clause %%d could not be evaluated on an input that was run: %%v\", ap_at, ap_p)\n"
                 "\t\t}\n\t}()\n%s%s\treturn -1, ap_out, \"\"\n}\n" % ("".join(", ap_a%d %s" % (i, t) for i, t in enumerate(types)),
                                                                   rtype, after, checks))
        make = "".join("\t\tap_a%d := %s\n" % (i, self.from_canon("ap_c.P%d" % i, types[i], kinds[i])) for i in range(n))
        exact = self.exact(fn, kinds, ensures)
        seen = ", ".join(self.to_canon("ap_a%d" % i, types[i], kinds[i]) for i in range(n))
        value = self.to_canon("ap_res", rtype, self.kind(rtype)) if exact and exact["result"] else "nil"
        note = ("\t\t\tif ap_w := len(ap_e) - len(ap_wrapped); ap_w >= 0 && ap_e[ap_w:] == ap_wrapped {\n\t\t\t\tap_late = append(ap_late, ap_row_late{ap_i, []any{%s}, "
                "[]any{%s}, %s})\n\t\t\t} else {\n\t\t\t\tap_complete = false\n\t\t\t}\n"
                % (", ".join("ap_c.P%d" % i for i in range(n)), seen, value)) if exact else "\t\t\tap_complete = false\n"
        late = ("type ap_row_late struct {\n\tCase int `json:\"case\"`\n\tBefore []any `json:\"before\"`\n"
                "\tAfter []any `json:\"after\"`\n\tResult any `json:\"result\"`\n}\n")
        main = ("func main() {\n"
                "\tap_ran, ap_bad := 0, \"\"\n"
                "\tap_complete := true\n\tvar ap_late []ap_row_late\n"
                "\tvar ap_fail *ap_failure\n"
                "\tfor ap_i := 0; ap_i < len(ap_cases) && ap_fail == nil && ap_ran < %d; ap_i++ {\n"
                "\t\tap_c := ap_cases[ap_i]\n"
                "\t\tif !ap_requires(ap_c) {\n\t\t\tcontinue\n\t\t}\n"
                "%s"
                "\t\tap_res, ap_state, ap_msg := ap_call(%s)\n"
                "\t\tif ap_state == 2 {\n\t\t\tap_fail = &ap_failure{ap_i, -1, ap_msg}\n\t\t\tbreak\n\t\t}\n"
                "\t\tif ap_state == 1 {\n\t\t\tcontinue\n\t\t}\n"
                "\t\tap_j, ap_out, ap_e := ap_ensures(ap_c%s, ap_res)\n"
                "\t\tif ap_e != \"\" {\n\t\t\tif ap_bad == \"\" {\n\t\t\t\tap_bad = ap_e\n\t\t\t}\n%s\t\t\tcontinue\n\t\t}\n"
                "\t\tif ap_j >= 0 {\n\t\t\tap_fail = &ap_failure{ap_i, ap_j, ap_out}\n\t\t\tbreak\n\t\t}\n"
                "\t\tap_ran++\n"
                "\t}\n"
                "\tif ap_fail == nil && ap_bad != \"\" {\n"
                "\t\t// a clause that could not be evaluated was not checked: this is not a pass\n"
                "\t\tif len(ap_late) > 0 {\n\t\t\tap_l, _ := ap_json.Marshal(map[string]any{\"rows\": ap_late, "
                "\"ran\": ap_ran, \"complete\": ap_complete})\n\t\t\tap_fmt.Println(\"\\nAP_LATE \" + string(ap_l))\n\t\t}\n"
                "\t\tap_fmt.Fprintln(ap_os.Stderr, ap_bad)\n\t\tap_os.Exit(1)\n\t}\n"
                "\tap_b, _ := ap_json.Marshal(struct {\n\t\tRan     int         `json:\"ran\"`\n"
                "\t\tFailure *ap_failure `json:\"failure\"`\n\t}{ap_ran, ap_fail})\n"
                "\tap_fmt.Println(\"\\n\" + string(ap_b))\n}\n"
                % (max(1, len(cases) // 6), make, actual, "".join(", ap_a%d" % i for i in range(n)), note))
        told = "//ap-clauses: " + json.dumps(exact) + "\n" if exact else ""
        return "\n".join((text, self.PRELUDE + late, row + table, needs, call, holds, main + told))

    def command(self, path, work):
        with open(path, encoding="utf-8") as fh:
            first = fh.readline()
        if first.startswith(MARK):
            return [([sys.executable, "-c", "import sys; sys.stderr.write(sys.argv[1]); sys.exit(1)",
                      first[len(MARK):].strip()], 20)]
        binary = os.path.join(work, "unit.bin")
        return [(["go", "build", "-o", binary, os.path.basename(path)], 120),
                ([sys.executable, "-I", os.path.join(HERE, "sym", "go_exact.py"), os.path.dirname(os.path.dirname(HERE)),
                  binary, path], 30)]

    def environment(self, work):
        # the user's build cache is kept (the standard library is compiled once, not per run);
        # nothing is fetched and no other toolchain, module or workspace is looked for
        env = dict(os.environ)
        env.update({"GOFLAGS": "-mod=mod", "GOPROXY": "off", "GOTOOLCHAIN": "local", "GOWORK": "off",
                    "CGO_ENABLED": "0", "GONOSUMDB": "*", "GOTELEMETRY": "off"})
        return env


LANGUAGE = Go()
