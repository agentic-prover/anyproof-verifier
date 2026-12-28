"""Split any source file into contract units. Purely lexical: nothing is imported or run.

Python uses the ast module. Other languages use a comment- and string-masked
scan for function-like headers. A file with no recognizable unit still yields
one whole-file unit, so every program file can carry a contract.
"""

import ast
import re

from .core import python_source, digest

LIMIT = 1 << 20
MAX_UNITS = 200
FILE_UNIT = "<file>"

MUTATORS = {
    "append",
    "extend",
    "insert",
    "pop",
    "remove",
    "clear",
    "sort",
    "reverse",
    "update",
    "add",
    "discard",
    "setdefault",
    "popitem",
    "write",
    "writelines",
}
IO_ROOTS = {
    "open",
    "print",
    "input",
    "os",
    "sys",
    "subprocess",
    "shutil",
    "socket",
    "requests",
    "urllib",
    "httpx",
    "sqlite3",
    "pathlib",
    "logging",
    "time",
    "random",
}


def fact(kind, text):
    return dict(kind=kind, text=text[:300])


# ---------------------------------------------------------------- Python


def _own(fn):
    """Nodes of this function, not of nested definitions."""
    stack = list(fn.body)
    while stack:
        node = stack.pop()
        yield node
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        stack.extend(ast.iter_child_nodes(node))


def _root(node):
    while isinstance(node, (ast.Attribute, ast.Subscript, ast.Call)):
        node = node.func if isinstance(node, ast.Call) else node.value
    return node.id if isinstance(node, ast.Name) else None


def _py_facts(fn):
    params = [
        a
        for a in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs
        if a.arg not in ("self", "cls")
    ]
    names = {a.arg for a in params}
    out = []
    typed = [f"{a.arg}: {ast.unparse(a.annotation)}" for a in params if a.annotation]
    if typed:
        out.append(fact("types", "parameters " + ", ".join(typed)))
    if fn.returns is not None:
        out.append(fact("types", "returns " + ast.unparse(fn.returns)))
    nodes = list(_own(fn))
    guarded = set()
    for n in nodes:
        if isinstance(n, ast.If) and not n.orelse and isinstance(n.body[0], ast.Raise):
            guarded.add(n.body[0])
            exc = n.body[0].exc
            out.append(
                fact(
                    "raises",
                    f"{_root(exc) or 'exception'} when {ast.unparse(n.test)}",
                )
            )
    mutated, wrote, io, bare, valued = set(), set(), set(), False, False
    for n in nodes:
        if isinstance(n, ast.Raise) and n not in guarded and n.exc is not None:
            out.append(fact("raises", (_root(n.exc) or "exception") + " on some path"))
        elif isinstance(n, ast.Assert):
            out.append(fact("asserts", ast.unparse(n.test)))
        elif isinstance(n, (ast.Global, ast.Nonlocal)):
            wrote.update(n.names)
        elif isinstance(n, ast.Call):
            f = n.func
            if (
                isinstance(f, ast.Attribute)
                and f.attr in MUTATORS
                and _root(f.value) in names
            ):
                mutated.add(_root(f.value))
            if _root(f) in IO_ROOTS and _root(f) not in names:
                io.add(_root(f))
            if _root(f) == fn.name:
                out.append(fact("termination", "recursive; needs a decreasing measure"))
        elif isinstance(n, (ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Delete)):
            targets = n.targets if hasattr(n, "targets") else [n.target]
            for t in targets:
                if isinstance(t, (ast.Subscript, ast.Attribute)):
                    r = _root(t)
                    if r in names:
                        mutated.add(r)
                    elif r == "self":
                        wrote.add("self." + ast.unparse(t).split(".", 1)[-1][:40])
        elif isinstance(n, ast.While):
            out.append(fact("termination", "while loop; needs a termination argument"))
        elif isinstance(n, ast.Return):
            if n.value is None or (
                isinstance(n.value, ast.Constant) and n.value.value is None
            ):
                bare = True
            else:
                valued = True
        elif isinstance(n, (ast.Yield, ast.YieldFrom)):
            out.append(fact("effects", "generator; results are produced lazily"))
        elif isinstance(n, ast.Await):
            out.append(fact("effects", "awaits; interleaving with other tasks"))
    if mutated:
        out.append(fact("effects", "mutates parameter " + ", ".join(sorted(mutated))))
    if wrote:
        out.append(fact("effects", "writes state " + ", ".join(sorted(wrote))))
    if io:
        out.append(fact("effects", "environment or I/O via " + ", ".join(sorted(io))))
    if not (mutated or wrote or io):
        out.append(
            fact("effects", "no parameter mutation, state write or I/O seen (callees not followed)")
        )
    if bare and valued:
        out.append(fact("returns", "returns None on some path and a value on another"))
    seen = set()
    return [f for f in out if not (f["text"] in seen or seen.add(f["text"]))]


# ---------------------------------------------------------------- neutral interface
SCALARS = {}
for _k, _names in dict(
    int="int integer long short byte i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize "
    "int8 int16 int32 int64 uint uint8 uint16 uint32 uint64 size_t ssize_t bigint",
    number="float double f32 f64 float32 float64 number decimal real",
    bool="bool boolean _bool",
    text="str string char text",
    bytes="bytes bytearray",
    none="none void unit nil null ()",
    any="any object interface{} unknown",
).items():
    for _n in _names.split():
        SCALARS[_n] = _k
LISTS = {"list", "vec", "array", "arraylist", "sequence", "slice", "iterable", "tuple", "vector"}
SETS = {"set", "hashset", "frozenset", "btreeset"}
MAPS = {"dict", "map", "hashmap", "mapping", "record", "btreemap", "treemap"}
OPTIONS = {"optional", "option", "maybe"}
MODIFIERS = set(
    "public private protected static export default function func fn def async pub inline "
    "extern virtual override final abstract const constexpr unsafe fun sub suspend open".split()
)


def _split(text, sep=","):
    out, depth, cur = [], 0, ""
    for ch in text:
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        if ch == sep and depth <= 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    return [x.strip() for x in out + [cur] if x.strip()]


def neutral(t, depth=0):
    """Map a type written in any language to a small shared vocabulary."""
    t = " ".join(str(t or "").split()).strip("'\"")
    if not t or depth > 6:
        return "any"
    while True:
        m = re.match(r"(const|final|mut|unsigned|signed|struct|readonly|dyn)\s+|&mut\s*|[&*]+\s*", t)
        if not m:
            break
        t = t[m.end() :]
    t = t.rstrip("*& ")
    parts = _split(t, "|")
    if len(parts) > 1:
        rest = [x for x in parts if x.lower() not in ("none", "null", "undefined", "nil")]
        inner = neutral(rest[0], depth + 1) if len(rest) == 1 else "any"
        return inner if len(rest) == len(parts) and len(rest) == 1 else f"optional<{inner}>"
    if t.endswith("?"):
        return f"optional<{neutral(t[:-1], depth + 1)}>"
    if t.startswith("[]"):
        return f"list<{neutral(t[2:], depth + 1)}>"
    if t.endswith("[]"):
        return f"list<{neutral(t[:-2], depth + 1)}>"
    m = re.match(r"([\w.:]+)\s*[\[<](.*)[\]>]$", t)
    if m:
        head = re.split(r"[.:]", m.group(1))[-1].lower()
        args = [neutral(a, depth + 1) for a in _split(m.group(2))]
        if head in LISTS and args:
            return f"list<{args[0]}>"
        if head in SETS and args:
            return f"set<{args[0]}>"
        if head in MAPS and len(args) == 2:
            return f"map<{args[0]}, {args[1]}>"
        if head in OPTIONS and args:
            return f"optional<{args[0]}>"
        return f"{m.group(1)}<{', '.join(args)}>"
    low = t.lower()
    if low in SCALARS:
        return SCALARS[low]
    if low in LISTS:
        return "list<any>"
    if low in SETS:
        return "set<any>"
    if low in MAPS:
        return "map<any, any>"
    return t[:80]


def face(name, params, returns):
    """Language-neutral interface: the same shape whatever the source language."""
    params = [dict(name=n, type=t) for n, t in params[:40]]
    text = "%s(%s) -> %s" % (name, ", ".join(f"{p['name']}: {p['type']}" for p in params), returns)
    return dict(params=params, returns=returns, text=text[:500])


def _lex_face(name, signature, suffix):
    simple = re.split(r"[.#]", name)[-1] if name not in (FILE_UNIT,) else name
    m = re.search(re.escape(simple) + r"\s*(<[^()]*>)?\s*\(", signature)
    start = m.end() - 1 if m else signature.find("(")
    if start < 0:
        return face(name, [], "any")
    depth, end = 0, len(signature)
    for i in range(start, len(signature)):
        depth += signature[i] == "("
        depth -= signature[i] == ")"
        if depth == 0:
            end = i
            break
    params, pending = [], []
    for part in _split(signature[start + 1 : end]):
        part = re.split(r"\s=\s|=(?!=)", part)[0].strip()
        part = re.sub(r"^(\.\.\.|\*\*?|@\w+\s+)", "", part)
        if not part or part in ("void", "self", "&self", "&mut self", "this", "cls"):
            continue
        if separator := re.search(r"(?<!:):(?!:)", part):
            n, t = part[:separator.start()], part[separator.end():]
            kind = neutral(t)
            if n.strip().endswith("?") and not kind.startswith("optional<"):
                kind = f"optional<{kind}>"
            params.append((n.strip().lstrip("$").rstrip("?"), kind))
        elif suffix == ".go":
            bits = part.split(None, 1)
            if len(bits) == 1:
                pending.append(bits[0])
            else:
                kind = neutral(bits[1])
                params += [(x, kind) for x in pending] + [(bits[0], kind)]
                pending = []
        else:
            bits = re.split(r"\s+(?=[*&]*[\w$]+(\[\])?$)", part, maxsplit=1)
            if len(bits) >= 2 and bits[0]:
                params.append((bits[-1].lstrip("*&$").replace("[]", "") if not bits[-1].endswith("[]") else bits[-1][:-2].lstrip("*&$"), neutral(bits[0])))
            else:
                params.append((part.lstrip("*&$"), "any"))
    params += [(x, "any") for x in pending]
    after = signature[end + 1 :].strip()
    after = re.sub(r"\b(throws|where|noexcept|const|override)\b.*$", "", after).strip(" {:;")
    after = re.sub(r"^(->|=>)\s*|\s*=>$", "", after).strip(" {:;")
    if after:
        returns = neutral(after)
    else:
        head = signature[: m.start() if m else start].split()
        head = [w for w in head if w.lower() not in MODIFIERS and not w.startswith(("(", "@", "#", "["))]
        returns = neutral(" ".join(head)) if head else "any"
    return face(name, params, returns)



def _py_body_key(fn):
    body = fn.body
    if ast.get_docstring(fn) is not None:
        body = body[1:]
    return ast.dump(ast.Module(body=body, type_ignores=[])) + "|".join(
        ast.dump(d) for d in fn.decorator_list
    )


def _py_face(name, fn, method):
    a = fn.args
    params = []
    for arg in a.posonlyargs + a.args + ([a.vararg] if a.vararg else []) + a.kwonlyargs + ([a.kwarg] if a.kwarg else []):
        if method and arg.arg in ("self", "cls") and not params:
            continue
        kind = neutral(ast.unparse(arg.annotation)) if arg.annotation else "any"
        if arg is a.vararg:
            kind = f"list<{kind}>"
        elif arg is a.kwarg:
            kind = f"map<text, {kind}>"
        params.append((arg.arg, kind))
    return face(name, params, neutral(ast.unparse(fn.returns)) if fn.returns else "any")


def _python(text):
    tree = ast.parse(text)
    units = []

    def visit(node, prefix):
        for n in node.body:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                head = ("async def " if isinstance(n, ast.AsyncFunctionDef) else "def ") + (
                    f"{n.name}({ast.unparse(n.args)})"
                    + (" -> " + ast.unparse(n.returns) if n.returns else "")
                )
                units.append(
                    dict(
                        name=prefix + n.name,
                        kind="method" if prefix else "function",
                        signature=head[:400],
                        lines=[n.lineno, n.end_lineno],
                        key=head + _py_body_key(n),
                        derived=_py_facts(n),
                        doc=(ast.get_docstring(n) or "").strip().split("\n")[0][:200],
                        interface=_py_face(prefix + n.name, n, bool(prefix)),
                    )
                )
            elif isinstance(n, ast.ClassDef):
                visit(n, prefix + n.name + ".")

    visit(tree, "")
    rest = [
        n
        for n in tree.body
        if not isinstance(
            n,
            (
                ast.FunctionDef,
                ast.AsyncFunctionDef,
                ast.ClassDef,
                ast.Import,
                ast.ImportFrom,
            ),
        )
        and not (isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant))
    ]
    if rest and (not units or any(not isinstance(n, (ast.Assign, ast.AnnAssign)) for n in rest)):
        units.append(
            dict(
                name="<module>",
                kind="module",
                signature="module-level statements",
                lines=[rest[0].lineno, rest[-1].end_lineno],
                key="".join(ast.dump(n) for n in rest),
                derived=[fact("effects", "runs at import or script start")],
                doc="",
            )
        )
    return units


# ---------------------------------------------------------------- other languages

HASH_COMMENTS = {
    ".rb",
    ".sh",
    ".bash",
    ".zsh",
    ".pl",
    ".pm",
    ".r",
    ".jl",
    ".ex",
    ".exs",
    ".nim",
    ".tcl",
    ".ps1",
    ".mk",
    ".cmake",
    ".tf",
    ".nix",
    ".awk",
    ".fish",
    "",
}
PREPROCESSED = {".c", ".h", ".cc", ".cpp", ".cxx", ".hpp", ".hh", ".m", ".mm", ".cs"}
DASH_COMMENTS = {".lua", ".hs", ".sql", ".ada", ".adb", ".ads", ".elm", ".vhd"}
CONTROL = set(
    "if for while switch catch return else do try sizeof function new delete throw "
    "case when match with using lock synchronized foreach elif until unless defer go "
    "select await typeof in of and or not loop guard repeat finally".split()
)
KEYWORD = re.compile(
    r"\b(?:function\*?|fn|func|def|defp|fun|sub|proc|method)\s+"
    r"(?:\(\s*\w*\s*\*?\s*(\w*)[^)]*\)\s*)?([A-Za-z_$][\w$]*(?:(?:\.|::|:)[A-Za-z_$][\w$]*)*[?!]?)"
)
ARROW = re.compile(
    r"\b(?:const|let|var|val)\s+([A-Za-z_$][\w$]*)\b[^=]*=\s*(?:async\s+)?"
    r"(?:function\b.*|(?:\([^{}]*\)|[A-Za-z_$][\w$]*)\s*(?::[^=]+)?=>\s*)$",
    re.S,
)
CONTAINER = re.compile(
    r"\b(class|struct|interface|impl|trait|enum|namespace|module|object|extension|protocol|mod|record)\b"
    r"\s*(?:<[^{}]*?>\s*)?([A-Za-z_$][\w$.:]*)?"
)
TAIL = re.compile(
    r"(?:\s*(?:->|:)\s*[^(){};=]*"
    r"|\s+(?:const|noexcept|override|final|mut|async|throws\s+[\w.,\s]+|where\s+[^{]*))+$"
)
LINE_DEF = re.compile(
    r"^([ \t]*)(?:local\s+)?(?:function|def|defp|sub|proc|fun|func)\s+"
    r"([A-Za-z_][\w.:]*[?!]?)",
    re.M,
)
SHELL_DEF = re.compile(r"^([ \t]*)([A-Za-z_][\w-]*)\s*\(\)\s*$", re.M)
LEXICAL = [
    ("raises", r"\b(throw|raise|panic!?|abort|unwrap|expect|die|exit)\b", "can fail via "),
    ("asserts", r"\b(assert\w*!?|require|ensure|check|precondition|invariant)\b", "checks "),
    (
        "effects",
        r"\b(printf|puts|println!?|print|console|fopen|fetch|fs|System\.out|cout|cin|"
        r"http|exec\w*|spawn|socket|query|execute|echo|curl|rm|mv|write\w*|read\w*)\b",
        "environment or I/O via ",
    ),
    (
        "memory",
        r"\b(unsafe|malloc|calloc|realloc|free|memcpy|memmove|strcpy|strcat|sprintf|alloca|delete)\b",
        "memory safety obligations from ",
    ),
    (
        "concurrency",
        r"\b(async|await|go|thread\w*|mutex|lock|synchronized|atomic\w*|chan|select)\b",
        "ordering obligations from ",
    ),
    ("termination", r"\b(while|loop|for)\b", "loop "),
]


def mask(text, suffix):
    """Blank comments and string contents, keeping offsets and newlines."""
    hashes = suffix in HASH_COMMENTS
    dashes = suffix in DASH_COMMENTS
    out = list(text)
    i, n = 0, len(text)

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        two = text[i : i + 2]
        if (
            (two == "//" and not hashes and not dashes)
            or (c == "#" and hashes)
            or (two == "--" and dashes)
        ):
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif two == "/*" and not hashes:
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            blank(i, j)
            i = j
        elif c in "\"`" or (c == "'" and _quote(text, i, suffix == ".rs")):
            j = i + 1
            while j < n and text[j] != c:
                if text[j] == "\\":
                    j += 1
                if c != "`" and j < n and text[j] == "\n":
                    break
                j += 1
            blank(i + 1, j)
            i = j + 1
        else:
            i += 1
    if suffix in PREPROCESSED:
        for m in re.finditer(r"(?m)^[ \t]*#.*(?:\\\n.*)*$", "".join(out)):
            blank(m.start(), m.end())
    return "".join(out)


def _quote(text, i, rust):
    """A single quote opens a literal only if it closes on the same line."""
    j = text.find("'", i + 1, i + 200)
    line = text.find("\n", i + 1, i + 200)
    if j < 0 or (0 <= line < j):
        return False
    return not rust or j - i <= 3 or text[i + 1] == "\\"


def _lexical(body):
    out = []
    for kind, pattern, label in LEXICAL:
        hits = sorted({m.group(1) for m in re.finditer(pattern, body)})
        if hits:
            out.append(fact(kind, label + ", ".join(hits[:8]) + " (lexical)"))
    return out


def _unit(name, kind, text, masked, start, end, head_start):
    body = masked[start:end]
    return dict(
        name=name,
        kind=kind,
        signature=" ".join(text[head_start:start].split())[:400],
        lines=[text.count("\n", 0, head_start) + 1, text.count("\n", 0, end) + 1],
        key=" ".join(text[head_start:end].split()),
        derived=_lexical(body),
        doc="",
    )


def _header_name(header):
    m = None
    for m in KEYWORD.finditer(header):
        pass
    if m and m.group(2) not in CONTROL:
        if m.group(1):
            return m.group(1) + "." + m.group(2), "method"
        return m.group(2), "function"
    m = ARROW.search(header)
    if m:
        return m.group(1), "function"
    core = TAIL.sub("", header.rstrip())
    if core.endswith(")"):
        depth = 0
        for k in range(len(core) - 1, -1, -1):
            depth += (core[k] == ")") - (core[k] == "(")
            if depth == 0:
                m = re.search(r"([A-Za-z_~$][\w$]*(?:::[~\w]+)*)\s*$", core[:k])
                if m and m.group(1) not in CONTROL and "=" not in core[:k]:
                    return m.group(1), "function"
                break
    return None, None


def _braces(text, masked):
    pairs, stack = {}, []
    for i, c in enumerate(masked):
        if c == "{":
            stack.append(i)
        elif c == "}" and stack:
            pairs[stack.pop()] = i
    units = []

    def walk(lo, hi, prefix, depth):
        i = lo
        last = lo
        while i < hi and len(units) < MAX_UNITS:
            c = masked[i]
            if c in ";}":
                last = i + 1
            elif c == "{":
                close = pairs.get(i)
                if close is None:
                    return
                header = masked[last:i]
                head_start = last + len(header) - len(header.lstrip())
                container = None
                for container in CONTAINER.finditer(header):
                    pass
                name, kind = _header_name(header)
                if name:
                    if prefix and "." not in name and "::" not in name:
                        name, kind = prefix + name, "method"
                    units.append(
                        _unit(name, kind, text, masked, i, close + 1, head_start)
                    )
                elif container and depth < 4:
                    label = container.group(2) or ""
                    target = re.search(r"\bfor\s+([A-Za-z_][\w:]*)", header)
                    if container.group(1) == "impl" and target:
                        label = target.group(1)
                    walk(i + 1, close, (prefix + label + ".") if label else prefix, depth + 1)
                i = close
                last = close + 1
            i += 1

    walk(0, len(masked), "", 0)
    return units


def _lines(text, masked):
    hits = [(m.start(), len(m.group(1).expandtabs()), m.group(2)) for m in LINE_DEF.finditer(masked)]
    hits += [(m.start(), len(m.group(1).expandtabs()), m.group(2)) for m in SHELL_DEF.finditer(masked)]
    hits.sort()
    units = []
    for k, (start, indent, name) in enumerate(hits[:MAX_UNITS]):
        end = len(text)
        for later, other, _ in hits[k + 1 :]:
            if other <= indent:
                end = later
                break
        close = re.compile(r"^[ \t]{0,%d}end\b" % indent, re.M).search(masked, start, end)
        if close:
            end = close.end()
        eol = text.find("\n", start)
        eol = end if eol < 0 else min(eol, end)
        u = _unit(name, "function", text, masked, eol, end, start)
        u["lines"][1] = text.count("\n", 0, end) + (0 if text[:end].endswith("\n") else 1)
        units.append(u)
    return units


def extract(name, raw):
    """Return (language label, units). Each unit has name, kind, signature, lines, fingerprint, derived."""
    suffix = "." + name.rsplit(".", 1)[-1].lower() if "." in name.rsplit("/", 1)[-1] else ""
    units, language = [], suffix.lstrip(".") or "text"
    text = None
    if len(raw) <= LIMIT:
        try:
            text = python_source(raw) if suffix in (".py", ".pyi") else raw.decode("utf8")
        except UnicodeDecodeError:
            text = None
    if suffix == ".lean":
        from . import lean_units
        return lean_units.extract(text, raw, MAX_UNITS, face)
    if text is not None:
        if suffix in (".py", ".pyi"):
            language = "python"
            try:
                units = _python(text)
            except (SyntaxError, ValueError, RecursionError):
                units = []
        else:
            masked = mask(text, suffix)
            units = _braces(text, masked) or _lines(text, masked)
    if not units:
        lines = raw.count(b"\n") + 1
        units = [
            dict(
                name=FILE_UNIT,
                kind="file",
                signature="whole file",
                lines=[1, lines],
                key=None,
                derived=_lexical(text or "") if text else [],
                doc="",
            )
        ]
    seen, out = {}, []
    for u in units[:MAX_UNITS]:
        n = seen.get(u["name"], 0)
        seen[u["name"]] = n + 1
        if n:
            u["name"] += f"#{n + 1}"
        key = u.pop("key")
        u["body_sha256"] = digest(raw if key is None else key.encode())
        if "interface" not in u:
            u["interface"] = (
                _lex_face(u["name"], u["signature"], suffix)
                if u["kind"] in ("function", "method")
                else face(u["name"], [], "none")
            )
        u["calls"] = []
        out.append(u)
    # Evidence for a unit also depends on the same-file units it mentions.
    names = {u["name"].rsplit(".", 1)[-1]: u for u in out}
    bodies = {}
    if text is not None:
        rows = text.split("\n")
        for u in out:
            chunk = "\n".join(rows[u["lines"][0] - 1 : u["lines"][1]])
            bodies[u["name"]] = set(re.findall(r"[A-Za-z_$][\w$]*", chunk))
            own = re.split(r"[.#]", u["name"])[-1]
            # Names this unit calls. Used to find contracts of code it relies on.
            u["calls"] = sorted(
                {w for w in re.findall(r"([A-Za-z_$][\w$]*)\s*\(", chunk)}
                - CONTROL
                - {own, "def", "func", "function", "fn"}
            )[:120]
    for u in out:
        reach, todo = {u["name"]}, [u["name"]]
        while todo:
            for word in bodies.get(todo.pop(), ()):
                dep = names.get(word)
                if dep and dep["name"] not in reach:
                    reach.add(dep["name"])
                    todo.append(dep["name"])
        deps = sorted(reach - {u["name"]})
        u["depends"] = deps[:50]
        by = {x["name"]: x["body_sha256"] for x in out}
        u["fingerprint"] = digest(
            (u["body_sha256"] + "".join(by[d] for d in deps)).encode()
        )
    return language, out
