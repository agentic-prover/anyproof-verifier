"""Whether the names a proof relies on mean what they usually mean in a file.

A proof reads `int`, `i32` or `g` by its spelling. A file can give such a name another meaning: `type i32 = i64;`,
`#define int long long`, `int = float`, or a second binding of `g` further down. Traced execution runs only the
functions it needs, and most tools get a copy, so the other meaning would be lost without a trace. Each function
here gives a reason to refuse, or None. When in doubt the answer is a refusal."""
import ast
import builtins
import os
import re
import subprocess
import sys
from . import procs

# ---------------------------------------------------------------- spelling

ASCII_ESCAPE = re.compile(r"(?<!\\)(?:\\\\)*\\u+00[0-7][0-9a-fA-F]")
SPLIT = re.compile(r"\w\\[ \t]*\n\w|/\\[ \t]*\n[/*]|\*\\[ \t]*\n/|\\[ \t]+\n|^[ \t]*#[ \t]*\\[ \t]*\n", re.M)
COOKIE = re.compile(r"^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)")


def spelling(text, lang):
    """A reason when a compiler could read another program in these characters than a parser of its text does. A comment that
    ends where only one of the two sees a line end hides a statement; so does a comment written in another encoding."""
    if re.search(r"\r(?!\n)", text):
        return "the file has a carriage return without a line feed, which some tools read as the end of a line and others do not"
    if "\0" in text:
        return "the file contains a NUL character"
    if lang == "java" and ASCII_ESCAPE.search(text):
        return "the file writes a plain character as \\u00.., which the Java compiler replaces before it reads the program"
    if lang == "python":
        for line in text.lstrip("\ufeff").split("\n")[:2]:
            m = COOKIE.match(line)
            if m and m.group(1).lower().replace("_", "-") not in ("utf-8", "utf8", "utf-8-unix", "ascii", "us-ascii"):
                return "the file declares the encoding %s; only UTF-8 is read" % m.group(1)
    if lang in ("c", "cpp"):
        if re.search(r"\?\?[=/'()!<>-]", text):
            return "the file contains a trigraph (such as ??/), which only some compiler settings replace"
        if SPLIT.search(text.replace("\r\n", "\n")):
            return "a word or a comment mark of the file is split by a backslash at the end of a line"
    return None


# ---------------------------------------------------------------- Python

TYPES = {n for n in dir(builtins) if isinstance(getattr(builtins, n), type) and not n[0].isupper()}
SPACES = {"globals", "vars", "locals"}


def _outer(body):
    """The nodes that run in the scope of `body`: not the insides of functions, classes and comprehensions."""
    todo = list(body)
    while todo:
        n = todo.pop()
        yield n
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            continue
        for c in ast.iter_child_nodes(n):
            if isinstance(n, ast.comprehension) and c is n.target:
                continue
            todo.append(c)


def _root(n):
    while isinstance(n, (ast.Attribute, ast.Subscript)):
        n = n.value
    return n.id if isinstance(n, ast.Name) else None


def _touches_namespace(n):
    """An expression that reaches a namespace as a value: globals(), x.__dict__, sys.modules[...]."""
    for x in ast.walk(n):
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id in SPACES:
            return True
        if isinstance(x, ast.Attribute) and x.attr in ("__dict__", "__globals__", "modules"):
            return True
        if isinstance(x, ast.Name) and x.id == "__builtins__":
            return True
    return False


def python(tree, kept):
    """A reason when a name that the nodes `kept` use is given another meaning anywhere in the file."""
    bound, defined, imported = {}, set(), {}      # name -> the different things bound to it

    def bind(name, what):
        bound.setdefault(name, set()).add(what)
    first = min([n.lineno for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))], default=10 ** 9)
    for n in _outer(tree.body):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if any(ast.unparse(d).split(".")[-1] == "overload" for d in n.decorator_list):
                continue
            defined.add(n.name)
            bind(n.name, ("def", n.lineno))
        elif isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Store, ast.Del)):
            bind(n.id, ("set", n.lineno, n.col_offset))
        elif isinstance(n, ast.Import):
            for a in n.names:
                name, what = (a.asname, a.name) if a.asname else (a.name.split(".")[0],) * 2
                bind(name, ("module", what))
                imported[name] = what
        elif isinstance(n, ast.ImportFrom):
            for a in n.names:
                if a.name == "*":
                    if n.level or (n.module or "").split(".")[0] not in sys.stdlib_module_names or n.lineno > first:
                        return "the file imports every name of %s with *, which can replace a name it uses" % (
                            "." * n.level + (n.module or ""))
                    continue
                bind(a.asname or a.name, ("from", n.level, n.module, a.name))
                imported[a.asname or a.name] = n.module or "."
        elif isinstance(n, ast.ExceptHandler) and n.name:
            bind(n.name, ("set", n.lineno, n.col_offset))
        elif isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name:
            bind(n.name, ("set", n.lineno, n.col_offset))
        elif isinstance(n, ast.MatchMapping) and n.rest:
            bind(n.rest, ("set", n.lineno, n.col_offset))
    changed = {n for n, w in bound.items() if len(w) > 1}
    for f in ast.walk(tree):
        if isinstance(f, ast.Global):
            changed.update(f.names)
            for name in f.names:
                bind(name, ("global", f.lineno))
    modules = set()                     # imported names one of whose attributes the file sets
    for n in ast.walk(tree):
        spots = []
        if isinstance(n, (ast.Attribute, ast.Subscript)) and isinstance(n.ctx, (ast.Store, ast.Del)):
            if _touches_namespace(n.value):
                return "the file changes a namespace directly, so a name it uses can mean something else"
            if isinstance(n, ast.Attribute):
                spots.append((_root(n), n.attr))
            elif isinstance(n.value, ast.Attribute):        # A.table[k] = v
                spots.append((_root(n), n.value.attr))
        elif isinstance(n, ast.Call):
            f = n.func
            if isinstance(f, ast.Name) and f.id == "exec":
                return "the file calls exec, so a name it uses can mean something else"
            if isinstance(f, ast.Name) and f.id in ("setattr", "delattr") and n.args:
                if _touches_namespace(n.args[0]) or isinstance(n.args[0], ast.Call):
                    return "the file changes a namespace directly, so a name it uses can mean something else"
                spots.append((_root(n.args[0]), "__set__"))
            if isinstance(f, ast.Attribute) and f.attr in ("update", "setdefault", "pop", "clear", "popitem",
                                                           "__setitem__", "__setattr__", "__delattr__"):
                if _touches_namespace(f.value):
                    return "the file changes a namespace directly, so a name it uses can mean something else"
                if f.attr in ("__setattr__", "__delattr__") and n.args:
                    spots.append((_root(n.args[0]), "__set__"))
        for name, attr in spots:
            if name in imported:
                if imported[name].split(".")[0] == "builtins":
                    return "the file changes the module builtins"
                modules.add(name)
            elif name in defined and (attr.startswith("__") or any(
                    isinstance(c, ast.ClassDef) and c.name == name for c in tree.body)):
                changed.add(name)
    used = set()
    for k in kept:
        if getattr(k, "name", None):
            used.add(k.name)
        for x in ast.walk(k):
            if isinstance(x, ast.Name):
                used.add(x.id)
            for note in (getattr(x, "annotation", None), getattr(x, "returns", None)):
                for s in ast.walk(note) if isinstance(note, ast.AST) else ():
                    if isinstance(s, ast.Constant) and isinstance(s.value, str):
                        used.update(re.findall(r"[A-Za-z_]\w*", s.value))
        if isinstance(k, (ast.Import, ast.ImportFrom)):
            used.update(a.asname or a.name.split(".")[0] for a in k.names)
    for name in sorted(used):
        if name in bound and hasattr(builtins, name) and (name in TYPES or name not in defined):
            return "the file gives the built-in name %s a meaning of its own" % name
        if name in changed and (name in defined or name in imported):
            return "%s is defined in the file and then bound again or changed" % name
        if name in modules:
            return "the file changes an attribute of %s, which it imports" % name
    if modules and any(n in imported for n in used):
        own = {imported[n].split(".")[0] for n in modules}
        if any(imported[n].split(".")[0] in own for n in used if n in imported):
            return "the file changes a module that the function uses"
    return None


# ---------------------------------------------------------------- Rust

RUST = {p + w for p in "iu" for w in ("8", "16", "32", "64", "128", "size")} | {
    "bool", "char", "str", "f32", "f64", "Vec", "String", "Option", "Result", "Box"}
ITEMS = ("type_item", "struct_item", "enum_item", "union_item", "trait_item", "mod_item", "macro_definition")
OWN_ROOTS = ("std", "core", "alloc")


def rust(text):
    """A reason unless the built-in type names can only have their usual meaning in the whole file."""
    from . import front_ts
    data = text.encode()
    tx = lambda n: data[n.start_byte:n.end_byte].decode().replace("r#", "") if n is not None else ""
    todo, globs, mods = [(front_ts.parser("rust").parse(data).root_node, 0)], [], set()
    while todo:
        n, depth = todo.pop()
        inside = depth + (n.type == "mod_item")
        todo += [(c, inside) for c in n.children]
        name = tx(n.child_by_field_name("name")) if n.type in ITEMS else ""
        if name in RUST and n.type != "macro_definition":
            return "the file gives the built-in type name %s a meaning of its own" % name
        if n.type == "mod_item" and n.child_by_field_name("body") is not None:
            mods.add(name)
        elif n.type == "macro_definition" and re.search(r"\b(?:type|struct|enum|union|trait|mod|use|fn)\b", tx(n)):
            return "the macro %s of the file can define items" % name
        elif n.type == "type_parameter" or n.type == "constrained_type_parameter":
            words = re.findall(r"\w+", tx(n))
            if words and words[0] in RUST:
                return "a type parameter is named %s" % words[0]
        elif n.type == "use_as_clause" and tx(n.child_by_field_name("alias")) in RUST:
            return "the file gives the built-in type name %s a meaning of its own" % tx(n.child_by_field_name("alias"))
        elif n.type == "use_declaration":
            for m in re.finditer(r"\b(%s)\b(?!\s*::)(?!\s+as\b)" % "|".join(sorted(RUST)), tx(n)):
                if not re.match(r"(?:pub(?:\([^)]*\))?\s+)?use\s+(?:::)?(?:%s)\b" % "|".join(OWN_ROOTS), tx(n)):
                    return "the file imports %s from somewhere else" % m.group(1)
        elif n.type == "use_wildcard":
            globs.append((re.split(r"\W+", tx(n).lstrip(":"))[0], depth))
        elif n.type == "macro_invocation" and n.parent is not None and (
                n.parent.type in ("source_file", "declaration_list") or
                n.parent.type == "expression_statement" and n.parent.parent.type in ("source_file", "declaration_list")):
            if tx(n.child_by_field_name("macro")).split("::")[-1] != "thread_local":
                return "a macro called at the top of the file can define items"
    for root, depth in globs:
        if root not in mods and root not in OWN_ROOTS and not (root in ("super", "self") and depth):
            return "the file imports every name of %s with *, which can replace a built-in type name" % root
    return None


def rust_function(text, names):
    """A reason when a function in `names` is chosen by the compiler among several, or calls a macro the file defines."""
    from . import front_ts
    data = text.encode()
    tx = lambda n: data[n.start_byte:n.end_byte].decode()
    root, count, macros = front_ts.parser("rust").parse(data).root_node, {}, set()
    todo, attrs = [root], []
    while todo:
        n = todo.pop()
        todo += n.children
        if n.type == "macro_definition":
            macros.add(tx(n.child_by_field_name("name")))
        elif n.type == "use_declaration":
            macros.update(re.findall(r"\w+", tx(n)))
    for n in root.children:
        if n.type in ("attribute_item", "inner_attribute_item"):
            attrs.append(tx(n))
            continue
        if n.type in ("line_comment", "block_comment"):
            continue
        if n.type == "function_item":
            name = tx(n.child_by_field_name("name"))
            count[name] = count.get(name, 0) + 1
            if name in names:
                if count[name] > 1:
                    return "%s is defined more than once" % name
                odd = [a for a in attrs if not re.match(
                    r"#!?\[\s*(?:inline|must_use|allow|warn|deny|doc|cold|deprecated|rustfmt|clippy|no_mangle|test|track_caller)\b", a)]
                if odd:
                    return "%s has the attribute %s" % (name, odd[0][:60])
                for m in re.finditer(r"\b(\w+)\s*!\s*[(\[{]", tx(n)):
                    if m.group(1) in macros:
                        return "%s calls %s!, which the file defines or imports" % (name, m.group(1))
        attrs = []
    return None


# ---------------------------------------------------------------- C and C++

C_WORDS = ("char", "short", "int", "long", "signed", "unsigned", "float", "double", "void", "_Bool", "if", "else", "for",
           "while", "do", "switch", "case", "default", "break", "continue", "return", "goto", "sizeof", "struct",
           "union", "enum", "auto")
C_NAMES = ("bool", "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t", "intmax_t", "uintmax_t") + tuple(
    "%sint%d_t" % (u, w) for u in ("", "u") for w in (8, 16, 32, 64))
TRUST = "the headers that the file includes with quotes do not redefine C's own words, its integer types or a function of the file"


# macros by which a file can tell how it is compiled: the checked build would not be the one that is used
BUILD = re.compile(r"\b(__TIME__|__DATE__|__TIMESTAMP__|__COUNTER__|__FILE__|__OPTIMIZE\w*|__NO_INLINE__|__has_feature|__SANITIZE\w*|FUZZING_BUILD\w*|__AFL\w*|__clang_analyzer__|"
                   r"__KLEE\w*|__CPROVER\w*|__FRAMAC__|__ESBMC\w*)")


def _outside_classes(text):
    """The text without the bodies of classes: what is left of `operator` there is a free function."""
    out, i = [], 0
    for m in re.finditer(r"\b(?:struct|class|union)\b[^;{}()=]*\{", text):
        if m.start() < i:
            continue
        out.append(text[i:m.end()])
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
    return "".join(out) + text[i:]


def _cpp_reason(text):
    """A free operator, or a friend, is found for the values of a clause as well: with an operator== of its own for
    std::vector<int> a file decides itself whether its result is right."""
    text = re.sub(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', '""', text)
    if re.search(r"\bnamespace\s+std\b\s*(?:::\s*[\w:]+\s*)?(?:__attribute__\s*\(\(.*?\)\)\s*)?\{", text) or re.search(r"\btemplate\s*<\s*>\s*(?:struct|class)\s+std\s*::", text):
        return "the file adds to namespace std"
    if re.search(r"\boperator\b", _outside_classes(text)) or re.search(r"\bfriend\b[^;{}]*\boperator\b", text):
        return "the file defines an operator outside a class, which can change the meaning of a contract clause"
    return None


def _c_reason(text, functions, lang="c"):
    m = BUILD.search(text)
    if m:
        return "the file uses %s, so it can behave differently in another build than the one that is checked" % m.group(1)
    if lang == "cpp":
        why = _cpp_reason(text)
        if why:
            return why
    words = set(C_WORDS) | set(C_NAMES) | set(functions) | {"true", "false"}
    for m in re.finditer(r"(?m)^[ \t]*#[ \t]*(?:define|undef)[ \t]+([A-Za-z_]\w*)[ \t]*(.*)$", text):
        name, value = m.group(1), re.sub(r"/[/*].*", "", m.group(2)).strip()
        if name in words and (name, value) not in (("bool", "_Bool"), ("true", "1"), ("false", "0")):
            return "a macro changes the meaning of %s" % name
    names = "|".join(C_NAMES)
    if re.search(r"\btypedef\b[^;{}]*\b(%s)\s*(?:\[[^;]*)?;" % names, text) or re.search(r"\busing\s+(%s)\s*=" % names, text):
        return "the file gives a built-in type name a meaning of its own"
    m = re.search(r"\b(?:struct|class|enum|union)\s+(%s)\b\s*[:{;]" % names, text)
    return "the file gives the type name %s a meaning of its own" % m.group(1) if m else None


def _no_comments(text):
    keep = lambda m: m.group(0) if m.group(0)[0] in "\"'" else re.sub(r"[^\n]", " ", m.group(0))
    return re.sub(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|//[^\n]*|/\*.*?\*/', keep, text, flags=re.S)


def c(text, lang="c", path=None, functions=()):
    """(reason or None, a trusted statement or None). With the file's path its headers are read too."""
    plain = _no_comments(text).replace("\\\n", "")
    why = _c_reason(plain, functions, lang)
    if why or not re.search(r'(?m)^[ \t]*#[ \t]*include[ \t]*(?!<(?:std\w*|limits|string|math|ctype|errno|assert|inttypes)\.h>)', plain):
        return why, None
    if path and os.path.exists(path):
        try:
            r = procs.call(["clang++" if lang == "cpp" else "clang", "-E", "-dD", "-w", os.path.abspath(path)],
                               capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.TimeoutExpired):
            r = None
        if r is not None and r.returncode == 0:
            own, mine = [], True
            for line in r.stdout.split("\n"):
                m = re.match(r'# \d+ "([^"]*)"((?: \d)*)', line)
                if m:       # flag 3: a system header; <built-in> holds the compiler's own macros
                    mine = "3" not in m.group(2).split() and not m.group(1).startswith("<")
                elif mine:
                    own.append(line)
            return _c_reason("\n".join(own), functions, lang), None
    return None, TRUST


JAVA_TYPE = r"\b(?:class|interface|enum|record)\s+([A-Za-z_$][\w$]*)"
JAVA_ROOTS = (".git", "pom.xml", "build.gradle", "build.gradle.kts", "settings.gradle", ".anyproof.json")


def java(text, path):
    """Why a Java file means something else on its own than in its project: a type it names is declared by another file of
    its package, or of a package it imports whole. Alone it either does not compile or, worse, the library's type of the same
    name (Math, Record, List through java.util.*) is used silently. None when there is none."""
    if not path:
        return None
    path = os.path.realpath(path)
    plain = re.sub(r'//[^\n]*|/\*.*?\*/|"""(?:\\.|[^\\])*?"""|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', " ", text, flags=re.S)
    package = re.search(r"\bpackage\s+([\w.\s]+);", plain)
    package = re.sub(r"\s", "", package.group(1)) if package else ""
    imports = [re.sub(r"\s", "", x) for x in re.findall(r"\bimport\s+(?!static\b)([\w.\s]+(?:\.\s*\*)?)\s*;", plain)]
    fixed = {x.rsplit(".", 1)[-1] for x in imports if not x.endswith("*")}
    packages = {package} | {x[:-2] for x in imports if x.endswith(".*")}
    words = set(re.findall(r"[A-Za-z_$][\w$]*", plain)) - fixed - set(re.findall(JAVA_TYPE, plain))
    root = here = os.path.dirname(path)
    for _ in package.split(".") if package else ():
        root = os.path.dirname(root)
    up = root
    for _ in range(8):
        if any(os.path.exists(os.path.join(up, x)) for x in JAVA_ROOTS):
            root = up
            break
        if os.path.dirname(up) == up:
            break
        up = os.path.dirname(up)
    seen = 0
    for d, subs, files in os.walk(root):
        subs[:] = [x for x in subs if not x.startswith(".") and x not in ("node_modules", "target", "build", "out")]
        end = d.replace(os.sep, ".")
        if d != here and not any(p and (end == p or end.endswith("." + p)) for p in packages) and not ("" in packages and d == root):
            continue
        for f in files:
            if not f.endswith(".java") or os.path.realpath(os.path.join(d, f)) == path:
                continue
            seen += 1
            if seen > 4000:
                return "the other files of its package are too many to be looked through"
            if f[:-5] in words:
                return "%s is declared by another file of the project (%s), and alone the file would mean something else" % (f[:-5], f)
            try:
                with open(os.path.join(d, f), errors="replace") as fh:
                    other = fh.read()
            except OSError:
                return "%s could not be read" % f
            for name in re.findall(JAVA_TYPE, other):
                if name in words:
                    return "%s is declared by another file of the project (%s), and alone the file would mean something else" % (name, f)
    return None


def reason(text, lang, path=None):
    """For the tools that are given a copy of the file or read types by their names."""
    why = spelling(text, lang)
    if why:
        return why
    try:
        if lang == "rust":
            return rust(text)
        if lang == "java":
            return java(text, path)
        if lang in ("c", "cpp"):
            return c(text, lang, path)[0]
    except Exception as e:
        return "the names of the file could not be checked: %s" % type(e).__name__
    return None


def set_order(text):
    """A reason when Python code may read the order of a set, which is another one in every run when texts or objects are in
    it. For tools that run the code in one process. A set that is only asked with `in` or `len`, compared, or given to
    sorted is fine."""
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return None
    fine = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Compare):
            fine.update(id(x) for x, o in zip(n.comparators, n.ops) if isinstance(o, (ast.In, ast.NotIn)))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("len", "sorted") and len(n.args) == 1 \
                and not n.keywords:
            fine.add(id(n.args[0]))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "isinstance":
            fine.update(id(x) for a in n.args[1:] for x in ast.walk(a))
    for n in ast.walk(tree):
        if id(n) in fine and isinstance(n, ast.Call):
            fine.add(id(n.func))            # x in set(y)
    for n in ast.walk(tree):
        if id(n) not in fine and (
                isinstance(n, (ast.Set, ast.SetComp)) or isinstance(n, ast.BinOp) and any(
                    isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and x.func.attr in ("keys", "items")
                    for x in (n.left, n.right))
                or isinstance(n, ast.Name) and n.id in ("set", "frozenset", "Set", "FrozenSet", "AbstractSet", "MutableSet")):
            return "the function uses a set (line %d), whose order can be another one in every run" % getattr(n, "lineno", 0)
    return None


# `4294967295U`, `1LL`, `5u32` in a clause is the number itself: clauses speak about mathematical integers
SUFFIX = re.compile(r"(?<![\w.])(?:(0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)(?:[uU](?:ll|LL|[lL])?|(?:ll|LL|[lL])[uU]?)|(0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)[iu](?:8|16|32|64|128|size))(?![\w.])")
