"""A C function cut out of a real project, as the compiler reads it.

The file is preprocessed by the compiler with the project's own include paths and definitions, so macros, headers and
#if are what the compiler sees and are not guessed. From that text come the function, the functions it calls, and the
constant tables it reads. A type name, an enumeration constant and a sizeof are replaced by what the compiler answers
when it is asked for them.

Whether all this kept the meaning is then not argued but checked: the project's file and the cut text are both compiled,
and the compiler's intermediate code of every function kept, and of every constant it reads, must be the same.
"""
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import tempfile

from . import front_ts, procs

KINDS = ["_Bool", "char", "signed char", "unsigned char", "short", "unsigned short", "int", "unsigned int", "long",
         "unsigned long", "long long", "unsigned long long"]
PLAIN = {"char": "signed char"}
# what a file could use to notice that it is being looked at: the function must read the same with and without
WATCHED = [
    ["-O2"], ["-fsanitize=address,undefined"],
    ["-D%s=1" % w for w in ("__SANITIZE_ADDRESS__", "__SANITIZE_THREAD__", "FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION",
                            "__AFL_COMPILER", "__clang_analyzer__", "__KLEE__", "__CPROVER__", "__CPROVER", "__FRAMAC__", "__ESBMC__",
                            "__ESBMC", "CBMC", "KLEE", "__COVERITY__", "__CHECKER__")],
    ['-D__FILE__="elsewhere"', '-D__DATE__="a day"', '-D__TIME__="an hour"', '-D__TIMESTAMP__="then"', "-D__COUNTER__=7717"]]
OTHER = re.compile(r"-m(?:32|16|x32|abi=\S+)|-funsigned-char|-fshort-enums|-fpack-struct\S*|-fshort-wchar|-target|--target\S*|-triple|-Ofast|-ffast-math|-funsafe-math\S*|-ffinite-math\S*|-fassociative-math|-freciprocal-math|-fno-signed-zeros|-fsingle-precision-constant")
NAMED = re.compile(r"(?:u?int(?:8|16|32|64|max|ptr)|s?size|ptrdiff|char(?:8|16|32)|w?char)_t")    # read as keywords by the parser
PAIR = ("-I", "-isystem", "-iquote", "-idirafter", "-include", "-D", "-U")


def refuse(why):
    from .universal import Refused
    raise Refused(why)


def ancestors(path):
    """The folders above the file, up to the root of its project."""
    out, d = [], os.path.dirname(os.path.abspath(path))
    while len(out) < 7:
        out.append(d)
        if os.path.exists(os.path.join(d, ".git")) or os.path.exists(os.path.join(d, "compile_commands.json")) or os.path.dirname(d) == d:
            break
        d = os.path.dirname(d)
    return out


def flags(path):
    """(the flags that decide what the compiler reads, where they come from)"""
    dirs = ancestors(path)
    for d in dirs:
        for file in (os.path.join(d, "compile_commands.json"), os.path.join(d, "build", "compile_commands.json")):
            try:
                with open(file, encoding="utf-8") as fh:
                    rows = json.load(fh)
            except (OSError, ValueError):
                continue
            for row in rows if isinstance(rows, list) else []:
                base = row.get("directory", d)
                if os.path.realpath(os.path.join(base, row.get("file", ""))) != os.path.realpath(path):
                    continue
                words = row.get("arguments") or shlex.split(row.get("command", ""))
                out, k = [], 1
                while k < len(words):
                    w = words[k]
                    if OTHER.match(w):
                        refuse("the project compiles this file with %s, which changes what its types or numbers mean" % w)
                    flag = next((p for p in PAIR if w.startswith(p)), None)
                    if flag:
                        value = w[len(flag):]
                        if not value and k + 1 < len(words):
                            k += 1
                            value = words[k]
                        if flag.startswith("-I") or flag.startswith("-i") and flag != "-include" or (
                                flag == "-include" and os.path.exists(os.path.join(base, value))):
                            value = os.path.join(base, value)
                        out += [flag, value]
                    elif w.startswith("-std="):
                        out.append(w)
                    k += 1
                return out, "compile_commands.json"
    out = []
    for d in dirs:
        for x in (d, os.path.join(d, "include")):
            if os.path.isdir(x):
                out += ["-I", x]
    return out, "no build description found: the folders above the file are searched for headers"


def switched(path, func):
    """Why a tool that reads the file without the project's switches reads another function than the project compiles, or None."""
    from . import cbmc_project
    from .universal import Refused
    try:
        given, where = flags(path)
    except Refused as e:
        return str(e)
    if where != "compile_commands.json" or not given:
        return None
    cc = shutil.which("clang") or shutil.which("cc") or "gcc"
    theirs, plain = (cbmc_project.compiled([cc, "-E", "-w"] + x + [path]) for x in (given, []))
    if theirs is None or plain is None:
        return "the file could not be compared with what the project compiles"
    if theirs == plain or path.endswith(".c") and cbmc_project.used(theirs, func) and cbmc_project.used(theirs, func) == cbmc_project.used(plain, func):
        return None
    return "the project's own switches make other code of this file"


def run(args):
    try:
        return procs.call(["clang", "-w"] + args, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        refuse("the compiler did not finish on the project's file")


def preprocess(path, given):
    """(the file's own lines at their own numbers, everything from its headers)"""
    r = run(["-E"] + given + [path])
    if r.returncode != 0:
        first = next((x for x in r.stderr.split("\n") if "error" in x), "")
        refuse("the project's file does not compile here: %s" % first.split("error:")[-1].strip()[:140])
    mine, other, where, at = {}, [], None, 0
    real = os.path.realpath(path)
    names = {}
    for line in r.stdout.split("\n"):
        m = re.match(r'# (\d+) "((?:[^"\\]|\\.)*)"', line)
        if m:
            name = m.group(2)
            if name not in names:
                names[name] = os.path.realpath(name) == real
            where, at = names[name], int(m.group(1))
            continue
        if where:
            mine[at] = (mine.get(at, "") + " " + line).strip(" ") if at in mine else line
        else:
            other.append(line)
        at += 1
    return "\n".join(mine.get(k, "") for k in range(1, max(mine, default=0) + 1)), "\n".join(other)


def inputs(path):
    """The flags and everything the compiler reads with them, for the key of a stored result."""
    from .universal import Refused
    try:
        given, _ = flags(path)
        r = run(["-E", "-dD"] + given + [path])
        return [given, hashlib.sha256((r.stdout + r.stderr).encode()).hexdigest()]
    except Refused as e:
        return [str(e)]


def tx(n):
    return n.text.decode("utf-8", "replace")


def walk(n):
    todo = [n]
    while todo:
        x = todo.pop()
        yield x
        todo += reversed(x.children)


def broken(n):
    return any(x.type == "ERROR" or x.is_missing for x in walk(n))


def declared(n):
    """The name that a declarator gives a value or function, and whether it is a function."""
    function = False
    while n is not None and n.type not in ("identifier", "type_identifier", "field_identifier"):
        function = function or n.type == "function_declarator"
        n = n.child_by_field_name("declarator") or next((c for c in n.named_children if c.type.endswith("declarator") or c.type == "identifier"), None)
    return (tx(n) if n is not None else None), function


class Items:
    """What a preprocessed text defines."""

    def __init__(self, text):
        self.functions, self.tables, self.enumerators, self.twice = {}, {}, set(), set()
        self.structs, self.typedefs, self.ids = {}, {}, set()
        self.root = front_ts.parser("c").parse(text.encode()).root_node
        todo = [self.root]
        while todo:
            n = todo.pop()
            if n.type == "function_definition":
                name = declared(n.child_by_field_name("declarator"))[0]
                if name in self.functions:
                    self.twice.add(name)
                self.functions[name] = n
                continue
            if n.type == "declaration":
                for d in n.children_by_field_name("declarator"):
                    name, function = declared(d)
                    if name and not function and d.type == "init_declarator":
                        self.tables[name] = n
            if n.type == "struct_specifier" and n.child_by_field_name("body") is not None:
                self.ids.add(n.child_by_field_name("body").id)
                if n.child_by_field_name("name") is not None:
                    self.structs[tx(n.child_by_field_name("name"))] = n.child_by_field_name("body")
            if n.type == "type_definition":
                for d in n.children_by_field_name("declarator"):
                    name = next((tx(x) for x in walk(d) if x.type == "type_identifier"), None)
                    if name:
                        self.typedefs[name] = (n.child_by_field_name("type"), d)
            if n.type == "enumerator":
                self.enumerators.add(tx(n.child_by_field_name("name")))
            todo += reversed(n.children)


def functions(path):
    """[{"name", "line"}] of the functions of a file that cannot be read as it is written."""
    mine, _ = preprocess(path, flags(path)[0])
    found = Items(mine)
    return sorted(({"name": k, "line": n.start_point[0] + 1} for k, n in found.functions.items() if k), key=lambda f: f["line"])


def locals_of(n):
    return {declared(d)[0] for x in walk(n) if x.type in ("declaration", "parameter_declaration")
            for d in x.children_by_field_name("declarator")}


def is_type(x):
    return x.type == "type_identifier" or x.type == "primitive_type" and NAMED.fullmatch(tx(x)) is not None


def reached(name, mine, other):
    """The functions and tables that the function needs, by the names in its text."""
    todo, found, tables = [name], {}, {}
    while todo:
        f = todo.pop()
        if f in found:
            continue
        home = mine if f in mine.functions else other
        if f in mine.twice or f in other.twice or (f in mine.functions and f in other.functions):
            refuse("%s is defined more than once" % f)
        n = home.functions[f]
        if broken(n):
            refuse("%s holds code that is not understood after preprocessing" % f)
        found[f] = (n, home is mine)
        own = locals_of(n)
        for x in walk(n):
            if x.type != "identifier":
                continue
            w = tx(x)
            if w in own:
                continue            # were it used for the other thing as well, the compiled code would differ
            if w in mine.functions or w in other.functions:
                todo.append(w)
            elif w in mine.tables or w in other.tables:
                t = mine.tables.get(w) or other.tables.get(w)
                if len(t.children_by_field_name("declarator")) != 1 or broken(t):
                    refuse("the variable %s is declared in a form that is not understood" % w)
                tables[w] = (t, w in mine.tables)
    return found, tables


def ask(path, given, types, values):
    """What the compiler says: {type name: its plain type or None}, {constant expression: (value, type) or None}."""
    rows = [("t", t, "(%s)0" % t) for t in sorted(types)] + [("v", v, "(%s)" % v) for v in sorted(values)]
    generic = ", ".join("%s: %d" % (k, i + 1) for i, k in enumerate(KINDS))
    dead = set()
    with tempfile.TemporaryDirectory(prefix="anyproof-") as work:
        probe = os.path.join(work, "probe.c")
        for _ in range(3):
            lines = ['#include "%s"' % os.path.abspath(path)]
            for k, (kind, _, e) in enumerate(rows):
                lines.append("" if (k, 0) in dead else "const int ap_probe_k%d = _Generic(%s, %s, default: 0);" % (k, e, generic))
                lines.append("" if (k, 1) in dead or kind == "t" else "const unsigned long long ap_probe_v%d = (unsigned long long)%s;" % (k, e))
            with open(probe, "w", encoding="utf-8") as fh:
                fh.write("\n".join(lines) + "\n")
            r = run(["-S", "-emit-llvm", "-O0", "-ferror-limit=0", "-o", probe + ".ll"] + given + [probe])
            if r.returncode == 0:
                break
            wrong = {int(m.group(1)) for m in re.finditer(r"probe\.c:(\d+):\d+: error", r.stderr)} - {1}
            if not wrong:
                refuse("the project's file does not compile here")
            dead |= {((w - 2) // 2, (w - 2) % 2) for w in wrong}
        else:
            refuse("the compiler could not be asked about the types of the file")
        with open(probe + ".ll", encoding="utf-8") as fh:
            got = {m.group(1): int(m.group(2)) for m in re.finditer(r"(?m)^@ap_probe_(\w+) = [^\n]*?constant i\d+ (-?\d+)", fh.read())}
    known_t, known_v = {}, {}
    for k, (kind, name, _) in enumerate(rows):
        at = got.get("k%d" % k, 0)
        sort = KINDS[at - 1] if at else None
        if kind == "t":
            known_t[name] = PLAIN.get(sort, sort)
        else:
            v = got.get("v%d" % k)
            known_v[name] = (v, sort) if sort and v is not None else None
    return known_t, known_v


def written(value, sort):
    """A constant of the compiler in C's own words, with its type."""
    wide = "long" in sort
    if sort.startswith("unsigned") and sort not in ("unsigned char", "unsigned short"):
        return "%dU%s" % (value % (1 << (64 if wide else 32)), "L" if wide else "")
    if value >= 1 << 63:
        value -= 1 << 64
    half = 1 << (63 if wide else 31)
    text = "%d%s" % (abs(value), "L" if wide else "")
    if value == -half:
        return "(-%d%s - 1)" % (half - 1, "L" if wide else "")
    return "(-%s)" % text if value < 0 else text


def needs(nodes, structs=()):
    """(type names, constant expressions) that the compiler is asked about."""
    types, values = set(), set()
    for n in nodes:
        skip, own = set(), locals_of(n)
        for x in walk(n):
            if x.id in skip:
                skip |= {c.id for c in x.children}
                continue
            if x.type == "sizeof_expression":
                if any(c.type == "identifier" and tx(c) in own for c in walk(x)):
                    refuse("a sizeof of a local")
                values.add(tx(x))
                skip |= {c.id for c in x.children}
            elif is_type(x) and tx(x) not in structs:
                types.add(tx(x))
            elif x.type == "enum_specifier":
                if x.child_by_field_name("body") is not None:
                    refuse("a type is defined inside the function")
                types.add(" ".join(tx(x).split()))
                skip |= {c.id for c in x.children}
            elif " ".join(tx(x).split()) in structs:
                skip |= {c.id for c in x.children}
            elif x.type in ("struct_specifier", "union_specifier"):
                refuse("it uses the type %s, which is outside this version" % " ".join(tx(x).split())[:60])
    return types, values


DROP = ("attribute_specifier", "attribute_declaration", "ms_declspec_modifier")
WORDS = {"__inline": "inline", "__inline__": "inline", "__const": "const", "__const__": "const", "__signed__": "signed",
         "__signed": "signed", "__restrict": "", "__restrict__": "", "restrict": "", "__extension__": "", "__volatile__": "volatile",
         "auto": "", "register": "", "extern": ""}


def rewritten(n, types, values, enumerators):
    """The text of a definition with the compiler's answers in place of the names."""
    enumerators = enumerators - locals_of(n)
    data, start, edits, skip = n.text, n.start_byte, [], set()
    for x in walk(n):
        if x.id in skip:
            skip |= {c.id for c in x.children}
            continue
        new = None
        if x.type in DROP:
            new = ""
        elif x.type == "sizeof_expression":
            new = values.get(tx(x))
            if new is None:
                refuse("the value of %s could not be asked of the compiler" % tx(x)[:60])
            new = written(*new)
        elif is_type(x) or x.type in ("enum_specifier", "struct_specifier"):
            name = " ".join(tx(x).split())
            new = types.get(name)
            if new is None:
                refuse("it uses the type %s, which is outside this version" % name[:60])
        elif x.type == "identifier" and tx(x) in enumerators:
            new = values.get(tx(x))
            if new is None:
                refuse("the value of %s could not be asked of the compiler" % tx(x)[:60])
            new = written(*new)
        elif x.type == "primitive_type" and tx(x) == "char" and not (
                x.parent.type == "sized_type_specifier"):
            new = PLAIN["char"]
        elif not x.children and tx(x) in WORDS:
            new = WORDS[tx(x)]
        if new is not None:
            edits.append((x.start_byte - start, x.end_byte - start, new))
            skip |= {c.id for c in x.children}
    for a, b, new in sorted(edits, reverse=True):
        # the lines of what is replaced stay, so that everything after it keeps its number
        data = data[:a] + (new + "\n" * data[a:b].count(b"\n")).encode() + data[b:]
    return data.decode("utf-8", "replace")


def code(args, names, strip=""):
    """{function: its intermediate code} and the constants it reads, without what only names or describes."""
    with tempfile.TemporaryDirectory(prefix="anyproof-") as work:
        out = os.path.join(work, "out.ll")
        r = run(["-S", "-emit-llvm", "-O0", "-femit-all-decls", "-fno-discard-value-names", "-o", out] + args)
        if r.returncode != 0:
            first = next((x for x in r.stderr.split("\n") if "error" in x), "")
            refuse("the function does not compile alone: %s" % first.split("error:")[-1].strip()[:140])
        with open(out, encoding="utf-8") as fh:
            text = fh.read()
    held = {m.group(1): m.group(2) for m in re.finditer(r"(?m)^@([\w.$]+) = ([^\n]*)", text)}
    found = {}
    for m in re.finditer(r"(?ms)^define ([^\n]*?)@([\w.$]+)(\([^\n]*)\n(.*?)^}", text):
        if m.group(2) not in names:
            continue
        # a copy that stands beside the original in one file is compared under the original's name
        body = "%s@%s%s\n%s" % (m.group(1), m.group(2), m.group(3), m.group(4))
        body = re.sub(r"(?m)^(\S+:)\s*;.*$", r"\1", body)
        body = re.sub(r"\s#\d+\b|, !\w[\w.]* !\d+|\bdso_local\s|\blocal_unnamed_addr\s|\bnoundef\s", " ", body)
        used = sorted(set(re.findall(r"@([\w.$]+)", body)) & set(held))
        for g in used:
            body += "\n@%s = %s" % (g, re.sub(r"\bdso_local\s", "", held[g]))
        found[m.group(2)] = re.sub(r"[ \t]+", " ", re.sub(r"@(\w+)%s\b" % re.escape(strip), r"@\1", body) if strip else body)
    return found


def cut(text, name, line, path):
    if not path or not os.path.exists(path):
        refuse("the file is not on disk, so its headers cannot be read")
    given, source = flags(path)
    mine_text, other_text = preprocess(path, given)
    mine, other = Items(mine_text), Items(other_text)
    if name not in mine.functions:
        refuse("the function is not compiled in this build of the project")
    found, tables = reached(name, mine, other)
    if tables:
        for t, (n, _) in tables.items():
            marks = [tx(c) for c in n.children if c.type == "type_qualifier"]
            if "const" not in marks:
                refuse("%s is a variable of the file, so a proof would speak about one situation only" % t)
    nodes = [n for n, _ in list(found.values()) + list(tables.values())]
    enumerators = mine.enumerators | other.enumerators
    from . import slice_c_structs
    structs = slice_c_structs.Structs(found, name, [mine, other])
    kinds = structs.types()
    types, values = needs(nodes, kinds)
    for t in structs.asked.values():
        types |= needs([t])[0]
    values |= {tx(x) for n in nodes for x in walk(n) if x.type == "identifier"} & enumerators
    types, values = ask(path, given, types, values) if types or values else ({}, {})

    def plain(t):
        text = " ".join(rewritten(t, types, values, enumerators).split())
        if not re.fullmatch(r"(?:const |signed |unsigned |char|short|int|long|_Bool| )+", text):
            refuse("a member of a struct has a type outside this version")
        return re.sub(r"\bconst\b", "", text).strip()
    target, _ = found[name]
    parts = [(n, True, k) for k, (n, _) in tables.items()] + [(n, False, k) for k, (n, _) in found.items() if k != name]

    def assembled(types, middle):
        """The cut text: everything that is used on the lines above the function, and the function as `middle` makes it."""
        # a function calls another one that is only defined further down through its declaration
        before, heads = [], []
        for n, table, _ in parts:
            body = " ".join(rewritten(n, types, values, enumerators).split("\n"))
            before.append(body)
            if not table:
                heads.append(body[:body.index("{")].strip() + ";")
        whole = middle(rewritten(target, types, values, enumerators))
        row = target.start_point[0]
        above = (structs.definitions(plain) if types is not shaped else []) + [b for b, (_, table, _) in zip(before, parts) if table] + heads + [
            b for b, (_, table, _) in zip(before, parts) if not table]
        if row == 0 and above:
            refuse("the function stands on the first line of its file")
        return (" ".join(above) + "\n" * row if row else "") + whole + "\n"

    # the same function under the switches by which a file can notice a checker
    for extra in WATCHED:
        seen = Items(preprocess(path, given + extra)[0])
        for f, (n, own) in found.items():
            if own and (f not in seen.functions or seen.functions[f].text.split() != n.text.split()):
                refuse("%s reads differently when the compiler is given %s, so another build can behave differently" % (
                    f, extra[0].split("=")[0] if len(extra) == 1 else "the marks of a checker, a place or a time"))
    shaped = dict(types)
    if kinds:
        # beside the original, where the structs are the project's own: the functions under a second name
        shaped.update({k: k for k in kinds})
        beside = assembled(shaped, lambda t: t)
        mark = "_ap_cut"
        for f in found:
            beside = re.sub(r"(?<![\w.>])%s(?=\s*\()" % re.escape(f), f + mark, beside)
        with tempfile.TemporaryDirectory(prefix="anyproof-") as work:
            file = os.path.join(work, "both.c")
            with open(file, "w", encoding="utf-8") as fh:
                fh.write('#include "%s"\n%s\n%s' % (os.path.abspath(path), structs.asserted(plain), beside if not tables else refuse("a constant table beside a struct")))
            both = code(given + [file], set(found) | {f + mark for f in found}, mark)
        real, new = both, {f: both.get(f + mark) for f in found}
        shapes = dict(types, **kinds)
        extra_notes = []

        def middle(t):
            t, shown_, more = structs.flat(t, plain)
            names_.update(shown_)
            extra_notes.extend(more)
            return t
        names_ = {}
        made = assembled(shapes, middle)
    else:
        names_, extra_notes = {}, []
        made = assembled(types, lambda t: t)
        with tempfile.TemporaryDirectory(prefix="anyproof-") as work:
            file = os.path.join(work, "cut.c")
            with open(file, "w", encoding="utf-8") as fh:
                fh.write(made)
            std = [x for x in given if x.startswith("-std=")]
            real, new = code(given + [os.path.abspath(path)], set(found)), code(std + [file], set(found))
    for f in found:
        if f not in real or real.get(f) != new.get(f):
            refuse("%s compiles to other code alone than in its file" % f)
    shown = " ".join(x for x in given if x.startswith("-std=")) or "the compiler's default language version"
    defined = [given[k + 1] for k in range(len(given) - 1) if given[k] in ("-D", "-U")]
    note = ("the function as this machine's compiler reads it in its project (%s; %s%s): a build with other settings can select "
            "other code" % (source, shown, "; with " + ", ".join(defined) if defined else ""))
    notes = [note]
    if any(tx(x) == "char" and x.type == "primitive_type" for n in nodes for x in walk(n)) or "char" in [types.get(t) for t in types]:
        notes.append("plain char is signed, as on this machine")
    return {"text": made, "notes": notes + extra_notes, "names": names_, "provided": extra_notes,
            "changed": {k for k, v in names_.items() if re.split(r"->|\.", v)[-1] in structs.written}}
