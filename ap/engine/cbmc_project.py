"""CBMC on a function where it stands in its project: the file is compiled as the project does, CBMC's own goto-harness
builds the inputs (objects behind pointers, linked structures, strings, arrays), and code of other files is linked in.

What is stated here is bounded and says its bounds. A run in which any called function had no code is never a pass."""
import ast
import json
import os
import re
import shutil
import subprocess
import tempfile
import unicodedata

from . import backends, procs, slice_c

UNWIND, DEPTH, ARRAY = 5, 3, 5
SMALL = 2, 1        # rounds and depth of a second try, after the first ran out of time
SECONDS = 25
# The standard checks of CBMC 6 stay on: only they report a called function that has no code, and
# --no-unwinding-assertions would silence that report as well.
CHECKS = ["--signed-overflow-check", "--div-by-zero-check", "--bounds-check", "--pointer-check", "--undefined-shift-check",
          "--no-malloc-may-fail", "--object-bits", "12"]
SCALAR = re.compile(r"^(const |volatile |unsigned |signed |short |long |int |char |_Bool |__int128 |"
                    r"u?int(8|16|32|64|ptr|max)_t |s?size_t |ptrdiff_t |bool )+$")
SKIP = ("test", "tests", "example", "examples", "fuzz", "fuzzing", "contrib", "bench", ".git", "build")

PRELUDE = """
#define AP_INT(x) _Static_assert(_Generic((x), _Bool: 1, char: 1, signed char: 1, unsigned char: 1, short: 1, \\
    unsigned short: 1, int: 1, unsigned: 1, long: 1, unsigned long: 1, long long: 1, unsigned long long: 1, default: 0), \\
    "a clause compares something that is not an integer");
#define AP_NUMBER(x) _Static_assert(_Generic((x), _Bool: 1, char: 1, signed char: 1, unsigned char: 1, short: 1, \\
    unsigned short: 1, int: 1, unsigned: 1, long: 1, unsigned long: 1, long long: 1, unsigned long long: 1, float: 1, double: 1, \\
    default: 0), "a parameter taken for a number is something else")
static __int128 ap_floordiv(__int128 a, __int128 b) { __int128 q = a / b; return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }
static __int128 ap_tdiv(__int128 a, __int128 b) { return a / b; }
static __int128 ap_rem(__int128 a, __int128 b) { return a % b; }
static __int128 ap_floormod(__int128 a, __int128 b) { __int128 r = a % b; return (r != 0 && ((r < 0) != (b < 0))) ? r + b : r; }
"""


class No(Exception):
    """The function or its contract is outside what this route can state."""


class Clause:
    """A clause as C over 128-bit integers, so that it means what it means over whole numbers. Every name and member
    in it must have an integer type, which the compiler asserts."""
    OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}
    REL = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}

    def __init__(self, names, post):
        self.names, self.post, self.asserts, self.before = set(names), post, [], []

    def text(self, clause):
        from .spec import _split_implies
        from .universal import c_ops
        parts = _split_implies(clause)
        if parts and len(parts) == 2 and parts[1] is not None and "==>" in clause:
            return "(!%s || %s)" % (self.text(parts[0]), self.text(parts[1]))
        try:
            tree = ast.parse(c_ops(clause).replace("->", ".AP_TO.").strip(), mode="eval").body
        except (SyntaxError, ValueError):
            raise No("the clause cannot be read: %s" % clause)
        return self.truth(tree)

    def place(self, n):
        """A C place: a name, or members of one."""
        if isinstance(n, ast.Name):
            if n.id == "result" and self.post and "result" not in self.names:
                return "ap_result"
            if n.id in self.names:
                return n.id
            raise No("%s is not a parameter" % n.id)
        if isinstance(n, ast.Attribute):
            if isinstance(n.value, ast.Attribute) and n.value.attr == "AP_TO":
                return "%s->%s" % (self.place(n.value.value), n.attr)
            if n.attr != "AP_TO":
                return "%s.%s" % (self.place(n.value), n.attr)
        raise No("a form outside this version")

    def pointer(self, a, b):
        null = lambda x: isinstance(x, ast.Name) and x.id == "NULL" or isinstance(x, ast.Constant) and x.value is None
        return self.place(a) if null(b) else self.place(b) if null(a) else None

    def truth(self, n):
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(self.truth(v) for v in n.values)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return "(!%s)" % self.truth(n.operand)
        if isinstance(n, ast.Constant) and isinstance(n.value, bool):
            return "1" if n.value else "0"
        if isinstance(n, ast.Compare):
            out, left = [], n.left
            for op, right in zip(n.ops, n.comparators):
                if type(op) not in self.REL:
                    raise No("a comparison outside this version")
                p = self.pointer(left, right)
                if p:
                    if not isinstance(op, (ast.Eq, ast.NotEq)):
                        raise No("an order between pointers")
                    out.append("(%s %s (void *)0)" % (p, self.REL[type(op)]))
                else:
                    out.append("(%s %s %s)" % (self.number(left), self.REL[type(op)], self.number(right)))
                left = right
            return "(%s)" % " && ".join(out)
        raise No("a form outside this version")

    def number(self, n):
        if isinstance(n, ast.Constant) and type(n.value) is int and n.value < 1 << 64:
            return "((__int128)%d%s)" % (n.value, "ULL" if n.value >> 31 else "")
        if isinstance(n, (ast.Name, ast.Attribute)):
            p = self.place(n)
            self.asserts.append("AP_INT(%s)" % p)
            return "((__int128)(%s))" % p
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return "(-%s)" % self.number(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = self.number(n.left), self.number(n.right)
            if type(n.op) in self.OPS:
                return "(%s %s %s)" % (a, self.OPS[type(n.op)], b)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return "ap_floor%s(%s, %s)" % ("div" if isinstance(n.op, ast.FloorDiv) else "mod", a, b)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("tdiv", "rem") and len(n.args) == 2:
            return "ap_%s(%s, %s)" % ((n.func.id,) + tuple(self.number(x) for x in n.args))
        if isinstance(n, ast.IfExp):
            return "(%s ? %s : %s)" % (self.truth(n.test), self.number(n.body), self.number(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1 and self.post:
            inner = Clause(self.names, False)
            text = inner.number(n.args[0])
            self.before.append("%s __int128 ap_old%d_%d = %s;" % (" ".join(inner.asserts), self.post, len(self.before), text))
            return "ap_old%d_%d" % (self.post, len(self.before) - 1)
        raise No("a form outside this version")


def length_of(spec, name):
    """(parameter, relation) that a requires clause gives for the length of an array parameter."""
    for c in spec.get("requires", []):
        for part in re.split(r"&&|\band\b", unicodedata.normalize("NFKC", c)):      # a parameter called `in`, see universal.names
            m = re.fullmatch(r"\s*\(?\s*len\((\w+)\)\s*(==|>=)\s*(\w+)\s*\)?\s*", part)
            n = re.fullmatch(r"\s*\(?\s*(\w+)\s*(==|<=)\s*len\((\w+)\)\s*\)?\s*", part)
            if n:
                a, rel, b = n[3], ">=" if n[2] == "<=" else "==", n[1]
            elif m:
                a, rel, b = m.groups()
            else:
                continue
            if a == name:
                return b, rel
    return None


def signature(path, func, given):
    mine, others = slice_c.preprocess(path, given)
    items = slice_c.Items(mine)
    if isinstance(others, str):         # the types that headers name
        for name, how in slice_c.Items(others).typedefs.items():
            items.typedefs.setdefault(name, how)
    node = items.functions.get(func)
    if node is None or func in items.twice:
        raise No("the function was not found once in the compiled file")
    d = node.child_by_field_name("declarator")
    returns_pointer = False
    while d is not None and d.type != "function_declarator":
        returns_pointer = returns_pointer or d.type == "pointer_declarator"
        d = d.child_by_field_name("declarator")
    params, names, pointers, plain = [], [], {}, True
    for p in d.child_by_field_name("parameters").named_children if d is not None else []:
        if p.type == "variadic_parameter":
            raise No("a function with a variable number of arguments")
        if p.type != "parameter_declaration":
            continue
        dd = p.child_by_field_name("declarator")
        if dd is None:
            if slice_c.tx(p).strip() == "void":
                continue
            raise No("a parameter without a name")
        name = slice_c.declared(dd)[0]
        params.append(slice_c.tx(p))
        names.append(name)
        kind = " ".join(slice_c.tx(c) for c in p.children if c.end_byte <= dd.start_byte)
        seen = 0
        while kind.split()[-1:] and kind.split()[-1] in items.typedefs and seen < 9:
            base, how = items.typedefs[kind.split()[-1]]
            if how.type != "type_identifier":
                break
            kind, seen = " ".join(kind.split()[:-1] + [slice_c.tx(base)]), seen + 1
        plain = plain and dd.type == "identifier" and bool(SCALAR.match(kind + " ") or kind in ("float", "double"))
        if dd.type in ("pointer_declarator", "array_declarator") and dd.child_by_field_name("declarator").type == "identifier":
            pointers[name] = kind if SCALAR.match(kind + " ") else None
    kind = slice_c.tx(node.child_by_field_name("type"))
    return params, names, pointers, kind == "void" and not returns_pointer, plain


def unsaid(sig, spec, failures):
    """requires clauses for arrays that are read outside and whose length the contract leaves open: as long as the number
    after them says. A guess for the reader, who knows the callers; it is never assumed."""
    _, names, pointers, _, _ = sig
    out = []
    for n, kind in pointers.items():
        if kind and length_of(spec, n) is None and any(re.search(r"outside object bounds in .*(?<!\w)%s\[" % re.escape(n), f["what"]) for f in failures):
            after = names[names.index(n) + 1:][:1]
            if after and after[0] not in pointers:
                out.append("len(%s) >= %s" % (n, after[0]))
    return out


def wrapper(func, sig, spec):
    params, names, pointers, void, plain = sig
    if any(n in ("ap_result",) or n.startswith("ap_") for n in names):
        raise No("a parameter with a reserved name")
    if spec.get("raises") or spec.get("unparsed"):
        raise No("not a plain requires/ensures contract")
    lengths = {n: length_of(spec, n) for n, kind in pointers.items() if kind}
    if any(b[0] not in names and not b[0].isdigit() for b in lengths.values() if b):
        raise No("a length that is not a parameter or a number")
    arrays, assumed, given = [], [], list(params)
    for n, kind in pointers.items():
        if not kind:
            continue            # objects behind it are made by goto-harness
        given[names.index(n)] = None
        base = re.sub(r"\b(const|volatile)\b", "", kind).strip()
        size = "ap_size_%s" % n
        arrays += ["__CPROVER_size_t %s; __CPROVER_assume(%s <= %d);" % (size, size, ARRAY),
                   "%s *%s = (%s *)__CPROVER_allocate(%s * sizeof(%s), 0);" % (base, n, base, size, base)]
        if lengths.get(n):
            other, rel = lengths[n]
            pre_size = "__CPROVER_assume((__int128)%s %s (__int128)%s);" % (size, rel, other)
            arrays.append(pre_size)
            assumed.append("%s is not null and has %s %s elements, at most %d" % (n, "at least" if rel == ">=" else "exactly", other, ARRAY))
        elif base == "char":
            arrays.append("__CPROVER_assume(%s >= 1); %s[%s - 1] = 0;" % (size, n, size))
            assumed.append("%s is a terminated string of at most %d characters" % (n, ARRAY - 1))
        else:
            arrays.append("__CPROVER_assume(%s >= 1);" % size)
            assumed.append("%s has 1 to %d elements" % (n, ARRAY))
    if plain:           # taken for numbers by the names of their types: the compiler confirms it
        arrays += ["AP_NUMBER(%s);" % n for n in names]
    given = [g for g in given if g]
    pre, post = [], []
    for c in spec.get("requires", []):
        if "len(" in c:
            rest = [x for x in re.split(r"&&|\band\b", c) if "len(" not in x and x.strip()]
            if "||" in c or " or " in c or "==>" in c or c.count("len(") != sum(
                    1 for x in re.split(r"&&|\band\b", c) if re.search(r"len\((\w+)\)", x) and lengths.get(
                        unicodedata.normalize("NFKC", re.search(r"len\((\w+)\)", x)[1]))):
                raise No("a length in a form outside this version")
            parts = rest
        else:
            parts = [c]
        for x in parts:
            q = Clause(names, 0)
            t = q.text(x)
            pre += q.asserts + ["__CPROVER_assume(%s);" % t]
    late = []
    for k, c in enumerate(spec.get("ensures", [])):
        if void and re.search(r"\bresult\b", c):
            raise No("a result of a function that returns nothing")
        q = Clause(names, k + 1)
        t = q.text(c)
        post += q.before
        late += q.asserts + ['__CPROVER_assert(%s, "anyproof ensures %d");' % (t, k)]
    call = "%s(%s)" % (func, ", ".join(names))
    # parameters in a clause mean their value at the call; the function has its own copies
    rows = ["void ap_entry(%s) {" % (", ".join(given) or "void")] + arrays + pre + post + [
        call + ";" if void else "__typeof__(%s) ap_result = %s;" % (call, call)] + late + [
        '__CPROVER_assert(0, "anyproof reachable");', "}"]
    return "\n".join(rows) + "\n", assumed


def defining(names, path, root):
    """Files of the project that define any of these functions."""
    found, seen = [], 0
    for base, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d.lower() not in SKIP and not d.startswith("."))
        for f in sorted(files):
            full = os.path.join(base, f)
            if not f.endswith(".c") or os.path.realpath(full) == os.path.realpath(path):
                continue
            seen += 1
            if seen > 400:
                return found
            try:
                with open(full, encoding="utf-8", errors="replace") as fh:
                    text = fh.read(1 << 21)
            except OSError:
                continue
            if any(re.search(r"^(?!\s|#|\})[^;{}()=]*\b%s\s*\([^;{}]*\)\s*\{" % re.escape(n), text, re.M) for n in names):
                found.append(full)
    return found


STRING = r'"(?:\\.|[^"\\\n])*"'
FAILED_ASSERT = re.compile(r'\b(__assert\w*)\s*\((?:%s|[^"()]|\((?:%s|[^"()])*\))*\)' % (STRING, STRING))
WORD = re.compile(r"[A-Za-z_]\w*")
TOKEN = re.compile(r"%s|'(?:\\.|[^'\\\n])*'|\w+|\S" % STRING)


def compiled(args):
    """What the compiler reads after its preprocessor, without the system's headers. None when it stops with an error."""
    try:
        r = procs.call(args, capture_output=True, text=True, errors="replace", timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if r.returncode:
        return None
    out, own, system = [], True, {}
    for line in r.stdout.split("\n"):
        m = re.match(r'#(?:line)? \d+ "((?:[^"\\]|\\.)*)"((?: \d)*)', line)
        if m:           # flag 3 where a file begins: a system header. Later it can also mark a system macro (NULL) in own code
            own = not system.setdefault(m.group(1), "3" in m.group(2).split() or m.group(1).startswith("<"))
        elif own:
            out.append(line)
    # the text and place in a failed assertion only reach its message
    return FAILED_ASSERT.sub(r"\1()", "\n".join(out))


KEYWORDS = set("""auto break case char const continue default do double else enum extern float for goto if inline int long register
restrict return short signed sizeof static struct switch typedef union unsigned void volatile while _Bool _Static_assert __inline
__inline__ __extension__ __attribute__ __volatile__ __restrict __const""".split())


def introduces(n):
    """The names that something outside functions gives a meaning to, or None when that cannot be told."""
    if n.type not in ("declaration", "type_definition", "struct_specifier", "union_specifier", "enum_specifier"):
        return None
    out, todo = set(), [n]
    while todo:
        x = todo.pop()
        if x.type in ("struct_specifier", "union_specifier", "enum_specifier"):
            body, name = x.child_by_field_name("body"), x.child_by_field_name("name")
            if body is not None:
                out |= {slice_c.tx(name)} if name is not None else set()
                todo += [y for y in slice_c.walk(body) if y.type in (
                    "enumerator", "struct_specifier", "union_specifier", "enum_specifier")]
            continue
        if x.type == "enumerator":
            out.add(slice_c.tx(x.child_by_field_name("name")))
            continue
        if x.type in ("identifier", "type_identifier", "primitive_type"):
            out.add(slice_c.tx(x))
            continue
        kind, value = x.child_by_field_name("type"), x.child_by_field_name("value")
        for y in x.children:
            if y.type in ("parameter_list", "attribute_specifier") or value is not None and y == value:
                continue
            if kind is not None and y == kind and y.type in ("type_identifier", "primitive_type", "sized_type_specifier"):
                continue        # the type is used here, not introduced
            todo.append(y)
    return out


def used(text, func):
    """The texts of everything outside functions and every function that `func` can reach, by name: more rather than less."""
    from . import front_ts
    items, always = [], set()
    todo = [front_ts.parser("c").parse(text.encode()).root_node]
    while todo:
        for n in todo.pop().children:
            if n.type in ("linkage_specification", "declaration_list", "ERROR"):
                todo.append(n)
            body = " ".join(TOKEN.findall(slice_c.tx(n)))
            if body.startswith("# "):       # the layout of structures, or what a checker leaves out
                if re.search(r"\bpack\b|CPROVER|STDC", body):
                    always.add(body)
                continue
            d = n.child_by_field_name("declarator") if n.type == "function_definition" else None
            words = set(WORD.findall(body)) - KEYWORDS
            names = {slice_c.declared(d)[0]} if d is not None else introduces(n)
            items.append((words if names is None else names, words, body))
    seen, found, words = set(), set(), {func}
    while words - seen:
        new = words - seen
        seen |= new
        for names, inside, body in items:
            if names & new and body not in found:
                found.add(body)
                words |= inside
    return found | always if found else found


# Functions of the C library whose model in CBMC 6.11 gave the value of the real library on every call that was compared
# (docs/engineering/attacks/c_library.py), or left the value open. CBMC's own `fmod` gives 0.0 for every pair that was tried, `exp`, `log` and
# `pow` are approximations stated as if they were exact, `fmin` and `fmax` mix up the zeros: a proof about one of them may be false.
COMPARED = frozenset("""
fabs fabsf floor floorf ceil ceilf trunc truncf round roundf rint rintf nearbyint nearbyintf sqrt sqrtf copysign copysignf isnan isinf
isnormal signbit lrint llrint lround llround fma modf sin sinf cos cosf tolower toupper strcmp strcasecmp strncmp strncasecmp memcmp
strlen strchr strrchr strcpy strncpy strcat strncat memcpy memmove memset strdup calloc atoi atol abs labs llabs imaxabs htonl ntohs htons
ntohl __isnan __isinf __isnanf __isinff __signbit __signbitf __fpclassify __fpclassifyf __isnormal __isnormalf
malloc free realloc alloca abort exit _exit __assert_fail __assert_rtn __assert assert printf puts putchar""".split())
CHECKED_FORM = re.compile(r"^__(?:builtin___)?(\w+)_chk$")       # __memcpy_chk is memcpy with a size that is looked at; __builtin___memset_chk on a Mac


def library(binary, cwd, words=None):
    """The functions of the C library that a compiled program (before CBMC adds its own versions) needs and whose version in CBMC
    was not found to agree with the real one. `words`: the names that can be reached; without it all count."""
    if not tool("goto-instrument"):
        return ["the library"]
    try:
        r = procs.call([tool("goto-instrument"), "--list-undefined-functions", binary], capture_output=True, text=True, timeout=60, cwd=cwd)
    except (subprocess.TimeoutExpired, OSError):
        r = None
    if r is None or r.returncode or "Reading GOTO program" not in r.stdout + r.stderr:
        return ["the library"]
    out = []
    for name in r.stdout.split("\n"):
        name = name.strip()
        if not re.fullmatch(r"[A-Za-z_]\w*", name) or name.startswith("__CPROVER") or words is not None and name not in words:
            continue
        plain = CHECKED_FORM.sub(r"\1", name)
        plain = plain[10:] if plain.startswith("__builtin_") else plain
        if plain not in COMPARED and name not in out:
            out.append(name)
    return out


LITERAL = re.compile(r"/\*.*?\*/|//[^\n]*|(\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*')", re.S)
LONG_OCTAL = re.compile(r"(?<!\\)(?:\\\\)*\\[0-7]{3}[0-7]")


def octal(text):
    """Is there a character written as three octal digits with another octal digit behind it? In C "\\1012" is an A and a 2; CBMC (6.11)
    takes all four digits for one character. A character beyond 16 bits in a text u"..." is two elements in C and one in CBMC. `text` is a file before or after the preprocessor."""
    said = [x for x in LITERAL.findall(text.replace("\\\n", "")) if x]
    return any(LONG_OCTAL.search(x) for x in said) or bool(re.search(r"(?<!\w)u[\"']", text)) and any(
        re.search(r"\\U|[\U00010000-\U0010ffff]", x) for x in said)


OCTAL = "CBMC found nothing wrong, but it reads an octal character with a further digit behind it, and a character beyond 16 bits in a text u\"...\", differently from a compiler, and the code has one"


def words_of(text, func):
    """The names that `func` can reach in a preprocessed file, more rather than less."""
    return {w for x in used(text, func) for w in WORD.findall(x)}


MODEL = "CBMC found nothing wrong, but it uses its own version of %s, which was not found to give what the C library gives"


def any_state(r):
    """Whether a run that gives the variables outside functions every value reports nothing either, apart
    from loops that go on past the bound."""
    try:
        results = next(x["result"] for x in json.loads(r.stdout) if isinstance(x, dict) and "result" in x)
    except (AttributeError, ValueError, StopIteration):
        return False
    return r.returncode in (0, 10) and all(
        p.get("status") == "SUCCESS" or p.get("description") == "anyproof reachable" or backends.UNWINDING.search(p.get("property", ""))
        for p in results)


def unsteady(path, func, given):
    """Why the compiled function is another one in another build, or has a value that C does not fix, or None. A file can
    ask for the compiler, its switches, a checker, a place or a time; CBMC sees one answer. What CBMC's compiler reads is
    compared with what an ordinary one reads, so the marks by which a file could notice a checker need no trial of their own."""
    from . import state
    with open(path, encoding="utf-8", errors="replace") as fh:
        raw = fh.read()
    base = compiled(["clang", "-E", "-w"] + given + [path])
    # the system's headers turn memset and others into checked forms by the switches; that is no difference in the project
    same = [] if base is None or "_FORTIFY_SOURCE" in raw + base else ["-U_FORTIFY_SOURCE", "-D_FORTIFY_SOURCE=0"]
    if same:
        base = compiled(["clang", "-E", "-w"] + given + same + [path])
    if base is None:
        return "the file could not be read as the project compiles it"
    here = used(base, func)
    if not here:
        return "%s was not found in the compiled file" % func
    ways = [(["clang", "-E", "-w"] + given + extra + same + [path], 
             "-O2" if extra == ["-O2"] else "another place or time") for extra in slice_c.WATCHED if extra == ["-O2"] or "__COUNTER__" in extra[-1]]
    ways.append(([tool("goto-cc"), "-E"] + given + same + [path], "CBMC's own compiler"))
    for args, what in ways:
        other = compiled(args)
        if other is None or other != base and used(other, func) != here:
            return "%s reads differently when the file is compiled with %s, so another build can behave differently" % (func, what)
    if re.search(r"#\s*pragma\s+CPROVER|\b__CPROVER_", base):
        return "the project's code gives instructions to CBMC itself"
    # variables that outlive a call are given every value before a pass is reported
    return state.reason(base, "c", func, kept=False) or state.unset(base, "c", func)


def tool(name):
    return backends.find_tool(name)


def check(path, func, spec, options=None):
    """A result in the form of a backend's, or None when the written contract cannot be stated here."""
    options, spec = options or {}, spec or {}
    if not (shutil.which("cbmc") and tool("goto-cc") and tool("goto-harness")):
        return None
    out = lambda status, reason, **more: dict({"status": status, "reason": reason}, **more)
    path = os.path.abspath(path)
    from .universal import Refused
    try:
        given, where = slice_c.flags(path)
        sig = signature(path, func, given)
        text, sizes = wrapper(func, sig, spec)
    except No as e:
        return out("inconclusive", "CBMC was not asked: %s" % e)
    except (Refused, OSError) as e:
        return out("inconclusive", "CBMC was not asked: %s" % e)
    unwind = int(options.get("unwind", UNWIND))
    with tempfile.TemporaryDirectory() as w:
        def run(args, seconds):
            try:
                return procs.call(args, capture_output=True, text=True, errors="replace", timeout=seconds, cwd=w)
            except subprocess.TimeoutExpired:
                return None
        with open(os.path.join(w, "unit.c"), "w", encoding="utf-8") as fh:
            fh.write('#include "%s"\n%s%s' % (path, PRELUDE, text))
        r = run([tool("goto-cc"), "-c", "unit.c", "-o", "unit.gb"] + given + ["-I", os.path.dirname(path)], 60)
        if r is None or r.returncode or not os.path.exists(os.path.join(w, "unit.gb")):
            why = re.findall(r"error[:,] *(.*)", (r.stdout + r.stderr) if r else "") or ["the compiler gave no reason"]
            return out("inconclusive", "CBMC's compiler could not read the file or the contract: %s" % why[0][:160])
        linked, tried, outside, files = ["unit.gb"], set(), [], [path]
        items, results, depth, seconds = None, None, DEPTH, int(options.get("timeout", SECONDS))
        for turn in range(4):
            binary = "unit.gb"
            if len(linked) > 1:
                r = run([tool("goto-cc")] + linked + ["-o", "all.gb"], 60)
                if r is None or r.returncode or not os.path.exists(os.path.join(w, "all.gb")):
                    linked = linked[:-1]        # files that do not fit together: go on without the last one
                    continue
                binary = "all.gb"
            build = lambda to, *more: run([
                tool("goto-harness"), binary, to, "--harness-type", "call-function", "--harness-function-name", "ap_h",
                "--function", "ap_entry", "--min-null-tree-depth", "1", "--max-nondet-tree-depth", str(depth)] + list(more), 60)
            while True:
                r = build("h.gb")
                if r is None or r.returncode or not os.path.exists(os.path.join(w, "h.gb")):
                    return out("inconclusive", "CBMC's harness generator could not build inputs: %s" % (
                        (r.stdout + r.stderr).strip()[-160:] if r else "time limit"))
                r = run(["cbmc", "h.gb", "--function", "ap_h", "--unwind", str(unwind), "--slice-formula", "--json-ui"] + CHECKS, seconds)
                if r is not None or (unwind, depth) == (min(unwind, SMALL[0]), SMALL[1]):
                    break
                unwind, depth = min(unwind, SMALL[0]), SMALL[1]
            if r is None:
                if results is None:
                    return out("inconclusive", "CBMC did not finish within %d seconds, nor with smaller limits" % seconds)
                break           # what was found before the other files were linked in; `outside` names what was missing then
            try:
                items = json.loads(r.stdout)
            except ValueError:
                return out("inconclusive", "CBMC output not understood (exit %d)" % r.returncode)
            said = " ".join(str(x.get("messageText", "")) for x in items if isinstance(x, dict))
            results = next((x["result"] for x in items if isinstance(x, dict) and "result" in x), None)
            if results is None or r.returncode not in (0, 10):
                return out("inconclusive", "CBMC could not analyse this function: %s" % (
                    "; ".join(x.get("messageText", "") for x in items if isinstance(x, dict) and x.get("messageType") == "ERROR")[:160]))
            outside = sorted(set(re.findall(r"no body for (?:function|callee) '?([\w$]+)", said)) | {
                p["property"].split(".no-body.")[1] for p in results if ".no-body." in p.get("property", "")})
            more = [f for f in defining(set(outside) - tried, path, options.get("root") or os.path.dirname(path))][:6] if outside else []
            tried |= set(outside)
            added = False
            for k, f in enumerate(more):
                name = "more%d_%d.gb" % (turn, k)
                r = run([tool("goto-cc"), "-c", f, "-o", name] + given + ["-I", os.path.dirname(f)], 60)
                if r is not None and not r.returncode and os.path.exists(os.path.join(w, name)):
                    linked.append(name)
                    files.append(f)
                    added = True
            if not added:
                break
        base = compiled(["clang", "-E", "-w"] + given + [path]) if len(linked) == 1 else None
        models = library(binary, w, words_of(base, func) if base else None)
        misread = any(x is None or octal(x) for x in ([base] if base else [compiled(["clang", "-E", "-w"] + given + [f]) for f in files]))
        assumed = ["pointers in the parameters are not null and point to one object each, in structures at most %d deep" % depth] if not sig[4] and (
            len(sig[2]) < len(sig[1]) or any(k is None for k in sig[2].values())) else []
        assumed += sizes
        whole = False
        if not outside and sig[4] and len(linked) == 1:     # one file, which is looked at below as other builds see it.
            # Numbers only: goto-harness limits what it builds behind pointers and in structures
            whole = backends.nothing_left_out(["cbmc", "h.gb", "--function", "ap_h", "--unwind", str(unwind), "--json-ui", "--nondet-static"] + [
                x for x in CHECKS if x != "--no-malloc-may-fail"], w, seconds, True) == "all"
        steady = whole
        if not whole and not outside:       # the generator's own variables must keep their values: --nondet-static would not do
            r = build("any.gb", "--nondet-globals")
            steady = r is not None and not r.returncode and any_state(run(
                ["cbmc", "any.gb", "--function", "ap_h", "--unwind", str(unwind), "--slice-formula", "--json-ui"] + CHECKS, seconds))
    reached, failures, cut = False, [], False
    for p in results:
        if p.get("status") != "FAILURE" or ".no-body." in p.get("property", ""):
            continue
        if backends.UNWINDING.search(p.get("property", "")):
            cut = True          # a loop that can go on longer than the bound
            continue
        what, loc = p.get("description", ""), p.get("sourceLocation") or {}
        if what == "anyproof reachable":
            reached = True
            continue
        line = int(loc["line"]) if str(loc.get("line", "")).isdigit() and os.path.realpath(
            os.path.join(w, loc.get("file", ""))) == os.path.realpath(path) else None
        if what.startswith("anyproof ensures "):
            what = "ensures clause violated: " + spec["ensures"][int(what.split()[-1])]
        elif loc.get("function") in ("ap_entry", "ap_floordiv", "ap_floormod", "ap_tdiv", "ap_rem"):
            return out("inconclusive", "a clause of the contract itself fails to have a value: %s" % what)
        elif line is None:
            what += " in %s" % (loc.get("function") or "other code")
        failures.append({"status": "potential_counterexample", "what": what, "line": line, "inputs": None,
                         "reason": "reported by CBMC; not replayed by AnyProof"})
    if failures:
        assumed.append("variables outside functions have their first values")
    scope = "; ".join(assumed)
    if failures:
        if outside:
            scope += "; %s had no code and could return anything" % ", ".join(outside[:5])
        return out("potential_counterexample", "CBMC reports a possible failure, given that " + scope, failures=failures[:12], assumed=assumed,
                   missing=unsaid(sig, spec, failures))
    if outside:
        return out("inconclusive", "CBMC found nothing wrong, but the code of %s was not found, so that says little" % ", ".join(outside[:5]))
    if models:
        return out("inconclusive", MODEL % ", ".join(models[:5]))
    if misread:
        return out("inconclusive", OCTAL)
    if not reached:
        return out("inconclusive", "CBMC found no input that meets the requires clauses and returns within %d loop iterations" % unwind)
    why = unsteady(path, func, given)
    if why:
        return out("inconclusive", "CBMC found nothing wrong, but %s" % why)
    if not steady:
        return out("inconclusive", "CBMC found nothing wrong at a first call, when the variables outside functions have their first "
                                   "values, but could not show the same for other values of them")
    if whole and not cut:
        return out("tool_proved", "CBMC checked every input in the compiled project code, and every loop ends within %d rounds" % unwind,
                   bound=unwind, trust=backends.CBMC_TRUST, claim=backends.CLAIM % ("the contract, translated to C, and " if spec.get("ensures") else ""))
    return out("bounded_no_violation", "CBMC found no violation%s in the compiled project code, %s, given that %s; "
               "this is not a proof" % (" of the contract" if spec.get("ensures") else "", "with loops followed for %d rounds only" % (unwind - 1) if cut
                                       else "and every loop ends within %d rounds" % unwind, scope or "memory does not run out"), bound=unwind, assumed=assumed,
               within=backends.within(unwind, assumed))
