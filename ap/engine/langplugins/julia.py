"""Julia, tested against its contract (no proof method here).

What is run: a top-level `function name(x::Int, xs::Vector{Int})::Int ... end` or the short form
`name(x::Int) = ...`, also inside a top-level `module` (called as `M.name`), whose parameters all
carry one of the concrete types `Int`/`Int64`, `Int32`, `Bool`, `String`, `Float64`, `Vector{T}`
(nested). A parameter without a type, a `where` clause, a keyword, default or vararg parameter and
a name with several methods are reported as not testable, with that reason.

The harness is ONE Julia file and one `julia` process per function. The user's file travels in it
as comment lines (so no character of it has to be escaped), is parsed by Julia's own parser, and is
AUDITED on the syntax tree before one statement of it is evaluated; then it is loaded into a module
of its own, so no name of the harness can meet a name of the file. The reader below (Python) only
proposes: the harness refuses to run unless Julia's parser finds exactly one definition of that
name at that line with exactly those typed parameters, the loaded function has exactly one method,
belongs to the file's own module, and its real parameter types are the kinds the inputs were made
for (so a file that redefines `Int` is not run on wrong values).

Clauses are evaluated over a view of the values, never with Julia's own arithmetic on them: every
integer is a `BigInt`, every finite float the exact `Rational{BigInt}` it stands for, every vector
a new `Vector{Any}` of views. Julia's `Int` and `Int32` wrap silently, so `result == a + b` is
false where the function's `a + b` wrapped, and a float result that lost precision is not equal to
the exact value. The view of the arguments taken before the call is what `old(x)` reads (a copy:
the function receives other objects than the clause reads as `old`).

Indexing: Julia arrays are 1-based, the clause language is 0-based. The clause's `xs[k]` is read
as Julia's `xs[k+1]`, for k in 0 .. len(xs)-1; any other index has no value. A clause without a
value on an input (index out of range, division by zero, a condition that is not a Bool) is
neither held nor failed there. A failure of a clause that indexes says so in its outcome, and so
does a `BoundsError`, whose own message gives the Julia (1-based) index.

Errors of the function:
- failures (clause -1): `BoundsError`, `DivideError`, `InexactError`, `MethodError`,
  `UndefVarError`, `StackOverflowError`, `KeyError`, `OverflowError`, `TypeError`, `UndefRefError`,
  `StringIndexError`, `DimensionMismatch`, `AssertionError`; and an `ArgumentError` or `DomainError`
  thrown by library code (`maximum` of an empty collection, `parse`, `sqrt(-1.0)`).
- the function declining the input: an `ArgumentError` or `DomainError` whose first backtrace frame
  is in the user's file (its own `throw(...)`), and every other exception (`error("...")`, a type
  of exception the file defines). Declined inputs are not counted as run.
The process runs with `--check-bounds=yes`: `@inbounds` does not hide an index out of range (and
does not turn it into undefined behaviour).

Not run on generated inputs (the whole file): `using`/`import` of anything but `Base` (and
`import` of single Base names, which would let the file add methods to Base functions), `include`,
files, commands (also backticks), `ccall`, `eval`/`@eval`, macros defined in the file and every
macro outside a short list, random numbers, the clock, tasks and threads, `ENV`, `global`
assignments, a top-level assignment that is not `const`, top-level statements that are not
definitions. A name of that list used as a parameter or local variable of a function is not a use.
A `const` bound to a mutable value (a lookup table) is allowed; it is compared with a copy taken at
load after the run, and a change means the result is withheld (state kept between calls).

The depot (`JULIA_DEPOT_PATH`) is a folder in the temporary work folder, then the install's own
depot read-only; no package is loaded, nothing is downloaded (`JULIA_PKG_OFFLINE=true`).
"""
import ast
import os
import re

from ..langtest import Language, Unreadable

SCALARS = {"Int": "int", "Int64": "int", "Int32": "int", "Bool": "bool", "String": "str", "Float64": "float"}
WANTED = 200
IDENT = r"[^\W\d]\w*"
KEYWORDS = {"if", "elseif", "else", "for", "while", "let", "begin", "try", "catch", "finally", "quote", "do", "end",
            "function", "macro", "struct", "module", "baremodule", "return", "const", "global", "local", "using", "import",
            "export", "public", "mutable", "abstract", "primitive", "type", "where", "in", "isa", "true", "false", "break",
            "continue"}
OPENERS = {"function", "macro", "struct", "module", "baremodule", "if", "for", "while", "let", "begin", "try", "quote", "do"}
TOKEN = re.compile(r"(?<![\w.:@])%s|[()\[\]{}]|\n" % IDENT)
HEAD = r"((?:%s\.)*)(%s!?)[ \t]*(\{[^\n(]*\})?\(" % (IDENT, IDENT)
FUNC = re.compile(r"[ \t]+" + HEAD)
SHORT = re.compile(r"[ \t]*(?:@[\w.]+[ \t]+)*" + HEAD)
AFTER = re.compile(r"[ \t]*(?:::[ \t]*([^=\n]*?))?[ \t]*(where\b[^=\n]*?)?[ \t]*=(?![=>])")
RET = re.compile(r"[ \t]*::[ \t]*([\w.]+(?:\{[^\n=]*?\})?)")


def julia_string(s):
    out = []
    for ch in s:
        if ch in '\\"$':
            out.append("\\" + ch)       # "$" escaped: no interpolation
        elif " " <= ch <= "~":
            out.append(ch)
        elif 0xD800 <= ord(ch) <= 0xDFFF:
            raise Unreadable("a string that is not text")
        else:
            out.append("\\U%08x" % ord(ch))
    return '"%s"' % "".join(out)


def mask(text):
    """The text with the inside of comments, strings and character literals replaced by spaces
    (line breaks stay), so that keywords and brackets can be counted."""
    out, n, i, stack = list(text), len(text), 0, []

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "
    while i < n:
        top = stack[-1] if stack else None
        ch = text[i]
        if isinstance(top, str):                    # inside a string or a command
            if ch == "\\":
                blank(i, i + 2)
                i += 2
            elif text.startswith(top, i):
                stack.pop()
                i += len(top)
            elif ch == "$" and text[i + 1:i + 2] == "(":
                out[i] = " "
                stack.append(1)                     # code inside an interpolation, until its bracket closes
                i += 2
            else:
                blank(i, i + 1)
                i += 1
            continue
        if ch == "#":
            if text.startswith("#=", i):
                depth, j = 1, i + 2
                while j < n and depth:
                    if text.startswith("#=", j):
                        depth, j = depth + 1, j + 2
                    elif text.startswith("=#", j):
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
            else:
                j = text.find("\n", i)
                j = n if j < 0 else j
            blank(i, j)
            i = j
            continue
        if ch == '"':
            d = '"""' if text.startswith('"""', i) else '"'
            stack.append(d)
            i += len(d)
            continue
        if ch == "`":
            stack.append("`")
            i += 1
            continue
        if ch == "'":
            prev = text[i - 1] if i else " "
            if prev.isalnum() or prev in "_)]}'.":  # transpose
                i += 1
                continue
            j = i + (3 if text[i + 1:i + 2] == "\\" else 2)
            while j < n and text[j] not in "'\n":
                j += 1
            blank(i + 1, j)
            i = j + 1
            continue
        if isinstance(top, int):
            if ch == "(":
                stack[-1] += 1
            elif ch == ")":
                stack[-1] -= 1
                if not stack[-1]:
                    stack.pop()
        i += 1
    return "".join(out)


def closing(masked, at):
    """The offset of the bracket that closes the one at `at`, or None."""
    depth = 0
    for j in range(at, len(masked)):
        if masked[j] in "([{":
            depth += 1
        elif masked[j] in ")]}":
            depth -= 1
            if depth == 0:
                return j
    return None


def split_params(text, masked):
    """[(parameter text, True when it stands after the `;`)]"""
    parts, depth, start, keyword = [], 0, 0, False
    for j, ch in enumerate(masked + ","):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch in ",;" and depth == 0:
            if text[start:j].strip():
                parts.append((text[start:j].strip(), keyword))
            keyword = keyword or (ch == ";" and j < len(masked))
            start = j + 1
    return parts


class Julia(Language):
    name = "julia"
    suffixes = (".jl",)
    needs = ("julia",)
    file = "unit.jl"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # The first, cheap layer: forms that are refused before Julia is started. The complete check
    # is the audit of the syntax tree inside the harness (AP_BAD, ap_walk, ap_stmt below), which
    # runs before any statement of the file.
    refuse = (
        r"^[ \t]*(?:using|import)[ \t]+(?!Base\b)[^\n#]*",
        r"(?<![\w.!])(?:include|include_string|evalfile|eval|open|read|readline|readlines|readchomp|write|run|ccall|"
        r"rand|randn|time|time_ns|sleep|download)[ \t]*\(",
        r"@(?:eval|async|spawn|threads|ccall|task|sync|generated|everywhere|distributed)\b",
        r"\bThreads\.", r"\bENV\b", r"^[ \t]*macro[ \t]",
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        """Functions defined at the top level or directly inside top-level modules. The harness
        checks each claim made here again with Julia's own parser and reflection."""
        masked = mask(text)
        found, blocks, depth, last = [], [], 0, None

        def top():
            return depth == 0 and all(b[0] == "module" for b in blocks)

        def add(pos, m, short):
            if m is None or m.group(2).rstrip("!") in KEYWORDS:
                return
            opened = m.end() - 1
            closed = closing(masked, opened)
            if closed is None:
                return
            eol = masked.find("\n", closed)
            rest = masked[closed + 1:eol if eol >= 0 else len(masked)]
            if short:
                tail = AFTER.match(rest)
                if tail is None:
                    return
                ret, where = (tail.group(1) or "").strip() or None, bool(tail.group(2))
            else:
                r = RET.match(rest)
                ret, where = (r.group(1) if r else None), bool(re.search(r"\bwhere\b", rest))
            params = []
            for k, (part, keyword) in enumerate(split_params(text[opened + 1:closed], masked[opened + 1:closed])):
                named = re.match(r"^(%s)" % IDENT, part)
                label = named.group(1) if named else "parameter %d" % (k + 1)
                typed = re.match(r"^(%s)\s*::\s*(.+)$" % IDENT, part, re.S)
                if keyword:
                    params.append(("%s (a keyword argument)" % label, None))
                elif part.endswith("..."):
                    params.append(("%s (a variable number of arguments)" % label, None))
                elif re.search(r"(?<![=!<>])=(?![=>])", part):
                    params.append(("%s (a default value)" % label, None))
                elif typed:
                    params.append((typed.group(1), typed.group(2).strip()))
                elif re.match(r"^%s$" % IDENT, part):
                    params.append(("%s (no type annotation)" % part, None))
                else:
                    params.append(("parameter %d (not a plain name::Type)" % (k + 1), None))
            if where or m.group(3):
                params.insert(0, ("a `where` clause (type parameters)", None))
            if m.group(1):
                params.insert(0, ("a method added to a function of %s (another module)" % m.group(1).rstrip("."), None))
            path = [b[1] for b in blocks]
            found.append({"name": m.group(2), "line": masked.count("\n", 0, pos) + 1, "params": params, "ret": ret,
                          "path": path, "call": ".".join(path + [m.group(2)])})

        add(0, SHORT.match(masked, 0), True)
        for t in TOKEN.finditer(masked):
            word = t.group(0)
            if word == "\n":
                if top():
                    add(t.end(), SHORT.match(masked, t.end()), True)
            elif word in "([{":
                depth += 1
            elif word in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                if word == "function" and top():
                    add(t.start(), FUNC.match(masked, t.end()), False)
                if word in OPENERS or (word == "type" and last in ("abstract", "primitive")):
                    kind = "module" if word in ("module", "baremodule") else word
                    named = re.match(r"[ \t]+(%s)" % IDENT, masked[t.end():]) if kind == "module" else None
                    blocks.append((kind, named.group(1) if named else ""))
                elif word == "end" and blocks:
                    blocks.pop()
            if word != "\n":
                last = word
        names = [f["name"] for f in found]
        for f in found:
            if names.count(f["name"]) > 1:
                f["params"] = [("several methods or functions named %s (which one the contract is about is not decided)"
                                % f["name"], None)]
        return found

    def kind(self, t):
        t = re.sub(r"\s+", "", t)
        if t in SCALARS:
            return SCALARS[t]
        m = re.match(r"^Vector\{(.+)\}$", t) or re.match(r"^Array\{(.+),1\}$", t)
        if m:
            inner = self.kind(m.group(1))
            return "list:" + inner if inner else None
        return None

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        """A value of a case, read back by the harness with Julia's parser and converted to the
        declared parameter type."""
        if kind == "bool":
            return "true" if v else "false"
        if kind == "int":
            return str(int(v))
        if kind == "float":
            v = float(v)
            if v != v or v in (float("inf"), float("-inf")):
                raise Unreadable("a float that is not a number")
            return repr(v)
        if kind == "str":
            return julia_string(v)
        return "[%s]" % ", ".join(self.literal(x, kind[5:]) for x in v)

    @staticmethod
    def constant(v):
        """A constant of a clause, as a value of the exact view."""
        if type(v) is bool:
            return "true" if v else "false"
        if type(v) is int:
            return "big(%d)" % v if abs(v) < 2 ** 62 else 'big"%d"' % v
        if type(v) is float:
            if v != v or v in (float("inf"), float("-inf")):
                raise Unreadable("a float that is not a number")
            return "ap_fl(%r)" % v
        if type(v) is str:
            return julia_string(v)
        raise Unreadable("a constant of another kind")

    def length(self, x):
        return "ap_len(%s)" % x

    def index(self, x, i):
        # the clause's 0-based xs[k] is Julia's xs[k+1]; ap_idx does the shift and has no value outside
        return "ap_idx(%s, %s)" % (x, i)

    def forall(self, var, lo, hi, body, every=True):
        return "ap_range(%s, %s, ap_q_%s -> ap_b(%s), %s)" % (lo, hi, var, body, "true" if every else "false")

    def each(self, var, xs, body, every=True):
        return "ap_each(%s, ap_q_%s -> ap_b(%s), %s)" % (xs, var, body, "true" if every else "false")

    def call(self, f, args):
        if f in ("fdiv", "fmod", "tdiv", "rem") and len(args) != 2 or f == "abs" and len(args) != 1 or not args:
            raise Unreadable("%s with %d arguments" % (f, len(args)))
        return "ap_%s(%s)" % (f, ", ".join(args))

    def ternary(self, c, a, b):
        return "(ap_b(%s) ? %s : %s)" % (c, a, b)

    def expr(self, n, params, bound=(), old=False):
        """Names are printed as the harness's own variables; every operation goes through a
        helper of the exact view, so Julia's wrapping or float arithmetic never decides a clause."""
        go = lambda x: self.expr(x, params, bound, old)
        if isinstance(n, ast.Constant):
            return self.constant(n.value)
        if isinstance(n, ast.Name):
            if n.id in bound:
                return "ap_q_" + n.id
            if n.id == "result":
                return "ap_res"
            if n.id in params:
                return "ap_%s[%d]" % ("o" if old else "v", params.index(n.id) + 1)
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join("ap_b(%s)" % go(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!ap_b(%s))" % go(n.operand)
            if isinstance(n.op, ast.USub):
                return "ap_neg(%s)" % go(n.operand)
            raise Unreadable("the form %s" % type(n.op).__name__)
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
            return "ap_%s(%s, %s)" % ({ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}[type(n.op)], go(n.left), go(n.right))
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, ast.Eq):
                    parts.append("ap_eq(%s, %s)" % (a, b))
                elif isinstance(op, ast.NotEq):
                    parts.append("(!ap_eq(%s, %s))" % (a, b))
                elif isinstance(op, ast.Lt):
                    parts.append("ap_lt(%s, %s)" % (a, b))
                elif isinstance(op, ast.LtE):
                    parts.append("ap_le(%s, %s)" % (a, b))
                elif isinstance(op, ast.Gt):
                    parts.append("ap_lt(%s, %s)" % (b, a))
                elif isinstance(op, ast.GtE):
                    parts.append("ap_le(%s, %s)" % (b, a))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "implies" and len(n.args) == 2:
            return "(!ap_b(%s) || ap_b(%s))" % (go(n.args[0]), go(n.args[1]))
        return Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    PRELUDE = r'''
const AP_FILE = "ap_source.jl"
const AP_OUT = stdout
const AP_NONE = Set{Symbol}()

function ap_stop(why)
    println(stderr, "not tested: ", replace(first(string(why), 280), r"\s+" => " "))
    exit(3)
end
ap_unsafe(what) = ap_stop("not run on generated inputs: the file uses " * string(what))

# ---------------------------------------------------------------- the audit of the syntax tree
const AP_BAD = Set{Symbol}(Symbol.(split("""
    eval include include_string include_dependency evalfile invokelatest getglobal setglobal! getfield
    open read read! readbytes! readline readlines readchomp readuntil readavailable eachline write
    run pipeline success detach Cmd ccall cglobal llvmcall Ptr Cstring
    rand randn rand! randn! randstring randperm shuffle shuffle! bitrand Random
    time time_ns sleep now today Dates
    Threads Task Channel schedule yield wait fetch put! take! Timer ReentrantLock lock unlock Condition
    ENV ARGS PROGRAM_FILE stdin stdout stderr redirect_stdout redirect_stderr redirect_stdio
    exit quit atexit Libc Libdl Sys Core Main Meta GC finalizer
    parentmodule moduleroot methods which names binding_module
    download mkdir mkpath rm cp mv touch cd pwd mktemp mktempdir tempname tempdir homedir chmod chown symlink
    hardlink readdir readlink walkdir isfile isdir ispath islink stat lstat filesize mtime ctime
    unsafe_load unsafe_store! unsafe_wrap unsafe_string unsafe_pointer_to_objref unsafe_copyto! unsafe_read
    unsafe_write pointer pointer_from_objref objectid gethostname getpid getipaddr connect listen Sockets
    Distributed kill gensym""")))
const AP_MACROS = Set{Symbol}(Symbol.(split("""
    @inbounds @assert @inline @noinline @simd @view @views @label @goto @nospecialize @boundscheck @fastmath
    @big_str @raw_str @r_str @int128_str @uint128_str @doc @something @coalesce""")))

function ap_names!(s, p)            # the names a parameter or an assignment target binds
    if p isa Symbol
        push!(s, p)
    elseif p isa Expr
        if p.head === :(::)
            length(p.args) == 2 && ap_names!(s, p.args[1])
        elseif p.head === :kw || p.head === :(...)
            ap_names!(s, p.args[1])
        elseif p.head === :tuple || p.head === :parameters || p.head === :block
            foreach(a -> ap_names!(s, a), p.args)
        end
    end
    nothing
end

function ap_callsig(sig)            # the `name(params...)` of a definition's left side, or nothing
    while sig isa Expr && (sig.head === :where || (sig.head === :(::) && length(sig.args) == 2 && sig.args[1] isa Expr))
        sig = sig.args[1]
    end
    return sig isa Expr && sig.head === :call ? sig : nothing
end
ap_haswhere(sig) = sig isa Expr && (sig.head === :where || (sig.head === :(::) && length(sig.args) == 2 && ap_haswhere(sig.args[1])))

function ap_assigned!(s, x)         # names assigned in a function's own scope: local in all of it
    x isa Expr || return
    h = x.head
    if h === :(=)
        lhs = x.args[1]
        if lhs isa Symbol || (lhs isa Expr && (lhs.head === :tuple || (lhs.head === :(::) && lhs.args[1] isa Symbol)))
            ap_names!(s, lhs)
        end
        ap_assigned!(s, x.args[2])
    elseif h === :local
        for a in x.args
            a isa Symbol ? push!(s, a) : ap_assigned!(s, a)
        end
    elseif h === :block || h === :if || h === :elseif || h === :&& || h === :|| || h === :return
        foreach(a -> ap_assigned!(s, a), x.args)
    end
    nothing
end

function ap_imports(x)
    for a in x.args
        root = a isa Expr && a.head === :(:) ? a.args[1] : a
        root isa Expr && root.head === :as && (root = root.args[1])
        (root isa Expr && root.head === :. && !isempty(root.args) && root.args[1] === :Base) || ap_unsafe(string(x))
        if x.head === :import && (a !== root || length(root.args) > 1)
            ap_unsafe(string(x) * " (methods could be added to functions of Base)")
        end
        ap_importnames(a)
    end
end
function ap_importnames(a)
    if a isa Symbol
        a in AP_BAD && ap_unsafe(string(a))
    elseif a isa Expr
        foreach(ap_importnames, a.args)
    end
end

function ap_macro(x, bound)
    n = x.args[1]
    name = n isa Symbol ? n :
           n isa GlobalRef && n.mod === Core ? n.name :
           (n isa Expr && n.head === :. && length(n.args) == 2 && (n.args[1] === :Base || n.args[1] === :Core) &&
            n.args[2] isa QuoteNode && n.args[2].value isa Symbol) ? n.args[2].value : nothing
    name === Symbol("@cmd") && ap_unsafe("a backtick command")
    (name === nothing || !(name in AP_MACROS)) && ap_unsafe("the macro " * string(name === nothing ? n : name))
    for a in x.args[2:end]
        a isa LineNumberNode || ap_walk(a, bound)
    end
end

function ap_walk(x, bound)
    if x isa Symbol
        (x in AP_BAD || x === :Base) && !(x in bound) && ap_unsafe(string(x))
    elseif x isa QuoteNode
        v = x.value
        v isa Symbol ? ap_walk(v, AP_NONE) : v isa Expr ? ap_unsafe("a quoted expression") : nothing
    elseif x isa GlobalRef
        ap_unsafe("a reference to " * string(x))
    elseif x isa Expr
        h = x.head
        if h === :using || h === :import
            ap_imports(x)
        elseif h === :macro
            ap_unsafe("a macro defined in the file")
        elseif h === :quote
            ap_unsafe("a quoted expression")
        elseif h === :global
            ap_unsafe("a global variable set inside a function (state kept between calls)")
        elseif h === :module || h === :toplevel
            ap_unsafe("a module that is not at the top level")
        elseif h === :error || h === :incomplete
            ap_stop("Julia could not parse the file: " * string(isempty(x.args) ? "" : x.args[1]))
        elseif h === :macrocall
            ap_macro(x, bound)
        elseif h === :. && length(x.args) == 2 && x.args[1] === :Base && x.args[2] isa QuoteNode && x.args[2].value isa Symbol
            ap_walk(x.args[2], bound)                       # Base.name: the name is checked
        elseif h === :function || h === :-> || (h === :(=) && ap_callsig(x.args[1]) !== nothing)
            inner = copy(bound)
            call = h === :-> ? nothing : ap_callsig(x.args[1])
            if call !== nothing
                call.args[1] isa Expr && call.args[1].head === :. && ap_unsafe("a method added to a function of another module")
                foreach(p -> ap_names!(inner, p), call.args[2:end])
            else
                ap_names!(inner, x.args[1])
            end
            length(x.args) >= 2 && ap_assigned!(inner, x.args[2])
            foreach(a -> ap_walk(a, inner), x.args)
        else
            foreach(a -> ap_walk(a, bound), x.args)
        end
    end
    nothing
end

ap_isdoc(n) = n isa GlobalRef && n.mod === Core && n.name === Symbol("@doc")

function ap_stmt(a, line, path, defs, consts)       # one statement at the top level of the file or of a module
    if !(a isa Expr)
        a isa Union{String, Number, Nothing} && return
        ap_walk(a, AP_NONE)
        ap_unsafe("a top-level statement that is not a definition (line $line)")
    end
    h = a.head
    if h === :macrocall && ap_isdoc(a.args[1])
        ap_walk(a.args[3], AP_NONE)
        length(a.args) >= 4 && ap_stmt(a.args[4], line, path, defs, consts)
    elseif h === :macrocall && a.args[end] isa Expr && (a.args[end].head === :function ||
            (a.args[end].head === :(=) && ap_callsig(a.args[end].args[1]) !== nothing))
        ap_macro(Expr(:macrocall, a.args[1], a.args[2]), AP_NONE)       # the macro itself is on the list
        ap_stmt(a.args[end], line, path, defs, consts)
    elseif h === :function || (h === :(=) && ap_callsig(a.args[1]) !== nothing)
        call = ap_callsig(a.args[1])
        if call !== nothing
            body = a.args[end]
            at = body isa Expr && body.head === :block && !isempty(body.args) && body.args[1] isa LineNumberNode ?
                 body.args[1].line : line
            push!(defs, (path = copy(path), name = call.args[1], line = at, params = call.args[2:end],
                         where = ap_haswhere(a.args[1])))
        elseif !(a.args[1] isa Symbol)
            ap_unsafe("a function without a name at the top level (line $line)")
        end
        ap_walk(a, AP_NONE)
    elseif h === :const
        inner = a.args[1]
        (inner isa Expr && inner.head === :(=)) || ap_unsafe("a const declaration of another form (line $line)")
        s = Set{Symbol}()
        ap_names!(s, inner.args[1])
        for n in s
            push!(consts, (copy(path), n))
        end
        ap_walk(inner, AP_NONE)
    elseif h === :struct || h === :abstract || h === :primitive || h === :using || h === :import
        ap_walk(a, AP_NONE)
    elseif h === :export || h === :public
        nothing
    elseif h === :module
        ap_top(a.args[3], vcat(path, String(a.args[2])), defs, consts)
    elseif h === :error || h === :incomplete
        ap_walk(a, AP_NONE)
    elseif h === :(=) || endswith(String(h), "=")
        ap_walk(a, AP_NONE)
        ap_unsafe("a global variable that is not const (line $line): state kept between calls")
    else
        ap_walk(a, AP_NONE)
        ap_unsafe("a top-level statement that is not a definition (line $line)")
    end
    nothing
end

function ap_top(block, path, defs, consts)
    line = 0
    for a in block.args
        if a isa LineNumberNode
            line = a.line
        else
            ap_stmt(a, line, path, defs, consts)
        end
    end
end

function ap_target(defs)
    mine = [d for d in defs if d.path == AP_PATH && d.name === Symbol(AP_NAME)]
    isempty(mine) && ap_stop("$AP_NAME, read at line $AP_LINE, is not a top-level function for Julia's parser")
    length(mine) > 1 && ap_stop("$AP_NAME has $(length(mine)) methods in the file: a function with several methods is not tested")
    d = mine[1]
    d.line == AP_LINE || ap_stop("$AP_NAME was read at line $AP_LINE but Julia's parser finds it at line $(d.line)")
    d.where && ap_stop("$AP_NAME has a where clause (type parameters)")
    length(d.params) == length(AP_PARAMS) || ap_stop("the parameters of $AP_NAME are not the ones read")
    for (p, want) in zip(d.params, AP_PARAMS)
        (p isa Expr && p.head === :(::) && length(p.args) == 2 && p.args[1] === Symbol(want)) ||
            ap_stop("the parameter $p of $AP_NAME is not a plain name::Type")
    end
end

function ap_kind(T)
    (T === Int64 || T === Int32) && return "int"
    T === Bool && return "bool"
    T === String && return "str"
    T === Float64 && return "float"
    if T isa DataType && T.name === Base.typename(Array) && T.parameters[2] === 1
        k = ap_kind(T.parameters[1])
        return k == "" ? "" : "list:" * k
    end
    return ""
end

ap_fixed(v) = v isa Union{Number, String, Char, Symbol, Nothing, Type} || isbits(v) ||
              (v isa Tuple && all(ap_fixed, v)) || (v isa Function && Base.issingletontype(typeof(v)))

function ap_module(root, path)
    m = root
    for s in path
        m = getfield(m, Symbol(s))::Module
    end
    return m
end

function ap_resolve(root, consts)
    mod = ap_module(root, AP_PATH)
    isdefined(mod, Symbol(AP_NAME)) || ap_stop("$AP_NAME is not defined after the file was loaded")
    fn = getfield(mod, Symbol(AP_NAME))
    (fn isa Function && parentmodule(fn) === mod) ||
        ap_stop("$AP_NAME is not a function of the file's own module (a method added to a function of another module)")
    ms = collect(methods(fn))
    length(ms) == 1 || ap_stop("$AP_NAME has $(length(ms)) methods: a function with several methods is not tested")
    sig = ms[1].sig
    sig isa DataType || ap_stop("$AP_NAME has type parameters")
    types = Any[sig.parameters[2:end]...]
    length(types) == length(AP_KINDS) || ap_stop("the parameters of $AP_NAME are not the ones read")
    for (T, k, p) in zip(types, AP_KINDS, AP_PARAMS)
        ap_kind(T) == k || ap_stop("the type of $p is $T in this file, for which the inputs were not made")
    end
    watched = Any[]
    for (path, n) in consts
        m = ap_module(root, path)
        isdefined(m, n) || continue
        v = getfield(m, n)
        ap_fixed(v) && continue
        copyof = try deepcopy(v) catch; ap_unsafe("a const bound to a mutable value that cannot be copied ($n)") end
        isequal(copyof, v) || ap_unsafe("a const bound to a mutable value that cannot be compared ($n): state kept between calls")
        push!(watched, (m, n, copyof))
    end
    return fn, types, watched
end

function ap_unchanged(watched)
    for (m, n, copyof) in watched
        isequal(copyof, getfield(m, n)) ||
            ap_stop("the const $n was changed by a call: the function keeps state between calls, so no input stands alone")
    end
end

# ---------------------------------------------------------------- the exact view the clauses read
struct ApNoValue <: Exception
    why::String
end
struct ApOpaque
    what::String
end
ap_view(x::Bool) = x
ap_view(x::Integer) = BigInt(x)
ap_view(x::AbstractFloat) = isfinite(x) ? Rational{BigInt}(x) : Float64(x)
ap_view(x::Rational) = Rational{BigInt}(x)
ap_view(x::AbstractString) = String(x)
ap_view(x::AbstractChar) = string(x)
ap_view(x::Union{AbstractVector, Tuple}) = Any[ap_view(y) for y in x]
ap_view(x) = ApOpaque(string(typeof(x)))

ap_fl(x::Float64) = Rational{BigInt}(x)
ap_b(v) = v isa Bool ? v : throw(ApNoValue("a condition that is not true or false"))
ap_num(x) = x isa Bool ? BigInt(x) : x isa Real ? x : throw(ApNoValue("not a number"))
ap_int(x) = x isa BigInt ? x : (x isa Integer && !(x isa Bool)) ? BigInt(x) : throw(ApNoValue("not an integer"))
function ap_add(a, b)
    a isa String && b isa String && return a * b
    a isa Vector && b isa Vector && return vcat(a, b)
    return ap_num(a) + ap_num(b)
end
ap_sub(a, b) = ap_num(a) - ap_num(b)
ap_mul(a, b) = ap_num(a) * ap_num(b)
ap_neg(a) = -ap_num(a)
ap_abs(a) = abs(ap_num(a))
function ap_eq(a, b)
    (a isa ApOpaque || b isa ApOpaque) && throw(ApNoValue("a value the clause language cannot read"))
    if a isa Vector && b isa Vector
        length(a) == length(b) || return false
        for i in eachindex(a)
            ap_eq(a[i], b[i]) || return false
        end
        return true
    end
    a isa String && b isa String && return a == b
    (a isa Real && b isa Real) && return ap_num(a) == ap_num(b)
    return false
end
function ap_lt(a, b)
    a isa String && b isa String && return a < b
    return ap_num(a) < ap_num(b)
end
function ap_le(a, b)
    a isa String && b isa String && return a <= b
    return ap_num(a) <= ap_num(b)
end
function ap_len(x)
    (x isa String || x isa Vector) || throw(ApNoValue("no length"))
    return BigInt(length(x))
end
function ap_idx(x, i)
    # clause index i (0-based) is Julia index i + 1
    i = ap_int(i)
    (x isa String || x isa Vector) || throw(ApNoValue("not indexable"))
    (0 <= i < length(x)) || throw(ApNoValue("index out of range"))
    return x isa String ? string(collect(x)[Int(i) + 1]) : x[Int(i) + 1]
end
function ap_range(lo, hi, f, every)
    k = ap_int(lo)
    hi = ap_int(hi)
    while k < hi
        f(k) == every || return !every
        k += 1
    end
    return every
end
function ap_each(xs, f, every)
    items = xs isa Vector ? xs : xs isa String ? Any[string(c) for c in xs] : throw(ApNoValue("not a sequence"))
    for x in items
        f(x) == every || return !every
    end
    return every
end
function ap_div2(a, b)
    a = ap_num(a)
    b = ap_num(b)
    b == 0 && throw(ApNoValue("division by zero"))
    return a, b
end
ap_fdiv(a, b) = fld(ap_div2(a, b)...)
ap_fmod(a, b) = mod(ap_div2(a, b)...)
function ap_tdiv(a, b)
    a, b = ap_int(a), ap_int(b)
    b == 0 && throw(ApNoValue("division by zero"))
    return div(a, b)
end
function ap_rem(a, b)
    a, b = ap_int(a), ap_int(b)
    b == 0 && throw(ApNoValue("division by zero"))
    return rem(a, b)
end
function ap_pick(f, a)
    items = length(a) == 1 && a[1] isa Vector ? a[1] : collect(Any, a)
    isempty(items) && throw(ApNoValue("of nothing"))
    return f(Any[ap_num(x) for x in items])
end
ap_min(a...) = ap_pick(minimum, a)
ap_max(a...) = ap_pick(maximum, a)

# ---------------------------------------------------------------- cases, results, the answer
function ap_conv(T, e)
    if T === Bool
        e isa Bool && return e
    elseif T === Int64 || T === Int32
        (e isa Integer && !(e isa Bool)) && return T(e)
    elseif T === Float64
        e isa Float64 && return e
        (e isa Integer && !(e isa Bool)) && return Float64(e)
    elseif T === String
        e isa String && return e
    elseif T isa DataType && T.name === Base.typename(Array)
        if e isa Expr && e.head === :vect
            E = T.parameters[1]
            out = Vector{E}(undef, length(e.args))
            for (i, a) in enumerate(e.args)
                out[i] = ap_conv(E, a)
            end
            return out
        end
    end
    throw(ArgumentError("no value of $T"))
end

function ap_case(types, line)
    e = Meta.parse(line)
    (e isa Expr && e.head === :tuple && length(e.args) == length(types)) || error("a case that is not a tuple")
    return Any[ap_conv(T, a) for (T, a) in zip(types, e.args)]
end

function ap_show(x)
    s = try
        sprint(show, x; context = :limit => true)
    catch
        "a value that cannot be shown"
    end
    return length(s) > 300 ? first(s, 300) * "..." : s
end

function ap_js(s)
    io = IOBuffer()
    print(io, '"')
    for c in s
        if c == '"' || c == '\\'
            print(io, '\\', c)
        elseif ' ' <= c <= '~'
            print(io, c)
        else
            cp = isvalid(c) ? UInt32(c) : 0x0000fffd
            if cp > 0xffff
                cp -= 0x10000
                print(io, "\\u", string(0xd800 + (cp >> 10), base = 16, pad = 4), "\\u", string(0xdc00 + (cp & 0x3ff), base = 16, pad = 4))
            else
                print(io, "\\u", string(cp, base = 16, pad = 4))
            end
        end
    end
    print(io, '"')
    return String(take!(io))
end

const AP_FAULTS = Union{BoundsError, DivideError, InexactError, MethodError, UndefVarError, StackOverflowError, KeyError,
                        OverflowError, TypeError, UndefRefError, StringIndexError, DimensionMismatch, AssertionError}

function ap_own()       # was the exception being handled thrown by a `throw` in the user's file?
    st = try
        stacktrace(catch_backtrace())
    catch
        return false
    end
    return !isempty(st) && basename(String(st[1].file)) == AP_FILE
end

function ap_fault(e)    # the text of a failure, or nothing when the function declined the input
    if e isa ArgumentError || e isa DomainError
        ap_own() && return nothing
    elseif !(e isa AP_FAULTS)
        return nothing
    end
    text = e isa StackOverflowError ? "StackOverflowError" : try
        split(sprint(showerror, e), '\n')[1]
    catch
        string(typeof(e))
    end
    startswith(text, string(nameof(typeof(e)))) || (text = string(nameof(typeof(e))) * ": " * text)
    e isa BoundsError && (text *= " (a Julia index, 1-based: the clause language's xs[k] is Julia's xs[k+1])")
    (e isa ArgumentError || e isa DomainError) && (text *= " (thrown by library code, not by the function's own throw)")
    return "raises " * first(text, 300)
end

function ap_answer(ran, fail, held, watched)
    ap_unchanged(watched)
    f = fail === nothing ? "null" :
        "{\"case\": $(fail[1]), \"clause\": $(fail[2]), \"outcome\": $(ap_js(fail[3]))}"
    println(AP_OUT, "\n{\"ran\": $ran, \"failure\": $f, \"held\": [$(join(held, ", "))]}")
    flush(AP_OUT)
    exit(0)
end

function ap_run(fn, types, watched, lines)
    ne = length(AP_ENSURES)
    held = zeros(Int, ne)
    ran = 0
    declined = 0
    last = ""
    for (i, line) in enumerate(lines)
        ran >= AP_WANTED && break
        args = try
            ap_case(types, line)
        catch
            ap_stop("the input $(first(line, 120)) does not fit the parameter types of $AP_NAME")
        end
        old = Any[ap_view(a) for a in args]
        ok = try
            ap_requires(old, old)
        catch
            false
        end
        ok || continue
        local result
        try
            result = fn(args...)
        catch e
            why = ap_fault(e)
            if why === nothing
                declined += 1
                last = string(nameof(typeof(e)))
                continue
            end
            ap_answer(ran + 1, (i - 1, -1, why), held, watched)
        end
        ran += 1
        cur = Any[ap_view(a) for a in args]
        res = ap_view(result)
        for j in 1:ne
            v = try
                AP_ENSURES[j](cur, old, res)
            catch
                nothing             # no value on this input: neither held nor failed
            end
            if v === true
                held[j] += 1
            elseif v === false
                note = AP_INDEXED[j] ? " (the clause's 0-based xs[k] was read as Julia's xs[k+1])" : ""
                ap_answer(ran, (i - 1, j - 1, ap_show(result) * note), held, watched)
            end
        end
    end
    if ran == 0 && declined > 0
        ap_stop("the function threw $last, declining every input that satisfies the requires clauses")
    end
    ap_answer(ran, nothing, held, watched)
end

function ap_source()
    rows = split(read(@__FILE__, String), '\n')
    src = join((r[4:end] for r in rows[1:AP_NSRC]), "\n")
    cases = String[r[4:end] for r in rows[AP_NSRC + 1:AP_NSRC + AP_NCASES]]
    return src, cases
end

function ap_check(src)
    tree = try
        Meta.parseall(src; filename = AP_FILE)
    catch e
        ap_stop("Julia could not parse the file: " * sprint(showerror, e))
    end
    defs = NamedTuple[]
    consts = Tuple{Vector{String}, Symbol}[]
    ap_top(tree, String[], defs, consts)
    ap_target(defs)
    return consts
end

function ap_load(root, src)
    try
        Base.include_string(root, src, AP_FILE)
    catch e
        ap_stop("the file could not be loaded: " * split(sprint(showerror, e), '\n')[1])
    end
    nothing
end
'''

    MAIN = r'''
const AP_SRC, AP_LINES = ap_source()
const AP_CONSTS = ap_check(AP_SRC)              # nothing of the file has been evaluated yet
redirect_stdout(devnull)                        # what the file prints is not the answer
const ApUser = Module(:ApUser)
ap_load(ApUser, AP_SRC)
const AP_FN, AP_TYPES, AP_WATCHED = ap_resolve(ApUser, AP_CONSTS)
ap_run(AP_FN, AP_TYPES, AP_WATCHED, AP_LINES)
'''

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        try:
            source.encode("utf-8")
        except UnicodeEncodeError:
            raise Unreadable("the file is not text")
        rows = source.split("\n")
        lines = []
        for case in cases:
            row = "(%s)" % "".join(self.literal(v, k) + ", " for v, k in zip(case, kinds))
            if "\n" in row or "\r" in row:
                raise Unreadable("an input that is not one line")
            lines.append(row)
        strings = lambda xs: "String[%s]" % ", ".join(julia_string(x) for x in xs)
        config = "\n".join([
            "const AP_NSRC = %d" % len(rows), "const AP_NCASES = %d" % len(lines),
            "const AP_NAME = %s" % julia_string(fn["name"]), "const AP_PATH = %s" % strings(fn.get("path") or []),
            "const AP_LINE = %d" % fn["line"], "const AP_PARAMS = %s" % strings(params),
            "const AP_KINDS = %s" % strings(kinds), "const AP_WANTED = %d" % WANTED,
            "const AP_INDEXED = Bool[%s]" % ", ".join("true" if "ap_idx(" in c else "false" for c in ensures)])
        clauses = "ap_requires(ap_v, ap_o) = %s\nconst AP_ENSURES = Function[\n%s]\n" % (
            " && ".join("ap_b(%s)" % r for r in requires) or "true",
            "".join("    (ap_v, ap_o, ap_res) -> ap_b(%s),\n" % c for c in ensures))
        return "".join("#S|%s\n" % r for r in rows) + "".join("#C|%s\n" % r for r in lines) + "\n".join(
            [config, self.PRELUDE, clauses, self.MAIN])

    def command(self, path, work):
        from ..backends import find_tool
        # -O0: the same semantics with less time spent compiling (1.0 s a function instead of 1.5 s measured);
        # the code is still compiled, not interpreted
        return [([find_tool("julia") or "julia", "--startup-file=no", "--history-file=no", "--color=no", "--check-bounds=yes",
                  "--depwarn=no", "--threads=1", "-O0", path], 60)]

    def environment(self, work):
        from ..backends import find_tool
        env = dict(os.environ)
        for key in [k for k in env if k.startswith("JULIA_")]:
            del env[key]
        work = os.path.realpath(work)
        depots = [os.path.join(work, "depot")]              # written, if anything is, and removed with the work folder
        exe = find_tool("julia")
        if exe:
            root = os.path.dirname(os.path.dirname(os.path.realpath(exe)))
            # the install's own depot (kept empty: no packages) and the release's bundled one, both only read
            for d in (os.path.join(os.path.dirname(root), "depot"), os.path.join(root, "local", "share", "julia"),
                      os.path.join(root, "share", "julia")):
                if os.path.isdir(d):
                    depots.append(d)
        env.update({"JULIA_DEPOT_PATH": os.pathsep.join(depots), "JULIA_HISTORY": os.path.join(work, "history"),
                    "JULIA_PKG_OFFLINE": "true", "JULIA_LOAD_PATH": "@stdlib", "JULIA_NUM_THREADS": "1",
                    "JULIA_PKG_PRECOMPILE_AUTO": "0"})
        return env


LANGUAGE = Julia()
