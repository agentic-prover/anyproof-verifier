r"""R, tested against its contract (no proof method here).

R has no type declarations, so the kinds of the parameters and of the result are read from
roxygen-style lines in the comment directly above the function, under the contract lines:

    # requires: lo <= hi
    # ensures: result >= lo && result <= hi
    #' @param x integer
    #' @param lo integer
    #' @param hi integer
    #' @return integer
    clamp <- function(x, lo, hi) { ... }

`integer` -> int (32-bit), `numeric` or `double` -> float, `character` -> str, `logical` -> bool,
`T[]` -> list of T: an atomic vector, or an R list when T is itself `U[]`. The type is the first
word after the name; prose such as "integer vector" is not a type. Tested are
`name <- function(...)` and `name = function(...)` (also `\(...)`) that start in the first column.
A parameter without a type, with a default value or `...` is unsupported, with the reason. So is
a function without `#' @return`: in R a number is a vector of length 1, and only the declaration
says whether the result is `5` or the list `[5]`.

How a run is made, and who evaluates what
-----------------------------------------
No clause is evaluated by R (its integers are 32-bit, and larger numbers silently become doubles).

1. `harness` keeps the generated cases that satisfy every `requires` clause, evaluated by Python
   with exact numbers, and writes them as R literals (doubles in hexadecimal).
2. `run` (Python, in the step `command` starts) writes the user's file unchanged next to a small R
   program. That program parses the file, checks what it uses (below), calls the real function once
   per case and prints one JSON line per call: integers in decimal, doubles with `sprintf("%a")`,
   strings as UTF-8 bytes, and the storage type of each, so nothing is rounded or guessed.
3. `run` evaluates the `ensures` clauses on those values with the evaluator of the Lua plug-in:
   integers are Python integers, a finite double is the exact fraction it stands for.

Clauses count from 0: `xs[k]` in a clause is R's `xs[k+1]`. A clause that has no value on an input
(an index out of range, a division by zero, arithmetic on infinity) is neither held nor failed.
R passes values, so an argument never changes and `old(x)` is `x`.

What is a failure (clause -1)
-----------------------------
- A result that is not a value of the declared kind: NA (also inside a vector), NaN, NULL for a single
  value (for a vector NULL is the empty vector, as `c()` gives), another length than 1 for a single value, another type, or a number that is not whole for `integer`. A
  double that IS whole is accepted for `integer`, with its exact value: `x + 1` is a double in R.
  A matrix, factor or other classed object has no value in a clause; it is not judged.
- An error raised by R or by a library function: subscript out of bounds, a condition of length
  above 1, a non-numeric operand, infinite recursion, `stopifnot`, `match.arg`.
The warnings "NAs introduced by ..." and "NAs produced by integer overflow" are not failures by
themselves, since the function may go on to handle the NA; an NA that reaches the result is one, and
the outcome then names the warning. In R 4.6 `sum` of integers does not overflow: beyond 32 bits it is a double.
Declining is `stop(...)` called by the file's own code. The rule: a calling handler looks at the
call stack where the error is signalled; the error is declining exactly when the raising frame is
base R's `stop` and the function that called `stop` was defined in the user's file. An error the
file catches and raises again with `stop(e)` therefore counts as declining.
Infinite recursion is told from deep recursion by counting. R's default limit is 5000 nested
expressions, and how many calls fit in it depends on whether the code was compiled. The test process
has a higher limit; running into it is a failure only when more than 5000 function calls were open,
which no R with default settings allows. (A recursion a little deeper than 5000 calls that ends
before the higher limit is therefore not reported.)
Every failure is run again alone in a new R process before it is reported.

What is not run
---------------
Files with `library`, files, network, system, `eval`/`parse`, `Sys.*`, random functions, `<<-`,
`assign`, `options` and the like (`refuse`), and files with top-level statements other than
function definitions and constants. The function runs in an environment that holds the file's own
definitions and a list of pure functions of base R and stats (`ALLOWED`) and has no parent: a
function that uses another name of R is refused with that name, and one that uses a name nobody
defines (it may come from another file or package) is "not tested", not a failure. `print`, `cat`
and `message` are replaced by functions that write nothing. Strings are UTF-8 and ordered by code
point (the C collation), whatever the locale of the user.
"""
import ast
import json
import math
import os
import re
import subprocess
import sys

from ..langtest import Language, Unreadable
from .lua import NoValue, Opaque, check, evaluate, identical, truth
from .. import procs

WANTED = 200
LIMIT = 25          # seconds for one R process
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

# what a tested function may use: no effects, no state, no access to environments or code
ALLOWED = """
{ ( if for while repeat break next return function <- = [ [[ $ [<- [[<- $<- + - * / ^ %% %/% %*% %in% %o% %||% == != < <= > >=
! & && | || : c list vector integer numeric double character logical complex raw length length<- names names<- setNames unname
is.null is.na is.nan is.finite is.infinite is.numeric is.integer is.double is.character is.logical is.function is.list
is.vector is.atomic is.element is.factor is.matrix is.array is.na<- as.integer as.numeric as.double as.character as.logical
as.vector as.list as.complex unlist relist typeof mode storage.mode class class<- oldClass unclass inherits structure attr
attr<- attributes levels levels<- nlevels factor as.factor droplevels identical all.equal isTRUE isFALSE xor any all which
which.min which.max ifelse switch abs sign sqrt exp log log2 log10 log1p expm1 sin cos tan asin acos atan atan2 sinh cosh
tanh floor ceiling trunc round signif max min pmax pmin range sum prod mean median var sd cor quantile cumsum cumprod cummax
cummin diff outer crossprod tcrossprod det solve diag diag<- t choose factorial gamma lgamma beta lbeta bitwAnd bitwOr bitwXor
bitwNot bitwShiftL bitwShiftR strtoi rev sort sort.int order rank unique duplicated anyDuplicated anyNA rle inverse.rle
tabulate table cut findInterval split unsplit tapply aggregate union intersect setdiff setequal match match.arg seq seq.int
seq_len seq_along rep rep.int rep_len append head tail matrix array dim dim<- nrow ncol NROW NCOL rownames colnames
rownames<- colnames<- dimnames dimnames<- rbind cbind apply sweep scale aperm rowSums colSums rowMeans colMeans row col
upper.tri lower.tri max.col lapply sapply vapply mapply Map Filter Reduce Position Find rapply do.call match.fun Recall
Negate Vectorize identity invisible paste paste0 nchar substr substring substr<- strsplit sub gsub regexpr gregexpr
regmatches grepl grep startsWith endsWith toupper tolower casefold chartr trimws sprintf format formatC prettyNum toString
strrep rev.default utf8ToInt intToUtf8 charToRaw rawToChar as.raw rawToBits intToBits packBits make.unique make.names
expand.grid combn mapply arrayInd nargs missing on.exit stop warning suppressWarnings suppressMessages stopifnot tryCatch
try conditionMessage simpleError simpleCondition simpleWarning Re Im Mod Arg Conj polyroot zapsmall convolve
T F pi LETTERS letters month.name month.abb .Machine print cat message
"""


# ------------------------------------------------------------------ values

class Wrong(Exception):
    """The result is not a value of the declared kind."""


NAMES = {"int": "integer", "dbl": "numeric", "str": "character", "lgl": "logical", "list": "list"}
STORED = {"int": ("int", "dbl"), "float": ("dbl", "int"), "str": ("str",), "bool": ("lgl",)}


def kind_word(kind):
    return {"int": "integer", "float": "numeric", "bool": "logical", "str": "character"}.get(kind) or kind_word(kind[5:]) + "[]"


def number_text(s):
    return {"NaN": math.nan, "Inf": math.inf, "-Inf": -math.inf}[s] if s in ("NaN", "Inf", "-Inf") else float.fromhex(s)


def element(v, t, kind):
    """One element of an atomic vector as a value of a scalar kind."""
    if v is None or v == "NA" and t == "dbl":
        raise Wrong("NA")
    if t == "str":
        try:
            return bytes.fromhex(v).decode("utf-8")
        except UnicodeDecodeError:
            return Opaque("a string that is not UTF-8 text")
    if t == "dbl":
        x = number_text(v)
        if math.isnan(x):
            raise Wrong("NaN")
        if kind == "int":
            if math.isinf(x) or x != int(x):
                raise Wrong("a number that is not whole")
            return int(x)
        return x
    return v


def value(e, kind):
    """A printed R value as a value of the declared kind. Raises Wrong when it is not one."""
    if e["t"] == "x":
        return Opaque(e["v"])
    if e["t"] == "null":
        if kind.startswith("list:"):
            return []           # NULL is what c() gives: R's own vector without elements
        raise Wrong("NULL")
    if kind.startswith("list:list:"):
        if e["t"] != "list":
            raise Wrong("a %s vector, not a list" % NAMES[e["t"]])
        return [value(x, kind[5:]) for x in e["v"]]
    scalar = kind[5:] if kind.startswith("list:") else kind
    if e["t"] not in STORED[scalar]:
        raise Wrong("a list" if e["t"] == "list" else "of type %s" % NAMES[e["t"]])
    if scalar != kind:
        return [element(v, e["t"], scalar) for v in e["v"]]
    if len(e["v"]) != 1:
        raise Wrong("a vector of length %d" % len(e["v"]))
    return element(e["v"][0], e["t"], scalar)


def show(e):
    """A printed R value for the outcome text."""
    t = e["t"]
    if t == "x":
        return e["v"]
    if t == "null":
        return "NULL"
    if t == "list":
        s = "list(%s)" % ", ".join(show(x) for x in e["v"])
        return s if len(s) <= 300 else s[:300] + "..."
    out = []
    for v in e["v"][:60]:
        if v is None or v == "NA" and t == "dbl":
            out.append("NA")
        elif t == "lgl":
            out.append("TRUE" if v else "FALSE")
        elif t == "str":
            out.append(json.dumps(bytes.fromhex(v).decode("utf-8", "replace")))
        elif t == "dbl":
            x = number_text(v)
            out.append(v if math.isnan(x) or math.isinf(x) else str(int(x)) if x == int(x) and abs(x) < 1e15 else repr(x))
        else:
            out.append(str(v))
    if not out:
        return "%s(0)" % NAMES[t]
    return out[0] if len(e["v"]) == 1 else "c(%s%s)" % (", ".join(out), ", ..." if len(e["v"]) > 60 else "")


# ------------------------------------------------------------------ the run step

def stack_room():
    """The C stack one R process gets, in bytes."""
    try:
        import resource
        hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
        return 512 << 20 if hard == resource.RLIM_INFINITY else min(512 << 20, hard)
    except Exception:
        return 8 << 20


def rscript(binary, work, only=None):
    """The JSON lines of one R process, or a refusal text."""
    room = stack_room()
    # with a large stack R does not watch the C stack, so the nesting limit must end the recursion first
    nesting = max(5000, min(60000, room // 8192))
    def limit():
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
        except Exception:
            pass
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_STACK, (room, resource.getrlimit(resource.RLIMIT_STACK)[1]))
        except Exception:
            pass
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))       # no file is written, whatever runs
        except Exception:
            pass
    argv = [binary, "--vanilla", "--max-ppsize=500000", os.path.join(work, "program.R"), os.path.join(work, "source.R"), str(-1 if only is None else only),
            str(nesting)]
    # the byte-code compiler changes no result; for 200 short calls it costs more than it saves
    env = dict(os.environ, R_ENABLE_JIT="0")
    try:
        r = procs.call(argv, capture_output=True, timeout=LIMIT, stdin=subprocess.DEVNULL, cwd=work, env=env,
                           preexec_fn=limit if os.name == "posix" else None)
    except subprocess.TimeoutExpired:
        return None, "the calls did not finish in %d seconds" % LIMIT
    rows = [json.loads(x) for x in r.stdout.decode("utf-8", "replace").split("\n") if x.startswith("{")]
    told = [x for x in rows if "stop" in x]
    if told:
        return None, bytes.fromhex(told[-1]["stop"]).decode("utf-8", "replace")
    if r.returncode != 0 or not rows or "end" not in rows[-1]:
        err = [x for x in r.stderr.decode("utf-8", "replace").split("\n") if x.strip()]
        return None, "the R program failed: %s" % (err[-1][:200] if err else "no message")
    return rows[:-1], None


def judge(row, meta, trees):
    """("fail", clause, outcome) | ("declined",) | ("ok", [clause j evaluated]) | ("stop", why)"""
    case, kinds = meta["cases"][str(row["i"])], meta["kinds"]
    try:
        got = [value(e, k) for e, k in zip(row["in"], kinds)]
    except Wrong:
        got = None
    if got is None or len(got) != len(case) or not identical(got, case):
        return ("stop", "the arguments R received are not the generated ones (case %d)" % row["i"])
    text = bytes.fromhex(row.get("msg", "")).decode("utf-8", "replace")
    if row["st"] == "declined":
        return ("declined",)
    if row["st"] == "mem":
        return ("stop", "a call ran out of memory")
    if row["st"] == "unknown":
        return ("stop", "an error could not be attributed to the function: %s" % text[:160])
    if row["st"] == "err":
        return ("fail", -1, ("raises an error: %s" % text)[:300])
    warned = bytes.fromhex(row.get("warn", "")).decode("utf-8", "replace")
    also = " (warning: %s)" % warned[:120] if warned else ""
    try:
        result = value(row["r"], meta["ret"])
    except Wrong as why:
        shown = show(row["r"])
        return ("fail", -1, "returns %s%s, where #' @return %s is declared%s" % (
            shown, "" if str(why) in shown else ", " + str(why), kind_word(meta["ret"]), also))
    now = dict(zip(meta["params"], case))
    env = {"now": now, "old": now, "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            ok = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(False)
            continue
        if not ok:
            note = " (clauses count from 0: xs[k] in the clause is xs[k+1] in R)" if any(
                isinstance(x, ast.Subscript) for x in ast.walk(tree)) else ""
            return ("fail", j, show(row["r"]) + note + also)
        seen.append(True)
    return ("ok", seen)


def run(path, binary):
    """Writes and runs the R program, evaluates the ensures clauses, prints the one JSON line."""
    def stop(why):
        sys.stderr.write("not tested: %s\n" % re.sub(r"\s+", " ", why))
        return 3
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work = os.path.dirname(os.path.abspath(path))
    for name in ("source", "program"):
        with open(os.path.join(work, name + ".R"), "w", encoding="utf-8", newline="") as fh:
            fh.write(meta[name])
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    rows, why = rscript(binary, work)
    if rows is None:
        return stop(why)
    ran, last, held = 0, None, [0] * len(trees)
    for row in rows:
        got = judge(row, meta, trees)
        if got[0] == "stop":
            return stop(got[1])
        if got[0] == "declined":
            last = bytes.fromhex(row.get("msg", "")).decode("utf-8", "replace")
            continue
        if got[0] == "fail":
            again, why = rscript(binary, work, row["i"])
            second = judge(again[0], meta, trees) if again and len(again) == 1 else None
            if not second or second[:2] != got[:2]:
                return stop("a failure was not repeated when its input was run alone in a new process")
            print(json.dumps({"ran": ran + 1, "failure": {"case": row["i"], "clause": got[1], "outcome": got[2]}, "held": held}))
            return 0
        ran += 1
        for j, ok in enumerate(got[1]):
            held[j] += 1 if ok else 0
    if ran == 0 and last is not None:
        return stop("the function called stop() itself (%s) on every input that satisfies the requires clauses" % (last or "no message")[:80])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


# ------------------------------------------------------------------ the plug-in

FUNCTION = re.compile(r"^([A-Za-z]|\.(?=[A-Za-z._]))([\w.]*)[ \t]*(?:<-|=)[ \t\n]*(?:function\b|\\)[ \t\n]*(?=\()", re.M)
IDENT = re.compile(r"^(?:[A-Za-z]|\.(?![0-9]))[\w.]*$")
QUOTED = re.compile(r"""'(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|#[^\n]*""", re.S)


def parameters(text, at):
    """The parts of the parameter list that opens at `at`, or None when it does not close."""
    parts, depth, begin, i = [], 0, at + 1, at
    while i < len(text):
        c = text[i]
        if c in "'\"#":
            m = QUOTED.match(text, i)
            if not m:
                return None
            i = m.end()
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if depth == 0 or c == "," and depth == 1:
            parts.append(re.sub(r"#[^\n]*", "", text[begin:i]).strip())
            begin = i + 1
            if depth == 0:
                return [p for p in parts if p]
        i += 1
    return None


def r_string(s):
    out = []
    for c in s:
        n = ord(c)
        if n == 0 or 0xD800 <= n < 0xE000:
            raise Unreadable("a string R cannot hold")
        out.append(c if 32 <= n < 127 and c not in '"\\' else "\\U{%X}" % n)
    return '"%s"' % "".join(out)


def words(*names):
    """A pattern for a call of one of these functions."""
    return r"(?<![\w.$@])(?:%s)\s*\(" % "|".join(names)


class R(Language):
    name = "r"
    suffixes = (".r",)
    needs = ("Rscript",)
    file = "unit.json"
    int_range = (-(2 ** 31) + 1, 2 ** 31 - 1)       # the pattern of -2^31 is NA
    # Nothing that reaches outside the function, is random or keeps state is run on generated inputs.
    # The patterns are text: one in a comment or a string refuses the file too. What they miss is
    # caught by the list of allowed names when the R program reads the file.
    refuse = (
        words("library", "require", r"requireNamespace", "loadNamespace", "attachNamespace", "attach", "source", r"sys\.source"),
        r"(?<![\w.])[A-Za-z][\w.]*:::?[A-Za-z.]", r"(?<![\w.])Sys\.\w+",
        words("system2?", "shell", r"shell\.exec", "pipe", "socketConnection", "url", "gzfile", "bzfile", "xzfile", "fifo", "file"),
        words(r"file\.\w+", r"dir\.\w+", r"list\.files", "unlink", "tempfile", "tempdir", "getwd", "setwd", r"download\.file"),
        words("readLines", "writeLines", "readline", "readRDS", "saveRDS", "load", "save", "scan", "sink", "dput", "dget", "dump",
              r"read\.\w+", r"write(?:\.\w+)?", "readBin", "writeBin", "readChar", "writeChar"),
        words("eval", "evalq", r"eval\.parent", "parse", "str2lang", "str2expression", "expression", "substitute", "quote", "bquote"),
        words("assign", "delayedAssign", "makeActiveBinding", "options", "environment", r"new\.env", "globalenv", r"parent\.\w+",
              r"as\.environment"),
        r"<<-", r"->>", r"\.Random\.seed\b", r"\.GlobalEnv\b",
        words(r"set\.seed", r"sample(?:\.int)?", "RNGkind",
              r"r(?:unif|norm|binom|pois|exp|gamma|beta|cauchy|chisq|geom|hyper|logis|lnorm|multinom|nbinom|signrank|t|f|weibull|wilcox)"),
        words(r"proc\.time", "date", "quit"), r"(?<![\w.])\.(?:Call|C|Fortran|External2?|Internal|Primitive)\s*\(", words(r"dyn\.load"),
    )
    KINDS = {"integer": "int", "numeric": "float", "double": "float", "character": "str", "logical": "bool"}

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        """Every definition that starts in the first column. That it really is, at that line, a
        function of the top level with exactly these parameters is checked again by R's parser."""
        out = []
        for m in FUNCTION.finditer(text):
            listed = parameters(text, m.end())
            notes = self.annotations(text, m.start())
            params = []
            if listed is None:
                params.append(("the parameters (the list was not understood)", None))
            for part in listed or []:
                name = part.split("=")[0].strip()
                if part == "...":
                    params.append(("... (variadic arguments)", None))
                elif "=" in part:
                    params.append(("%s (a parameter with a default value)" % name, None))
                elif not IDENT.match(part):
                    params.append(("a parameter that is not a plain name", None))
                elif part in ("result", "old", "len"):
                    params.append(("%s (the name has a meaning in clauses)" % part, None))
                elif part not in notes["params"]:
                    params.append(("%s (declare its type with #' @param %s integer)" % (part, part), None))
                else:
                    params.append((part, notes["params"][part]))
            if not notes["ret"] or not self.kind(notes["ret"]):
                params.append(("the result (declare it with a line such as #' @return integer)", None))
            out.append({"name": m.group(1) + m.group(2), "line": text.count("\n", 0, m.start()) + 1, "params": params, "ret": notes["ret"]})
        return out

    @staticmethod
    def annotations(text, at):
        """`#' @param name type` and `#' @return type` in the comment lines directly above. Two
        declarations of one thing, or prose that goes on about the type, is no type."""
        lead = text[:at].split("\n")[:-1]
        params, ret = {}, None
        prose = lambda t, after: "%s %s" % (t, after) if after in ("vector", "vectors", "list", "lists", "matrix", "array", "or") else t
        while lead and re.match(r"^\s*#", lead[-1]):
            row = lead.pop()
            m = re.match(r"^\s*#+'?\s*@param\s+([\w.]+)\s+(\S+)(?:\s+(\w+))?", row)
            if m:
                params[m.group(1)] = "declared twice" if m.group(1) in params else prose(m.group(2), m.group(3))
            m = re.match(r"^\s*#+'?\s*@returns?\s+(\S+)(?:\s+(\w+))?", row)
            if m:
                ret = "declared twice" if ret else prose(m.group(1), m.group(2))
        return {"params": params, "ret": ret}

    def kind(self, t):
        t = t.strip()
        if t in self.KINDS:
            return self.KINDS[t]
        if t.endswith("[]"):
            inner = self.kind(t[:-2])
            return "list:" + inner if inner else None
        return None

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        if kind == "bool":
            if not isinstance(v, bool):
                raise Unreadable("a value that is not a boolean")
            return "TRUE" if v else "FALSE"
        if kind == "int":
            if type(v) is not int or not -(2 ** 31) < v < 2 ** 31:
                raise Unreadable("a value that is not an R integer")
            return "%dL" % v
        if kind == "float":
            if type(v) not in (int, float) or not math.isfinite(v):
                raise Unreadable("a value that is not a finite number")
            return float(v).hex()           # R reads hexadecimal constants exactly
        if kind == "str":
            if not isinstance(v, str):
                raise Unreadable("a value that is not a string")
            return r_string(v)
        if not isinstance(v, list):
            raise Unreadable("a value that is not a list")
        items = [self.literal(x, kind[5:]) for x in v]
        if kind.startswith("list:list:"):
            return "list(%s)" % ", ".join(items)
        return "c(%s)" % ", ".join(items) if items else kind_word(kind[5:]) + "(0)"

    def expr(self, n, params, bound=(), old=False):
        """Clauses are not printed as R: one that `evaluate` knows is handed on as text."""
        check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    PROGRAM = r"""
ap_args <- commandArgs(trailingOnly = TRUE)
options(warn = 0, digits = 15, keep.source = TRUE, expressions = as.integer(ap_args[3]))
ap_hex <- function(s) paste(as.character(charToRaw(enc2utf8(s))), collapse = "")
ap_out <- function(...) base::cat(..., "\n", sep = "")
ap_stop <- function(...) {
  ap_out('{"stop":"', ap_hex(paste0(...)), '"}')
  quit(save = "no", status = 0)
}
ap_join <- function(x) paste(x, collapse = ",")
ap_q <- function(x) if (length(x)) paste0('"', x, '"') else character(0)
ap_enc <- function(v, depth = 0L) {
  other <- function(what) paste0('{"t":"x","v":"', gsub('[^A-Za-z0-9 ._-]', "?", what), '"}')
  if (is.null(v)) return('{"t":"null"}')
  if (is.object(v)) return(other(paste("an object of class", class(v)[1])))
  if (!is.null(dim(v))) return(other("a matrix or array"))
  if (!(typeof(v) %in% c("integer", "double", "logical", "character", "list"))) return(other(paste("a value of type", typeof(v))))
  if (length(v) > 10000L) return(other("a vector of more than 10000 elements"))
  na <- function(s, gone) { s[gone] <- "null"; s }
  v <- unname(v)
  switch(typeof(v),
    integer = paste0('{"t":"int","v":[', ap_join(na(sprintf("%d", v), is.na(v))), "]}"),
    double = paste0('{"t":"dbl","v":[', ap_join(ap_q(sprintf("%a", v))), "]}"),
    logical = paste0('{"t":"lgl","v":[', ap_join(na(ifelse(v, "true", "false"), is.na(v))), "]}"),
    character = paste0('{"t":"str","v":[', ap_join(na(ap_q(vapply(v, function(s) if (is.na(s)) "" else ap_hex(s), "",
      USE.NAMES = FALSE)), is.na(v))), "]}"),
    list = if (depth > 6L) other("a list nested too deeply") else
      paste0('{"t":"list","v":[', ap_join(vapply(v, ap_enc, "", depth = depth + 1L)), "]}"))
}

# --- the environment the file runs in: the allowed names, and no parent
ap_store <- new.env(parent = emptyenv())
for (n in ap_allowed) if (exists(n, envir = globalenv())) base::assign(n, get(n, envir = globalenv()), envir = ap_store)
ap_quiet <- function(...) { list(...); invisible(NULL) }
base::assign("cat", ap_quiet, envir = ap_store)
base::assign("message", ap_quiet, envir = ap_store)
base::assign("print", function(x, ...) invisible(x), envir = ap_store)
ap_user <- new.env(parent = ap_store)

# --- reading the file
ap_exprs <- tryCatch(parse(file = ap_args[1], keep.source = TRUE, encoding = "UTF-8"),
  error = function(e) ap_stop("the file does not parse: ", conditionMessage(e)))
ap_lines <- vapply(attr(ap_exprs, "srcref"), function(r) as.integer(r)[1], 1L)
ap_empty <- function(e) identical(e, quote(expr = ))
ap_head <- function(e) if (is.symbol(e[[1]])) as.character(e[[1]]) else if (is.character(e[[1]])) e[[1]] else ""
ap_constant <- function(e, known) {
  if (is.numeric(e) || is.character(e) || is.logical(e) || is.null(e)) return(TRUE)
  if (is.symbol(e)) return(as.character(e) %in% c(known, "T", "F", "pi", "letters", "LETTERS"))
  is.call(e) && ap_head(e) %in% c("c", "list", "-", "+", "*", "/", "^", "%%", "%/%", ":", "(", "rep", "seq_len", "sqrt", "exp",
    "log", "integer", "numeric", "character", "logical", "as.integer") &&
    all(vapply(as.list(e)[-1], ap_constant, NA, known = known))
}
ap_tops <- list(); ap_at <- integer(0); ap_known <- character(0)
for (i in seq_along(ap_exprs)) {
  e <- ap_exprs[[i]]
  if (is.null(e) || is.character(e) || is.numeric(e) || is.logical(e)) next
  if (!(is.call(e) && ap_head(e) %in% c("<-", "=") && length(e) == 3L && (is.symbol(e[[2]]) || is.character(e[[2]]))))
    ap_stop("not run on generated inputs: line ", ap_lines[i], " is a top-level statement that is neither a function nor a constant")
  n <- as.character(e[[2]])
  if (is.call(e[[3]]) && ap_head(e[[3]]) == "function") { ap_tops[[n]] <- e[[3]]; ap_at[n] <- ap_lines[i]
    ap_known <- setdiff(ap_known, n) }
  else if (ap_constant(e[[3]], ap_known)) { ap_tops[[n]] <- NULL; ap_known <- c(ap_known, n) }
  else ap_stop("not run on generated inputs: line ", ap_lines[i], " is a top-level statement that is neither a function nor a constant")
  ap_why <- tryCatch({ eval(e, ap_user); NULL }, error = function(e) conditionMessage(e))
  if (!is.null(ap_why)) ap_stop("a top-level definition of the file raised: ", ap_why)
}
lockEnvironment(ap_user, bindings = TRUE)
ap_fn <- if (exists(ap_name, envir = ap_user, inherits = FALSE)) get(ap_name, envir = ap_user) else NULL
if (!is.function(ap_fn) || !identical(unname(ap_at[ap_name]), ap_line) || !identical(as.character(names(formals(ap_fn))), ap_params) ||
    !all(vapply(formals(ap_fn), ap_empty, NA)))
  ap_stop("the definition at line ", ap_line, " is not a function of the top level with exactly the parameters read")

# --- what the function uses, with the functions of the file it reaches
ap_target <- function(e) { while (is.call(e) && length(e) > 1L) e <- e[[2]]; if (is.symbol(e) || is.character(e)) as.character(e) else character(0) }
ap_bound <- function(e) {
  if (is.pairlist(e)) return(c(names(e), unlist(lapply(e, function(x) if (ap_empty(x)) NULL else ap_bound(x)))))
  if (!is.call(e)) return(character(0))
  h <- ap_head(e)
  own <- if (h %in% c("<-", "=") && length(e) == 3L) ap_target(e[[2]]) else if (h == "for") as.character(e[[2]]) else character(0)
  c(own, unlist(lapply(as.list(e), function(x) if (ap_empty(x)) NULL else ap_bound(x))))
}
ap_seen <- character(0); ap_locals <- character(0)
ap_visit <- function(name) {
  if (name %in% ap_seen) return(invisible())
  ap_seen <<- c(ap_seen, name)
  body <- ap_tops[[name]]
  bound <- ap_bound(body)
  ap_locals <<- c(ap_locals, bound)
  use <- function(n, head) {
    if (n %in% names(ap_tops)) ap_visit(n)
    if (n %in% bound || exists(n, envir = ap_user, inherits = FALSE)) return(invisible())
    if (n %in% ap_allowed && (head || !(n %in% c("do.call", "match.fun", "Recall")))) return(invisible())
    if (exists(n, envir = globalenv())) ap_stop("not run on generated inputs: the function uses ", n,
      ", which is not one of the functions of R known to be without effects")
  }
  walk <- function(e) {
    if (ap_empty(e)) return(invisible())
    if (is.symbol(e)) return(use(as.character(e), FALSE))
    if (is.pairlist(e)) { for (i in seq_along(e)) if (!ap_empty(e[[i]])) walk(e[[i]]); return(invisible()) }
    if (!is.call(e)) return(invisible())
    h <- ap_head(e)
    if (h == "") walk(e[[1]]) else use(h, TRUE)
    if (h == "function") { walk(e[[2]]); return(walk(e[[3]])) }
    if (h == "cat" && any(c("file", "append") %in% names(e))) ap_stop("not run on generated inputs: the function writes a file with cat")
    if (h %in% c("<-", "=") && length(e) == 3L) {
      t <- e[[2]]
      while (is.call(t)) { r <- ap_head(t); if (r != "") use(paste0(r, "<-"), TRUE); if (length(t) < 2L) break
        t <- t[[2]] }
    }
    if (h %in% c("$", "@")) return(walk(e[[2]]))
    for (i in seq_along(e)[-1]) if (!ap_empty(e[[i]])) walk(e[[i]])
  }
  walk(body)
}
ap_visit(ap_name)

# --- calling
ap_own <- function(f) {
  e <- if (is.function(f)) environment(f) else NULL
  while (!is.null(e) && !identical(e, emptyenv())) { if (identical(e, ap_user)) return(TRUE); e <- parent.env(e) }
  FALSE
}
ap_missing <- function(msg) {
  m <- regmatches(msg, regexec("could not find function [\"'\u201c\u2018]([^\"'\u201d\u2019]+)|object [\"'\u2018]([^\"'\u2019]+)[\"'\u2019](?: of mode [^ ]+ was)? not found", msg, perl = TRUE))[[1]]
  if (!length(m)) return(FALSE)
  !(paste0(m[-1], collapse = "") %in% ap_locals)
}
ap_raiser <- function(k, skip) { while (k > 0L && identical(sys.function(k), skip)) k <- k - 1L; k }
ap_call <- function(args) {
  class_ <- NULL; msg <- ""; warned <- ""
  res <- tryCatch(withCallingHandlers(list(v = do.call(ap_fn, args, quote = TRUE)),
    error = function(e) {
      if (inherits(e, "stackOverflowError")) {
        # R's default limit is 5000 nested expressions, so 5000 open calls fail in every default R
        class_ <<- if (sys.nframe() > 5100L) "err" else "unknown"
        msg <<- conditionMessage(e)
        return()
      }
      class_ <<- "unknown"                  # stays if this handler itself cannot finish
      msg <<- paste(as.character(conditionMessage(e)), collapse = " ")
      if (grepl("cannot allocate|memory exhausted", msg)) { class_ <<- "mem"; return() }
      k <- ap_raiser(sys.nframe() - 1L, .handleSimpleError)
      if (k > 0L && identical(sys.function(k), base::stop)) {
        p <- sys.parents()[k]
        if (p > 0L && ap_own(sys.function(p))) { class_ <<- "declined"; return() }
      }
      if (!ap_missing(msg)) class_ <<- "err"
    },
    warning = function(w) {
      text <- paste(as.character(conditionMessage(w)), collapse = " ")
      if (warned == "" && grepl("NAs introduced|NAs produced|integer overflow", text)) {
        said <- FALSE
        for (k in seq_len(sys.nframe() - 1L)) if (identical(sys.function(k), base::warning) &&
          sys.parents()[k] > 0L && ap_own(sys.function(sys.parents()[k]))) said <- TRUE
        if (!said) warned <<- text
      }
      tryInvokeRestart("muffleWarning")
    }), error = function(e) {
      if (is.null(class_)) { class_ <<- "unknown"; msg <<- paste(as.character(conditionMessage(e)), collapse = " ") }
      NULL
    })
  if (is.null(res)) list(st = class_, msg = msg) else list(st = "ok", v = res$v, warn = warned)
}
ap_only <- as.integer(ap_args[2]); ap_done <- 0L
for (case in ap_cases()) {
  if (ap_only >= 0L && case[[1]] != ap_only) next
  got <- ap_call(case[[2]])
  start <- paste0('{"i":', case[[1]], ',"in":[', ap_join(vapply(case[[2]], ap_enc, "")), '],"st":"', got$st, '"')
  if (got$st == "ok") {
    ap_out(start, ',"r":', ap_enc(got$v), ',"warn":"', ap_hex(got$warn), '"}')
    ap_done <- ap_done + 1L
  } else ap_out(start, ',"msg":"', ap_hex(substr(got$msg, 1L, 400L)), '"}')
  if (!(got$st %in% c("ok", "declined")) || ap_done >= ap_wanted) break
}
ap_out('{"end":1}')
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        trees = [ast.parse(t, mode="eval").body for t in requires]
        rows, kept = [], {}
        for i, case in enumerate(cases):
            try:
                row = "  list(%dL, list(%s))" % (i, ", ".join(self.literal(v, k) for v, k in zip(case, kinds)))
            except Unreadable:
                continue
            case = [self.as_kind(v, k) for v, k in zip(case, kinds)]
            env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
            try:
                if not all(truth(evaluate(t, env)) for t in trees):
                    continue
            except (NoValue, RecursionError):
                continue
            rows.append(row)
            kept[str(i)] = case
            if len(rows) >= WANTED * 3:
                break
        names = ", ".join(r_string(p) for p in params)
        head = "ap_name <- %s; ap_line <- %dL; ap_params <- c(character(0), %s); ap_wanted <- %dL\nap_allowed <- c(%s)\nap_cases <- function() list(\n%s)\n" % (
            r_string(fn["name"]), fn["line"], names or "character(0)", WANTED, ", ".join(r_string(n) for n in sorted(set(ALLOWED.split()))),
            ",\n".join(rows))
        return json.dumps({"params": params, "kinds": list(kinds), "ret": self.kind(fn["ret"]), "ensures": list(ensures),
                           "cases": kept, "source": source, "program": head + self.PROGRAM})

    def as_kind(self, v, kind):
        if kind == "float":
            return float(v)
        return [self.as_kind(x, kind[5:]) for x in v] if kind.startswith("list:") else v

    def command(self, path, work):
        from ..backends import find_tool
        start = "import sys; sys.path.insert(0, %r); from ap.engine.langplugins import r; sys.exit(r.run(sys.argv[1], sys.argv[2]))" % ROOT
        return [([sys.executable, "-I", "-c", start, path, find_tool("Rscript") or "Rscript"], 2 * LIMIT + 10)]

    def environment(self, work):
        env = {k: v for k, v in Language.environment(self, work).items() if not k.startswith(("R_", "LC_", "_R_"))}
        # texts in UTF-8, ordered by code point; messages in English; R's temporary folder in the test's own
        env.update(LANG="C", LC_CTYPE="en_US.UTF-8" if sys.platform == "darwin" else "C.UTF-8", LC_COLLATE="C", LANGUAGE="en",
                   TZ="UTC", TMPDIR=work)
        return env


LANGUAGE = R()
