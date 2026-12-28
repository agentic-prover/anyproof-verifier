"""F#, tested against its contract (no proof method here).

What is compiled. The user's file and a small harness file, by the F# compiler of the installed
.NET SDK run directly (`dotnet exec <sdk>/FSharp/fsc.dll`), against the SDK's reference
assemblies, optimised, unchecked arithmetic (the language default). No project, no restore, no
package cache. The user's file is compiled as it is except for: a file without a `module` or
`namespace` line gets one (a script has none), `[<EntryPoint>]` is blanked (only the last file of
a program may have one), and `private` in front of the tested function is blanked (the harness is
another file). None of these changes what a function computes.

What is called. A `let` function of a file, a namespace's module or a nested module, curried or
tupled, whose parameters are all annotated with `int`, `int64`, `bigint`, `bool`, `string`,
`float`, and `list`, `array`, `seq` or `ResizeArray` of these, nested. The call is written out in
the harness by the full name with arguments of exactly the declared types, so a signature that
was read wrongly does not compile. Generic, inline and function-typed parameters, members of
types and unannotated parameters are reported as unsupported.

Who evaluates the clauses. Python, not F#: the program only writes down arguments, result and
arguments after the call, every integer in full, and the evaluator of the Lua plug-in goes
through the clauses with exact integers and exact fractions. So `result == a + b` is false where
the function's own `int` or `int64` arithmetic wrapped. A tuple is a sequence in a clause; an
option, a union, a record or a map has no value in one. A clause that has no value on an input
(an index out of range, a division by zero) is neither held nor failed there.

What counts as a failure (clause -1). Of any origin: MatchFailureException, KeyNotFoundException,
IndexOutOfRangeException, NullReferenceException, ArithmeticException (division by zero, checked
overflow), InvalidCastException. Every other exception when library code raised it: `List.head
[]`, `xs.[9]` on a list, `Option.get None`, `int "a"`. A stack overflow, which ends the process:
the call it happened in is read from the log. An exception that the file's own code raised
(`invalidArg`, `failwith`, `failwithf`, `invalidOp`, `raise`) is the function declining the input.
`List.max []` and the like are inlined into the file, and are told apart by the library's message.
A failure is run again alone in a new process before it is reported.
"""
import ast
import json
import math
import os
import re
import struct
import subprocess
import sys

from ..langtest import Language, Unreadable
from .csharp import LANGUAGE as CSHARP, REFERENCES, sdk
from .lua import NoValue, Opaque, check, evaluate, identical, truth
from .. import procs

WANTED = 200
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))


# ------------------------------------------------------------------ what a program of either language reports
# (also used by clojure.py)

def show(v):
    """A value as the outcome text prints it."""
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, list):
        s = "[%s]" % ", ".join(show(x) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    return v.what if isinstance(v, Opaque) else str(v)


def bits(v):
    return str(struct.unpack(">q", struct.pack(">d", v))[0])


def decode(v):
    """A value written by the program: integers in decimal, a double as its 64 bits, a ratio as two integers."""
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, str):
        # clauses count characters, the runtimes count UTF-16 units: such a text is not judged
        return Opaque("a string outside the basic plane") if any(ord(c) > 0xFFFF or 0xD800 <= ord(c) < 0xE000 for c in v) else v
    if isinstance(v, dict):
        if "d" in v:
            return struct.unpack(">d", struct.pack(">q", int(v["d"])))[0]
        if "q" in v:
            from fractions import Fraction
            return Fraction(v["q"][0], v["q"][1])
        return Opaque(str(v.get("x", "a value that cannot be shown")))
    return v


def as_kind(v, kind, limits):
    """`v` as a value of the kind; Unreadable when it is not one (such a case is not run)."""
    if kind.startswith("list:") and isinstance(v, (list, tuple)):
        return [as_kind(x, kind[5:], limits) for x in v]
    if kind == "bool" and isinstance(v, bool):
        return v
    if kind == "int" and type(v) is int and (limits is None or limits[0] <= v <= limits[1]):
        return v
    if kind == "float" and type(v) in (int, float) and math.isfinite(v):
        return float(v)
    if kind == "str" and isinstance(v, str) and not isinstance(decode(v), Opaque):
        return v
    raise Unreadable("a value of another kind")


def as_json(v):
    if isinstance(v, list):
        return [as_json(x) for x in v]
    return {"d": bits(v)} if isinstance(v, float) else v


def admitted(params, cases, kinds, limits, requires):
    """{case number: values} of the cases every requires clause is true on, exactly evaluated."""
    trees, kept = [ast.parse(t, mode="eval").body for t in requires], {}
    for i, case in enumerate(cases):
        try:
            case = [as_kind(v, k, lim) for v, k, lim in zip(case, kinds, limits)]
            env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
            if not all(truth(evaluate(t, env)) for t in trees):
                continue
        except (Unreadable, NoValue, RecursionError):
            continue
        kept[i] = case
        if len(kept) >= WANTED * 3:
            break
    return kept


def judge(rows, at, meta, trees):
    """What the call logged at rows[at] (its arguments) and rows[at + 1] (its end) showed."""
    first, last = rows[at], rows[at + 1]
    case = decode(meta["cases"][str(first["i"])])
    if first["i"] != last["i"] or not identical(decode(first["in"]), case):
        return "stop", "the arguments the program received are not the generated ones (case %d)" % first["i"], None
    if last["st"] != "ok":
        return last["st"], last.get("msg", ""), None
    result = decode(last["r"])
    env = {"now": dict(zip(meta["params"], decode(last["out"]))), "old": dict(zip(meta["params"], case)), "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(0)
            continue
        if not value:
            return "err", show(result), j
        seen.append(1)
    return "ok", seen, None


def settle(meta, execute):
    """Judges all calls and prints the one JSON line. `execute(only)` runs the program on all cases
    or on one, and gives (rows, None) or (None, why)."""
    def stop(why):
        sys.stderr.write("not tested: %s\n" % " ".join(str(why).split())[:280])
        return 3
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    rows, why = execute(None)
    if rows is None:
        return stop(why)
    ran, declined, held = 0, None, [0] * len(trees)
    for at in range(0, len(rows) - 1, 2):
        kind, said, clause = judge(rows, at, meta, trees)
        if kind == "stop":
            return stop(said)
        if kind == "declined":
            declined = said
            continue
        if kind == "err":
            number = rows[at]["i"]
            again, why = execute(number)
            second = judge(again, 0, meta, trees) if again and len(again) == 2 else None
            if not second or second[0] != "err" or second[2] != clause:
                return stop("a failure was not repeated when its input was run alone; the function keeps state between calls")
            print(json.dumps({"ran": ran + 1, "held": held, "failure": {
                "case": number, "clause": -1 if clause is None else clause, "outcome": said[:300]}}))
            return 0
        ran += 1
        held = [a + b for a, b in zip(held, said)]
        if ran >= WANTED:
            break
    if not ran and declined is not None:
        return stop("the function raised an error of its own (%s) on every input that satisfies the requires clauses" % declined[:120])
    print(json.dumps({"ran": ran, "failure": None, "held": held}))
    return 0


def read_rows(path):
    """The program's log. A last line without its line end was cut short by the end of the process
    and is dropped; any other line that cannot be read is an error, not a missing call."""
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if not os.path.isfile(path):
        return []
    with open(path, encoding="utf-8") as fh:
        return [json.loads(line) for line in fh.read().split("\n")[:-1]]


def step(module, path, *args):
    """The command that runs `module.run(path, *args)` in a Python process of its own."""
    code = ("import sys; sys.path.insert(0, sys.argv[1]); from ap.engine import langtest; "
            "from ap.engine.langplugins import %s as m; sys.exit(m.run(*sys.argv[2:]))" % module)
    return [sys.executable, "-I", "-c", code, ROOT, path] + list(args)


# ------------------------------------------------------------------ reading F#

def mask(text):
    """`text` with comments, strings and character literals blanked, positions kept."""
    out, i, n = list(text), 0, len(text)
    while i < n:
        j = i
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("(*", i) and not text.startswith("(*)", i):
            depth, j = 1, i + 2
            while j < n and depth:          # block comments nest
                two = text[j:j + 2]
                depth += {"(*": 1, "*)": -1}.get(two, 0)
                j += 2 if two in ("(*", "*)") else 1
        elif text.startswith("``", i):
            i = max(text.find("``", i + 2), i) + 2
            continue
        elif text[i] == '"':
            if text.startswith('"""', i):
                j = text.find('"""', i + 3)
                j = n if j < 0 else j + 3
            else:
                verbatim = re.search(r"@\$?$", text[max(0, i - 2):i])
                j = i + 1
                while j < n and text[j] != '"' or verbatim and text[j:j + 2] == '""':
                    j += 2 if (verbatim and text[j] == '"') or (not verbatim and text[j] == "\\") else 1
                j += 1
        elif text[i] == "'" and not (i and re.match(r"[\w']", text[i - 1])):
            m = re.match(r"'(?:\\(?:u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|x[0-9a-fA-F]{2}|\d{3}|.)|[^'\\\n])'", text[i:])
            j = i + m.end() if m else i
        if j == i:
            i += 1
            continue
        for k in range(i, min(j, n)):
            if out[k] != "\n":
                out[k] = " "
        i = j
    return "".join(out)


SCALARS = {"int": "int", "int32": "int", "int64": "int64", "bigint": "bigint", "bool": "bool", "string": "string",
           "float": "float", "double": "float"}
KIND = {"int": "int", "int64": "int", "bigint": "int", "bool": "bool", "string": "str", "float": "float"}
LIMITS = {"int": (-2 ** 31, 2 ** 31 - 1), "int64": (-2 ** 63, 2 ** 63 - 1)}


def closing(code, i):
    """The offset after the bracket that closes the one at `i`, or -1."""
    depth = 0
    for j in range(i, len(code)):
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(code[j], 0)
        if depth == 0:
            return j + 1
    return -1


def parse_type(t):
    """A declared type as a tree: a scalar name or (container, tree); None when values cannot be made."""
    t = " ".join((t or "").split())
    if t in SCALARS:
        return SCALARS[t]
    if t.startswith("(") and closing(t, 0) == len(t):
        return parse_type(t[1:-1])
    m = re.match(r"^(.+?) ?\[\]$", t)
    if m:
        name, inner = "array", m.group(1)
    else:
        m = re.match(r"^(.+) (list|array|seq|ResizeArray)$", t)
        if m:
            name, inner = m.group(2), m.group(1)
        else:
            m = re.match(r"^(list|List|array|seq|ResizeArray) ?<(.+)>$", t)
            if not m:
                return None
            name, inner = m.group(1).replace("List", "list"), m.group(2)
    inner = parse_type(inner)
    return (name, inner) if inner else None


def kind_of(tree):
    return None if tree is None else KIND[tree] if isinstance(tree, str) else "list:" + kind_of(tree[1])


def type_text(tree):
    return tree if isinstance(tree, str) else "%s<%s>" % (tree[0], type_text(tree[1]))


def reader(tree, e, depth=0):
    """The F# expression that builds a value of exactly the declared type from the JSON element `e`."""
    if isinstance(tree, str):
        return {"int": "%s.GetInt32()", "int64": "%s.GetInt64()", "bigint": "bigint.Parse(%s.GetRawText())",
                "bool": "%s.GetBoolean()", "string": "%s.GetString()",
                "float": "System.BitConverter.Int64BitsToDouble(System.Int64.Parse(%s.GetProperty(\"d\").GetString()))"}[tree] % e
    y = "y%d" % depth
    items = "for %s in %s.EnumerateArray() -> %s" % (y, e, reader(tree[1], y, depth + 1))
    return {"list": "[ %s ]", "array": "[| %s |]", "seq": "Seq.ofList [ %s ]", "ResizeArray": "ResizeArray [ %s ]"}[tree[0]] % items


def leaf(tree):
    return tree if isinstance(tree, str) else leaf(tree[1])


HEAD = re.compile(r"^([ \t]*)(?:\[<[^\n]*?>\][ \t]*)?(let|and)((?:[ \t]+(?:rec|inline|private|internal|public|mutable))*)[ \t]+"
                  r"(``[^`\n]+``|[A-Za-z_][\w']*)(?=[\s(:<=])", re.M)
MODULE = re.compile(r"^([ \t]*)(?:\[<[^\n]*?>\][ \t]*)?module((?:[ \t]+(?:rec|private|internal|public))*)[ \t]+([\w.]+|``[^`\n]+``)[ \t]*(=)?")
SPACE = re.compile(r"^namespace[ \t]+(?:rec[ \t]+)?([\w.]+)")
MEMBER = re.compile(r"^[ \t]+(?:static[ \t]+)?(?:member|override|default)[ \t]+(?:(?:inline|private|internal|public)[ \t]+)*"
                    r"(?:[A-Za-z_]\w*\.)?([A-Za-z_]\w*)", re.M)
MUTABLE = re.compile(r"\bmutable\b|\bref\b|\bnew\b|\[\||\bArray\d?D?\s*\.|\bArray\w*\.|\bResizeArray\b|\bList\s*<|\b\w*Dictionary\b|"
                     r"\bdict\b|\bHashSet\b|\bSorted(?:Set|List)\b|\bQueue\b|\bStack\b|\bPriorityQueue\b|\bLinkedList\b|"
                     r"\bStringBuilder\b|\bBitArray\b|\btoArray\b|\bGetEnumerator\b")


def indent(row):
    return len(row) - len(row.lstrip(" \t"))


def parameters(code, i):
    """The part of a `let` after its name: (groups of parameter texts, return type or None, offset
    after `=`), or None when it is not understood. A bare name is a group text without a type."""
    groups = []
    while i < len(code):
        c = code[i]
        if c.isspace():
            i += 1
        elif c == "(":
            j = closing(code, i)
            if j < 0:
                return None
            groups.append(code[i + 1:j - 1])
            i = j
        elif c == "=":
            return groups, None, i + 1
        elif c == ":":
            depth, j = 0, i + 1
            while j < len(code) and not (code[j] == "=" and depth == 0):
                depth += {"(": 1, "{": 1, ")": -1, "}": -1}.get(code[j], 0)
                j += 1
            return groups, " ".join(code[i + 1:j].split()), j + 1
        else:
            m = re.match(r"[A-Za-z_][\w']*", code[i:])
            if not m:
                return None
            groups.append(m.group(0))
            i += m.end()
    return None


def split_commas(text):
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += {"(": 1, "[": 1, "{": 1, "<": 1, ")": -1, "]": -1, "}": -1}.get(c, 0)
        depth -= c == ">" and text[i - 1:i] != "-"
        if c == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    return parts + [text[start:]]


PROGRAM = r"""module ApHarnessMain
#nowarn "1204"
open System
open System.Text
open System.Text.Json

type ApLong() = inherit Exception()

let text (b: StringBuilder) (s: string) =
    b.Append '"' |> ignore
    for c in s do
        if c >= ' ' && c <= '~' && c <> '"' && c <> '\\' then b.Append c |> ignore
        else b.Append("\\u").Append((int c).ToString "x4") |> ignore
    b.Append '"' |> ignore

let other (b: StringBuilder) (s: string) =
    b.Append "{\"x\":" |> ignore
    text b s
    b.Append '}' |> ignore

let rec enc (b: StringBuilder) (depth: int) (v: obj) : unit =
    let row (xs: System.Collections.IEnumerable) =
        let start = b.Length
        try
            b.Append '[' |> ignore
            let mutable n = 0
            for x in xs do
                if n > 0 then b.Append ',' |> ignore
                n <- n + 1
                if n > 10000 then raise (ApLong())
                enc b (depth + 1) x
            b.Append ']' |> ignore
        with :? ApLong ->
            b.Length <- start
            if depth > 0 then reraise () else other b "a sequence of more than 10000 elements"
    match v with
    | null -> other b "a value without content (null, None or unit)"
    | _ when depth > 8 -> other b "a value nested too deeply"
    | :? bool as x -> b.Append(if x then "true" else "false") |> ignore
    | :? int | :? int64 | :? bigint | :? int16 | :? sbyte | :? byte | :? uint16 | :? uint32 | :? uint64 -> b.Append(v.ToString()) |> ignore
    | :? double as x -> b.Append("{\"d\":\"").Append(BitConverter.DoubleToInt64Bits x).Append("\"}") |> ignore
    | :? string as s -> (if s.Length > 20000 then other b "a string of more than 20000 characters" else text b s)
    | :? char as c -> text b (string c)
    | :? System.Collections.IDictionary -> other b "a dictionary"
    | :? System.Collections.IEnumerable as xs when not (v.GetType().Name.StartsWith "FSharpMap" || v.GetType().Name.StartsWith "HashSet") -> row xs
    | :? System.Runtime.CompilerServices.ITuple as t -> row (Array.init t.Length (fun i -> t.[i]))
    | _ -> other b ("a value of type " + v.GetType().Name)

let top<'r> (v: 'r) =
    let b = StringBuilder()
    if isNull (box v) && typeof<'r> = typeof<string> then "null" else enc b 0 (box v); b.ToString()

let args (xs: obj list) =
    let b = StringBuilder("[")
    xs |> List.iteri (fun i x -> (if i > 0 then b.Append ',' |> ignore); enc b 0 x)
    b.Append(']').ToString()

let inlined = [ LanguagePrimitives.ErrorStrings.InputSequenceEmptyString; LanguagePrimitives.ErrorStrings.InputArrayEmptyString
                LanguagePrimitives.ErrorStrings.InputMustBeNonNegativeString ]

/// raised by library code, not by the file's own
let library (e: exn) =
    let m = e.TargetSite
    if isNull m || isNull m.DeclaringType then false
    elif m.DeclaringType.Assembly = Reflection.Assembly.GetExecutingAssembly() then
        (e :? ArgumentException) && inlined |> List.exists (fun s -> e.Message.StartsWith(s, StringComparison.Ordinal))
    else not (typeof<exn>.IsAssignableFrom m.DeclaringType)     // ArgumentNullException.ThrowIfNull and the like

let ending (e: exn) =
    match e with
    | :? OutOfMemoryException -> "stop"
    | :? TypeInitializationException -> "stop"
    | :? MatchFailureException | :? IndexOutOfRangeException | :? NullReferenceException | :? ArithmeticException
    | :? InvalidCastException | :? ArrayTypeMismatchException | :? System.Collections.Generic.KeyNotFoundException -> "err"
    | _ when e.GetType() = typeof<exn> -> "declined"            // failwith, failwithf
    | _ -> if library e then "err" else "declined"

let describe (e: exn) =
    let b = StringBuilder()
    text b ("raises " + e.GetType().FullName + ": " + (try e.Message.Split('\n').[0].Trim() with _ -> ""))
    b.ToString()

let one (w: IO.StreamWriter) (i: int) (e: JsonElement) : bool =
@READ@
    w.WriteLine("{\"i\":" + string i + ",\"in\":" + args [ @BOXED@ ] + "}")
    try
        let r = top (@CALL@)
        w.WriteLine("{\"i\":" + string i + ",\"st\":\"ok\",\"r\":" + r + ",\"out\":" + args [ @BOXED@ ] + "}")
        true
    with e ->
        w.WriteLine("{\"i\":" + string i + ",\"st\":\"" + ending e + "\",\"msg\":" + describe e + "}")
        false

[<EntryPoint>]
let main argv =
    Console.SetOut IO.TextWriter.Null
    Console.SetError IO.TextWriter.Null
    Console.SetIn IO.TextReader.Null
    use w = new IO.StreamWriter(argv.[1])
    w.AutoFlush <- true
    let mutable ran = 0
    for line in IO.File.ReadLines argv.[0] do
        let e = JsonDocument.Parse(line).RootElement
        let i = e.[0].GetInt32()
        if ran < @WANTED@ && (argv.Length < 3 || int argv.[2] = i) then
            if one w i e.[1] then ran <- ran + 1
    0
"""


def run(path, dotnet):
    """Compiles and runs the bundle written by `harness`, judges the calls, prints the JSON line."""
    work = os.path.dirname(os.path.realpath(path))
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)

    def stop(why):
        sys.stderr.write("not tested: %s\n" % why)
        return 3
    csc, ref, target, version = sdk(dotnet)
    folder = os.path.join(csc.split(os.path.join("", "Roslyn", ""))[0], "FSharp") if csc else ""
    if not (ref and os.path.isfile(os.path.join(folder, "fsc.dll"))):
        return stop("the F# compiler (FSharp/fsc.dll) or the reference assemblies of the .NET SDK were not found")
    for name, text in (("unit.fs", meta["unit"]), ("ap_harness.fs", meta["program"]),
                       ("cases.txt", "".join("[%s,%s]\n" % (i, json.dumps(c)) for i, c in meta["cases"].items())),
                       ("unit.runtimeconfig.json", json.dumps({"runtimeOptions": {
                           "tfm": target, "framework": {"name": "Microsoft.NETCore.App", "version": version},
                           "configProperties": {"System.GC.HeapHardLimit": 2 ** 31, "System.GC.Concurrent": False,
                                                "System.GC.Server": False, "System.Globalization.Invariant": True}}}))):
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(text)
    refs = [os.path.join(ref, n + ".dll") for n in REFERENCES + ("System.Text.Json", "System.Net.Requests", "System.Net.WebClient",
                                                                  "netstandard")]     # FSharp.Core names the last three
    argv = [dotnet, "exec", os.path.join(folder, "fsc.dll"), "--nologo", "--noframework", "--targetprofile:netcore",
            "--simpleresolution", "--target:exe", "--out:unit.dll", "--optimize+", "--crossoptimize-", "--debug-",
            "--nowin32manifest", "-r:" + os.path.join(folder, "FSharp.Core.dll")] + [
            "-r:" + r for r in refs if os.path.isfile(r)] + ["unit.fs", "ap_harness.fs"]
    try:
        r = procs.call(argv, capture_output=True, timeout=90, cwd=work, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return stop("the F# compiler did not finish in 90 seconds")
    if r.returncode != 0:
        said = (r.stdout + b"\n" + r.stderr).decode("utf-8", "replace").replace(work + os.sep, "")
        rows = [x for x in said.split("\n") if "error" in x]
        sys.stderr.write("\n".join(rows[:5] or [said.strip()[-300:]]) + "\n")
        return 1
    core = os.path.join(work, "FSharp.Core.dll")
    if not os.path.exists(core):
        os.symlink(os.path.join(folder, "FSharp.Core.dll"), core)

    def execute(only):
        log = os.path.join(work, "log.txt" if only is None else "log1.txt")
        try:
            r = procs.call([dotnet, "exec", "--runtimeconfig", "unit.runtimeconfig.json", "unit.dll", "cases.txt", log]
                               + ([] if only is None else [str(only)]), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                               timeout=40, cwd=work, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return None, "the calls did not finish in 40 seconds (a call may not end)"
        rows, said = read_rows(log), r.stderr.decode("utf-8", "replace")
        if r.returncode != 0:
            if len(rows) % 2 and "Stack overflow" in said:
                return rows + [{"i": rows[-1]["i"], "st": "err",
                                "msg": "stack overflow in the call: the runtime ended the process (default stack size)"}], None
            return None, "the test program ended abnormally (exit status %d): %s" % (r.returncode, said.strip()[:200])
        return rows, None
    return settle(meta, execute)


class FSharp(Language):
    name = "fsharp"
    suffixes = (".fs", ".fsx")
    needs = ("dotnet",)
    file = "unit.json"
    int_range = LIMITS["int"]
    # Words: one in a comment or a string refuses the file too. A refusal too many is safe.
    refuse = (
        r"\bSystem\s*\.\s*(?:IO|Net|Diagnostics|Reflection|Threading|Runtime|Security|Timers|Data|Xml|Web|Windows|Drawing|"
        r"Management|Configuration|CodeDom|Resources|Text\s*\.\s*Json)\b[\w.]*",
        r"\b(?:IO|Net|Diagnostics|Reflection|Threading|InteropServices)\s*\.\s*\w+", r"\bMicrosoft\s*\.\s*(?!FSharp\b)\w+",
        r"\bFSharp\s*\.\s*(?:Reflection|Quotations|NativeInterop|Data|Compiler|Linq|Control)\b", r"^[ \t]*open[ \t]+type\b.*",
        r"\bConsole\s*\.\s*(?!Write(?:Line)?\b)\w+", r"\bstdin\b", r"\bEnvironment\b", r"\bAppDomain\b", r"\bAppContext\b",
        r"\bActivator\b", r"\bGC\s*\.", r"\bDebugger\b", r"\bFile(?:Info|Stream)?\s*[.(]", r"\bDirectory(?:Info)?\s*[.(]",
        r"\bPath\s*\.", r"\bStream(?:Reader|Writer)\b", r"\bProcess(?:StartInfo)?\b", r"\b(?:Http|Web|Tcp|Udp)\w*Client\b",
        r"\bSocket\b", r"\bDateTime\w*", r"\bDateOnly\b", r"\bTimeOnly\b", r"\bTimeProvider\b", r"\bStopwatch\b",
        r"\bTimeZoneInfo\b", r"\bRandom\w*", r"\brandom(?:Shuffle|Choice|Sample)\w*", r"\bGuid\b",
        r"\bhash\b", r"\bGetHashCode\b", r"\bThread\w*", r"\bTask\b", r"\btask\s*\{", r"\basync\s*\{", r"\bAsync\b",
        r"\bParallel\b", r"\bMailboxProcessor\b", r"\bTimer\b", r"\bMonitor\b", r"\block\b", r"\bexit\b", r"\bextern\b",
        r"\bDllImport\b", r"\bNativePtr\b", r"\bNativeInterop\b", r"\bMarshal\b", r"\bUnsafe\b", r"\bstackalloc\b", r"\bfixed\b",
        r"\btype(?:def)?of\s*<", r"\bGetType\b", r"\bType\s*\.\s*GetType", r"\bAssembly\b", r"\bMethodInfo\b", r"<@",
        r"^[ \t]*#[ \t]*(?:r|load|I|line|quit|nuget)\b", r"__SOURCE_(?:DIRECTORY|FILE)__", r"\bassembly\s*:",
        r"\bnamespace\s+(?:rec\s+)?(?:global|System|Microsoft|FSharp|ApHarnessMain)\b", r"\bAp(?:HarnessMain|UserUnit)\b",
        # state in a type
        r"\bstatic\s+(?:let|val|member\s+val)\b", r"\bThreadStatic\b", r"\bDefaultValue\b")

    # --- reading the source ------------------------------------------------------------
    def declarations(self, text):
        """Every module-level `let`: functions and values, with the path of modules above it."""
        code = mask(text)
        rows, starts, at = code.split("\n"), [], 0
        for row in rows:
            starts.append(at)
            at += len(row) + 1
        out, last_let = [], {}
        head = next((i for i, r in enumerate(rows) if r.strip() and not re.match(r"^\s*(\[<.*>\]\s*$|#)", r)), None)
        first = MODULE.match(rows[head]) if head is not None else None
        root = first.group(3) if first and not first.group(4) else None
        spaces = [(i, SPACE.match(r).group(1)) for i, r in enumerate(rows) if SPACE.match(r)]

        def above(i, col):
            """The modules around line i: (names, reason it cannot be called), or None if it is local."""
            names, why = [], None
            while col > 0:
                i -= 1
                while i >= 0 and (not rows[i].strip() or indent(rows[i]) >= col):
                    i -= 1
                if i < 0:
                    return None
                m = MODULE.match(rows[i])
                col = indent(rows[i])
                if m and not m.group(4):
                    if col == 0 and i == head:
                        break                   # the body of `module X` may be indented
                    return None
                if not m:
                    if SPACE.match(rows[i]):
                        break
                    return None
                names.insert(0, m.group(3))
                why = why or ("this (a function of a private module)" if "private" in m.group(2) else None)
            space = [n for k, n in spaces if k <= i]
            return ([root] if root else space[-1:] if space else ["ApUserUnit"]) + names, why
        for m in HEAD.finditer(code):
            line = code.count("\n", 0, m.start())
            col, words = len(m.group(1)), m.group(3).split()
            if m.group(2) == "and":             # `and` also continues a type
                k = line - 1
                while k >= 0 and not (rows[k].strip() and indent(rows[k]) <= col and not re.match(r"^\s*\[<.*>\]\s*$", rows[k])):
                    k -= 1
                if k < 0 or indent(rows[k]) != col or k not in last_let:
                    continue
            place = above(line, col)
            if place is None:
                continue
            last_let[line] = True
            end = line + 1
            while end < len(rows) and (not rows[end].strip() or indent(rows[end]) > col):
                if rows[end].strip():
                    last_let[end] = True
                end += 1
            stop_ = starts[end] if end < len(rows) else len(code)
            out.append({"name": m.group(4), "line": line + 1, "words": words, "path": place[0], "why": place[1],
                        "read": parameters(code, m.end()) if code[m.end()] != "<" else ([], None, m.end()),
                        "generic": code[m.end()] == "<", "span": (m.start(), m.end()), "end": stop_, "code": code})
        return out

    def functions(self, text):
        out = []
        for d in self.declarations(text):
            why, params, groups = d["why"], [], []
            if d["read"] is None:
                why = why or "a parameter (a pattern that is not a name with a type)"
            texts, ret = (d["read"][0], d["read"][1]) if d["read"] else ([], None)
            if d["read"] and not texts and not d["generic"]:
                if not re.match(r"\s*(?:fun|function)\b", d["code"][d["read"][2]:]):
                    continue                    # a value
                why = why or "this (a function value: declare it with its parameters, `let f (x: int) = ...`)"
            if d["generic"]:
                why = why or "this (a function with a type parameter)"
            if "inline" in d["words"]:
                why = why or "this (an inline function)"
            if d["name"].startswith("``") or any("`" in p for p in d["path"]):
                why = why or "this (a name in backticks)"
            for t in texts:
                group = []
                for part in split_commas(t) if t.strip() else []:
                    m = re.match(r"^\s*([A-Za-z_][\w']*)\s*(?::(.*))?$", part, re.S)
                    if not m or m.group(1) == "_":
                        params.append(("a parameter (a pattern that is not a name with a type)", None))
                    elif m.group(2) is None:
                        params.append(("%s (a parameter without a type annotation)" % m.group(1), None))
                    else:
                        params.append((m.group(1), None if m.group(1) == "result" else " ".join(m.group(2).split())))
                    group.append(len(params) - 1)
                groups.append(group)
            out.append({"name": d["name"], "line": d["line"], "params": params, "ret": ret, "why": why,
                        "fsharp": {"call": ".".join(["global"] + d["path"] + [d["name"]]), "groups": groups, "span": d["span"]}})
        code = mask(text)
        for m in MEMBER.finditer(code):
            out.append({"name": m.group(1), "line": code.count("\n", 0, m.start()) + 1, "params": [], "ret": None,
                        "why": "this (a member of a type: only `let` functions are tested)"})
        names = [f["name"] for f in out]
        for f in out:
            why = f.pop("why") or ("this (one name for two functions of the file)" if names.count(f["name"]) > 1 else None)
            if why:
                f["params"] = [(why, None)] + f["params"]
        return out

    def kind(self, t):
        return kind_of(parse_type(t))

    # --- clauses: checked here, evaluated by `settle` ------------------------------------
    def expr(self, n, params, bound=(), old=False):
        check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    def state(self, text):
        """A module-level value that can change, so that one call could depend on another; or None."""
        classes = re.findall(r"\b(?:type|and)\s+(?:(?:private|internal|public)\s+)?([A-Za-z_]\w*)\s*(?:(?:private|internal|public)\s*)?\(", mask(text))
        for d in self.declarations(text):
            if d["read"] and (d["read"][0] or d["generic"]):
                continue
            block = d["code"][d["span"][0]:d["end"]]
            m = MUTABLE.search(block)
            if m or any(re.search(r"\b%s\b" % c, block) for c in classes):
                return "the value %s (line %d)" % (d["name"], d["line"])
        return None

    def unit(self, text, fn):
        """The file as it is compiled; see the module text for the three changes."""
        code = mask(text)
        a, b = fn["fsharp"]["span"]
        head = re.sub(r"\bprivate\b", " " * 7, code[a:b])
        text = text[:a] + head + text[b:]
        for m in re.finditer(r"\[<\s*(?:EntryPoint|EntryPointAttribute)(?:\(\))?\s*>\]", code):
            text = text[:m.start()] + " " * (m.end() - m.start()) + text[m.end():]
        if fn["fsharp"]["call"].startswith("global.ApUserUnit."):
            return 'module ApUserUnit\n#line 1 "unit.fs"\n' + text
        root = re.search(r"^module\b", code, re.M)
        if root and "AutoOpen" in code[:root.start()]:
            raise Unreadable("a file whose first module opens itself")
        return text

    def harness(self, source, fn, cases, kinds, requires, ensures):
        changing = self.state(source)
        if changing:
            raise Unreadable("not run on generated inputs: the file may keep state between calls in %s" % changing)
        params, trees = [p for p, _ in fn["params"]], [parse_type(t) for _, t in fn["params"]]
        kept = admitted(params, cases, kinds, [LIMITS.get(leaf(t)) for t in trees], requires)
        names = ["a%d" % i for i in range(len(params))]
        call = fn["fsharp"]["call"] + "".join(" (%s)" % ", ".join(names[i] for i in g) for g in fn["fsharp"]["groups"])
        program = PROGRAM
        for mark, text in (
                ("@READ@", "\n".join("    let %s : %s = %s" % (n, type_text(t), reader(t, "e.[%d]" % i))
                                     for i, (n, t) in enumerate(zip(names, trees)))),
                ("@BOXED@", "; ".join("box %s" % n for n in names)), ("@CALL@", call), ("@WANTED@", str(WANTED))):
            program = program.replace(mark, text)
        return json.dumps({"params": params, "ensures": list(ensures), "unit": self.unit(source, fn), "program": program,
                           "cases": {str(i): as_json(c) for i, c in kept.items()}})

    def command(self, path, work):
        from ..backends import find_tool
        return [(step("fsharp", path, find_tool("dotnet") or ""), 180)]

    def environment(self, work):
        return CSHARP.environment(work)


LANGUAGE = FSharp()
