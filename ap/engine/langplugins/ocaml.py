"""OCaml 5, tested against its contract (no proof method here).

    (* requires: lo <= hi *)
    (* ensures: result >= lo && result <= hi *)
    let clamp (x : int) (lo : int) (hi : int) : int = ...

Tested are top-level functions whose `let` (or `and`) starts in the first column and whose
parameter types and result type are written down, in one of these ways:

    let f (x : int) (xs : int list) : int = ...
    let f : int -> int list -> int = fun x xs -> ...
    (* val f : int -> int list -> int *)          <- in the comment lines directly above
    let f x xs = ...

(A bare `val` line is not legal in an .ml file, so it is read from a comment.) Types: `int`,
`bool`, `string`, `float`, and `list` and `array` of these, nested; the result may also be `unit`.
Polymorphic, labelled, optional, unit, pattern and module parameters are reported as unsupported.
The types are not believed: the compiler checks them when the test program is built.

How a run is made, and who evaluates what
-----------------------------------------
No clause is evaluated by OCaml: `int` has 63 bits and wraps silently, and the standard library has
no big integers, so a clause printed as OCaml would share the faults it should find.

1. `harness` (Python, in the engine's process) evaluates the `requires` clauses on every generated
   case with Python's integers and keeps the cases that satisfy all of them. A case on which a
   `requires` clause has no value is left out.
2. `run` (Python, this file started as a script by `command`) writes three files and compiles them
   with `ocamlopt -g`: `ap_shim.ml`, `source.ml` (the user's file, unchanged) and `ap_main.ml`,
   which reads the cases, calls the real function once per case on fresh values, and writes one
   JSON line per call: the arguments before the call, how the call ended, the result, and the
   arguments after the call. Integers are written in decimal, floats as their 64 bits, strings as
   bytes.
3. `run` evaluates each `ensures` clause on those values exactly: integers are Python integers, a
   finite float is the fraction it stands for. A clause without a value on a call (index out of
   range, division by zero, NaN in arithmetic) is neither held nor failed on that call.

Strings are sequences of bytes, as in OCaml: `len(s)` is `String.length s`, and a string constant in
a clause is its UTF-8 bytes.

`ran` counts the calls that returned normally with no clause false, at most 200; `held[j]` on how
many of them clause j was evaluated and true.

Failures and declining
----------------------
Every raise written in the user's file is declining the input (`invalid_arg`, `failwith`, `raise E`);
everything else that ends a call with an exception is a failure of the function, clause -1: index
out of bounds, `Division_by_zero`, `Match_failure`, `Assert_failure`, `Stack_overflow`, and
`Invalid_argument`, `Not_found`, `Failure` raised by library code (`List.hd`, `int_of_string`).

How they are told apart: the file is compiled with `-open Ap_shim`, a module that defines
`raise`, `raise_notrace`, `failwith` and `invalid_arg` with their usual meaning. An exception raised by
the file's own code therefore has its raise point, the first entry of the backtrace, in
`ap_shim.ml`; one raised by the library or the runtime never does. (Looking for the caller of the
library's `invalid_arg` instead would be wrong: `List.hd` calls `failwith` as a tail call, which
leaves no trace of `List.hd`.) The one case this cannot decide is an exception that was caught and
raised again (`with e -> raise e`): when the file has a `raise` whose argument is not visibly a
constructor and a built-in exception arrives from it, nothing is concluded.

Every failure is run a second time, alone, in a fresh process before it is reported.

State
-----
A file whose top-level values are mutable, or may hide mutable state, is not run. This is decided on
the types the compiler infers (`ocamlopt -i`): `int ref`, `(int, int) Hashtbl.t`; an `array` is
allowed when no definition that can reach it can change an array. A top-level value that is a closure or
has a type of the file's own, and a module body, are refused when the text could create mutable state.

Limits: 20 seconds for one run of the test program, 4 GB of memory where the system can limit it, and
OCaml's default stack limit (1 GB). Meeting the time or the memory limit is not a failure of the
function. What the function prints is discarded.
"""
import ast
import json
import math
import os
import re
import struct
import subprocess
import sys
from fractions import Fraction

WANTED = 200
LIMIT = 20          # seconds for one run of the test program
INTS = (-(2 ** 62), 2 ** 62 - 1)


# ------------------------------------------------------------------ exact clause evaluation
class NoValue(Exception):
    """The clause has no value on this input: it is neither held nor failed."""


class Opaque:
    """A value a clause cannot talk about (a list too long to print)."""

    def __init__(self, what):
        self.what = what


def number(v, finite=True):
    if type(v) is int or isinstance(v, Fraction):
        return v
    if type(v) is float:
        if math.isnan(v) or math.isinf(v):
            if finite:
                raise NoValue("arithmetic on %r" % v)
            return v
        return Fraction(v)
    raise NoValue("%s is not a number" % show(v))


def truth(v):
    if v is True or v is False:
        return v
    raise NoValue("a condition that is not true or false")


def same(a, b):
    """Equality of two values of the clause language."""
    for x in (a, b):
        if isinstance(x, Opaque):
            raise NoValue(x.what)
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) or isinstance(b, bool):
        if isinstance(a, bool) and isinstance(b, bool):
            return a == b
        if isinstance(a, (int, float, Fraction)) and isinstance(b, (int, float, Fraction)):
            raise NoValue("a boolean compared with a number")
        return False
    if isinstance(a, (int, float, Fraction)) and isinstance(b, (int, float, Fraction)):
        return number(a, False) == number(b, False)     # exact; NaN equals nothing
    if isinstance(a, str) and isinstance(b, str):
        return a == b
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all([same(x, y) for x, y in zip(a, b)])
    return False


def ordered(op, a, b):
    if isinstance(a, str) and isinstance(b, str):
        pass
    elif isinstance(a, bool) or isinstance(b, bool):
        raise NoValue("an ordering of booleans")
    else:
        a, b = number(a, False), number(b, False)
    return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b}[op]


def sequence(v):
    if isinstance(v, (list, str)):
        return v
    raise NoValue("%s has no length" % show(v))


def integer(v):
    if type(v) is int:
        return v
    v = number(v)
    if v.denominator == 1:
        return int(v)
    raise NoValue("not an integer")


def evaluate(n, env, bound=None, old=False):
    """The value of a clause tree. env: {"now": {param: value}, "old": {...}, "result": value}."""
    bound = bound or {}
    go = lambda x, b=bound, o=old: evaluate(x, env, b, o)
    if isinstance(n, ast.Constant):
        return n.value
    if isinstance(n, ast.Name):
        if n.id in bound:
            return bound[n.id]
        if n.id == "result":
            if "result" not in env:
                raise NoValue("result before the call")
            v = env["result"]
        else:
            v = env["old" if old else "now"][n.id]
        if isinstance(v, Opaque):
            raise NoValue(v.what)
        return v
    if isinstance(n, ast.BoolOp):
        if isinstance(n.op, ast.And):
            return all(truth(go(v)) for v in n.values)
        return any(truth(go(v)) for v in n.values)
    if isinstance(n, ast.UnaryOp):
        if isinstance(n.op, ast.Not):
            return not truth(go(n.operand))
        v = go(n.operand)
        if isinstance(v, bool):
            raise NoValue("arithmetic on a boolean")
        return -number(v)
    if isinstance(n, ast.BinOp):
        a, b = go(n.left), go(n.right)
        if isinstance(n.op, ast.Add) and (isinstance(a, str) and isinstance(b, str) or isinstance(a, list) and isinstance(b, list)):
            return a + b
        if isinstance(a, bool) or isinstance(b, bool):
            raise NoValue("arithmetic on a boolean")
        a, b = number(a), number(b)
        if isinstance(n.op, ast.Add):
            return a + b
        if isinstance(n.op, ast.Sub):
            return a - b
        if isinstance(n.op, ast.Mult):
            return a * b
        if b == 0:
            raise NoValue("division by zero")
        return a // b if isinstance(n.op, ast.FloorDiv) else a % b
    if isinstance(n, ast.Compare):
        left = go(n.left)
        for op, right in zip(n.ops, n.comparators):
            right = go(right)
            if isinstance(op, (ast.Eq, ast.NotEq)):
                ok = same(left, right) != isinstance(op, ast.NotEq)
            else:
                ok = ordered(type(op), left, right)
            if not ok:
                return False
            left = right
        return True
    if isinstance(n, ast.Subscript):
        xs, i = sequence(go(n.value)), go(n.slice)
        if isinstance(i, bool):
            raise NoValue("a boolean as an index")
        i = integer(i)
        if i < 0 or i >= len(xs):
            raise NoValue("index %d out of range" % i)
        return xs[i]
    if isinstance(n, ast.IfExp):
        return go(n.body) if truth(go(n.test)) else go(n.orelse)
    f, a = n.func.id, n.args
    if f == "len":
        return len(sequence(go(a[0])))
    if f == "old":
        return evaluate(a[0], env, bound, True)
    if f == "implies":
        return (not truth(go(a[0]))) or truth(go(a[1]))
    if f in ("forall", "exists", "all", "any"):
        every = f in ("forall", "all")
        if f in ("forall", "exists"):
            var, body, lo, hi = a[0].id, a[3], go(a[1]), go(a[2])
        else:
            g = a[0].generators[0]
            var, body = g.target.id, a[0].elt
            if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                lo, hi = (go(g.iter.args[0]) if len(g.iter.args) == 2 else 0), go(g.iter.args[-1])
            else:
                lo = hi = None
                items = sequence(go(g.iter))
        if lo is not None or hi is not None:
            if isinstance(lo, bool) or isinstance(hi, bool):
                raise NoValue("a boolean as a bound")
            lo, hi = integer(lo), integer(hi)
            if hi - lo > 2000000:
                raise NoValue("a quantifier over more than 2000000 values")
            items = range(lo, hi)
        for k in items:
            if truth(evaluate(body, env, dict(bound, **{var: k}), old)) != every:
                return not every
        return every
    vals = [go(x) for x in a]
    if f in ("min", "max"):
        if len(vals) == 1 and isinstance(vals[0], list):
            vals = vals[0]
        if not vals or any(isinstance(v, bool) for v in vals):
            raise NoValue("%s of nothing or of booleans" % f)
        keys = [number(v, False) for v in vals]
        if any(type(k) is float and math.isnan(k) for k in keys):
            raise NoValue("%s of NaN" % f)
        best = (min if f == "min" else max)(range(len(vals)), key=lambda i: keys[i])
        return vals[best]
    if any(isinstance(v, bool) for v in vals):
        raise NoValue("arithmetic on a boolean")
    if f == "abs":
        return abs(number(vals[0]))
    x, y = vals
    if type(x) is not int or type(y) is not int:
        raise NoValue("%s of values that are not integers" % f)
    if y == 0:
        raise NoValue("division by zero")
    q = abs(x) // abs(y) * (1 if (x >= 0) == (y >= 0) else -1)
    return q if f == "tdiv" else x - y * q


def octets(s):
    """A Python string as OCaml has it: one character per byte of its UTF-8 form."""
    return s.encode("utf-8").decode("latin-1")


def show(v):
    if v is None:
        return "()"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, float):
        return "nan" if math.isnan(v) else ("neg_infinity" if v < 0 else "infinity") if math.isinf(v) else repr(v)
    if isinstance(v, str):
        try:
            return json.dumps(v.encode("latin-1").decode("utf-8"))
        except UnicodeError:
            return json.dumps(v)
    if isinstance(v, list):
        s = "[%s]" % "; ".join(show(x) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    if isinstance(v, Opaque):
        return v.what
    return str(v)


# ------------------------------------------------------------------ reading OCaml text

CHAR = re.compile(r"'(?:[^\\'\n]|\\(?:[\\'\"ntbr ]|\d{3}|x[0-9a-fA-F]{2}|o[0-3][0-7]{2}))'")
WORD = re.compile(r"[A-Za-z_][\w']*")
QUOTED = re.compile(r"\{([a-z_]*)\|")


def blank(text):
    """The text with comments and the contents of string and character literals replaced by spaces;
    positions and lines stay the same. ValueError when a comment or a string does not end."""
    out, i, n = [], 0, len(text)
    depth = 0

    def skip(j, keep=False):
        out.append("".join(c if c == "\n" else " " for c in text[i:j]) if not keep else text[i:j])
        return j
    while i < n:
        c = text[i]
        if text.startswith("(*", i):
            depth += 1
            i = skip(i + 2)
        elif depth and text.startswith("*)", i):
            depth -= 1
            i = skip(i + 2)
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise ValueError("a string does not end")
            if not depth:           # the quotes stay: a string is an expression
                out.append('"' + "".join(x if x == "\n" else " " for x in text[i + 1:j]) + '"')
                i = j + 1
            else:
                i = skip(j + 1)
        elif c == "'" and CHAR.match(text, i):
            i = skip(CHAR.match(text, i).end())
        elif c == "{" and QUOTED.match(text, i):
            m = QUOTED.match(text, i)
            j = text.find("|%s}" % m.group(1), m.end())
            if j < 0:
                raise ValueError("a quoted string does not end")
            i = skip(j + len(m.group(1)) + 2)
        elif c.isalpha() or c == "_":
            m = WORD.match(text, i)
            i = skip(m.end() if m else i + 1, keep=not depth)
        else:
            i = skip(i + 1, keep=not depth)
    if depth:
        raise ValueError("a comment does not end")
    return "".join(out)


ITEM = re.compile(r"^(let|and|type|module|open|exception|external|val|class|include|;;|\[@@@)", re.M)
LET = re.compile(r"^(?:let(?:\[@[^\]]*\])?(?:[ \t]+rec)?|and)\s+([a-z_][\w']*)", re.M)
# what can create a value that changes
CREATES = re.compile(r"\bref\b|\bmutable\b|\[\||\bcreate\w*|\bmake\w*|\binit\b|\blazy\b|"
                     r"\b(?:Array|ArrayLabels|Bytes|BytesLabels|Hashtbl|Queue|Stack|Buffer|Dynarray|Atomic|Lazy|Bigarray|Seq)\b")
# what can change an array
CHANGES = re.compile(r"<-|(?<!List\.)\b(?:set|fill|blit|sort|stable_sort|fast_sort|shuffle|map_inplace|mapi_inplace)\b")
PLAIN = {"int", "bool", "string", "float", "char", "unit", "list", "option", "result", "int32", "int64", "nativeint"}


def regions(clean):
    """[(keyword, start, end)] of the items that start in the first column."""
    at = [(m.group(1), m.start()) for m in ITEM.finditer(clean)]
    return [(k, s, at[i + 1][1] if i + 1 < len(at) else len(clean)) for i, (k, s) in enumerate(at)]


def written_to(name, clean, parts):
    """Whether an array held by the top-level value `name` may be changed: some item of the file both
    can reach it (it mentions the name, or a name whose item can reach it) and can change an array
    (it has such an operation, or mentions a name whose item can)."""
    items = []
    for k, s, e in parts:
        m = LET.match(clean, s) or re.compile(r"module\s+(\w+)").match(clean, s)
        items.append((m.group(1) if m else None, set(WORD.findall(clean[s:e])), bool(CHANGES.search(clean[s:e]))))

    def spread(names):
        while True:
            more = {n for n, words, _ in items if n and n not in names and words & names}
            if not more:
                return names
            names |= more
    holds, changes = spread({name}), spread({n for n, _, c in items if n and c})
    return any((words & holds) and (c or words & changes) for _, words, c in items)


def declared_types(clean, parts):
    """({name}, {name}): the types the file declares, and those a value of which can hold state."""
    types = {}
    for k, s, e in parts:
        m = re.compile(r"(?:type|and)\s+(?:nonrec\s+)?(?:\([^)]*\)\s*|[+-]?'\w+\s+)?([a-z_][\w']*)").match(clean, s)
        if k in ("type", "and") and m:
            types[m.group(1)] = clean[s:e]
    held = {n for n, t in types.items() if CREATES.search(t) or re.search(r"->|\barray\b|\bbytes\b|\w\.\w", t)}
    while True:
        more = {n for n, t in types.items() if n not in held and held & set(WORD.findall(t))}
        if not more:
            return set(types), held
        held |= more


def state(clean, functions, interface):
    """Why the file may keep state between calls, or None. `functions` are the names the signature
    reader read as functions, `interface` is what `ocamlopt -i` printed."""
    # naming the functor or the hash function of Hashtbl creates no table
    clean = re.sub(r"\bHashtbl(?=\s*\.\s*(?:Make|hash))", lambda m: " " * len(m.group(0)), clean)
    parts = regions(clean)
    for k, s, e in parts:
        if k == "module" and re.search(r"\bstruct\b", clean[s:e]) and CREATES.search(clean[s:e]):
            name = re.match(r"module\s+(?:type\s+|rec\s+)?(\w+)", clean[s:e])
            return "the module %s uses %s, which can keep state between calls" % (
                name.group(1) if name else "", CREATES.search(clean[s:e]).group(0))
    where = {}
    for k, s, e in parts:
        m = LET.match(clean, s)
        if k in ("let", "and") and m:
            where[m.group(1)] = clean[s:e]
        m = re.compile(r"(?:let(?:\s+rec)?|and)\s*\(\s*([^\w\s()]+|\w+)\s*\)\s*[(a-z_~?]").match(clean, s)
        if m:                   # an operator defined with parameters is a function
            functions = functions | {"( %s )" % m.group(1)}
    creates = bool(CREATES.search(clean))
    types, changing = declared_types(clean, parts)
    for m in re.finditer(r"^val\s+(\([^)]*\)|[\w']+)\s*:\s*(.*(?:\n[ \t]+.*)*)", interface, re.M):
        name, typ = m.group(1), re.sub(r"\s+", " ", m.group(2)).strip()
        if name in functions:
            continue
        said = "the top-level value %s (%s) is state that can change between calls" % (name, typ[:60])
        body = where.get(name)
        if "->" in typ:
            own = body if body is not None else clean
            others = [w for w in WORD.findall(own) if w in where and w != name]
            if CREATES.search(own) or others and creates:
                return said
            continue
        words = set(re.findall(r"'?[\w.']+", typ))
        if "array" in words and written_to(name, clean, parts):
            return said
        for w in words:
            if w in PLAIN or w == "array" or re.match(r"^'[a-z]", w):
                continue
            if "." in w:        # the maps and sets of the standard library do not change
                fixed = re.search(r"^module\s+%s\s*=\s*(?:Map|Set)\.Make\b" % re.escape(w.split(".")[0]), clean, re.M)
            else:
                fixed = w in types and w not in changing
            if not fixed:
                return said
        if any(w.startswith("'_weak") for w in words):
            return said
    return None


def unclear_raise(clean):
    """Whether the file has a `raise` whose argument is not visibly a constructor."""
    return any(not re.match(r"\s*(?:@@\s*)?[(\s]*[A-Z]", clean[m.end():m.end() + 200])
               for m in re.finditer(r"\braise(?:_notrace)?\b", clean))


# ------------------------------------------------------------------ the run step (a script)

SHIM = """let () = Printexc.record_backtrace true
let[@inline never] raise e = Stdlib.raise e
let[@inline never] raise_notrace e = Stdlib.raise e
let[@inline never] failwith s = Stdlib.raise (Failure s)
let[@inline never] invalid_arg s = Stdlib.raise (Invalid_argument s)
"""

MAIN = r"""
let ap_words = let c = open_in_bin Sys.argv.(1) in
  let s = really_input_string c (in_channel_length c) in close_in c; ref (String.split_on_char ' ' s)
let ap_next () = match !ap_words with x :: rest -> ap_words := rest; x | [] -> failwith "no more input"
let r_int () = int_of_string (ap_next ())
let r_bool () = ap_next () = "1"
let r_float () = Int64.float_of_bits (Int64.of_string ("0x" ^ ap_next ()))
let r_string () = let s = ap_next () in
  String.init ((String.length s - 1) / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i + 1) 2)))
let r_list r () = let n = r_int () in
  let rec go k = if k = 0 then [] else let x = r () in x :: go (k - 1) in go n
let r_array r () = Array.of_list (r_list r ())
let ap_b = Buffer.create 65536
let ap_hex s = String.iter (fun c -> Printf.bprintf ap_b "%02x" (Char.code c)) s
let ap_cut s = if String.length s > 400 then String.sub s 0 400 else s
let w_int n = Printf.bprintf ap_b "%d" n
let w_bool x = Buffer.add_string ap_b (if x then "true" else "false")
let w_float x = Printf.bprintf ap_b "{\"f\":\"%016Lx\"}" (Int64.bits_of_float x)
let w_string s = if String.length s > 65536 then Printf.bprintf ap_b "{\"x\":\"a string of %d bytes\"}" (String.length s)
  else (Buffer.add_string ap_b "{\"s\":\""; ap_hex s; Buffer.add_string ap_b "\"}")
let w_unit () = Buffer.add_string ap_b "null"
let rec ap_over n l = match l with [] -> false | _ :: t -> n = 0 || ap_over (n - 1) t
let w_list w l = if ap_over 100000 l then Buffer.add_string ap_b "{\"x\":\"a list of more than 100000 elements\"}"
  else (Buffer.add_char ap_b '['; List.iteri (fun i x -> if i > 0 then Buffer.add_char ap_b ','; w x) l; Buffer.add_char ap_b ']')
let w_array w a = if Array.length a > 100000 then Buffer.add_string ap_b "{\"x\":\"an array of more than 100000 elements\"}"
  else w_list w (Array.to_list a)
let ap_where e bt =
  (* the raise point is the first entry; the first entry in the user's file gives the line *)
  let slots = match Printexc.backtrace_slots bt with Some s -> Array.to_list s | None -> [] in
  let file s = match Printexc.Slot.location s with Some l -> l.Printexc.filename | None -> "" in
  let own = match slots with s :: _ -> file s = "ap_shim.ml" | [] -> false in
  let line = match List.find_opt (fun s -> file s = "source.ml") slots with
    | Some s -> (match Printexc.Slot.location s with Some l -> l.Printexc.line_number | None -> 0) | None -> 0 in
  let builtin = match e with
    | Invalid_argument _ | Not_found | Failure _ | Division_by_zero | Match_failure _ | Assert_failure _ | Stack_overflow
    | End_of_file | Sys_error _ | Out_of_memory | Undefined_recursive_module _ -> true
    | _ -> false in
  (own, slots <> [], line, builtin)
"""


def writer(t, role):
    """The OCaml reader ("r") or writer ("w") of a type."""
    return "%s_%s" % (role, t) if isinstance(t, str) else "(%s_%s %s)" % (role, t[0], writer(t[1], role))


def written(t):
    return t if isinstance(t, str) else "%s %s" % (written(t[1]), t[0])


def main_program(meta):
    types = meta["types"]
    n = len(types)
    args = " ".join("a%d" % i for i in range(n))
    row = lambda: "Buffer.add_char ap_b '['; %s; Buffer.add_char ap_b ']'" % "; Buffer.add_char ap_b ','; ".join(
        "%s a%d" % (writer(t, "w"), i) for i, t in enumerate(types))
    return MAIN + """
let ap_f : %s = Source.%s
let () =
  let out = open_out_bin Sys.argv.(2) in
  let left = ref (r_int ()) and calls = ref 0 in
  while !left > 0 && !calls < %d do
    decr left;
    let i = r_int () in
%s    Buffer.clear ap_b;
    Printf.bprintf ap_b "{\\"i\\":%%d,\\"in\\":" i;
    %s;
    (match ap_f %s with
     | r -> incr calls;
       Buffer.add_string ap_b ",\\"st\\":\\"ok\\",\\"r\\":"; %s r;
       Buffer.add_string ap_b ",\\"out\\":"; %s
     | exception e ->
       let bt = Printexc.get_raw_backtrace () in
       let own, known, line, builtin = ap_where e bt in
       Printf.bprintf ap_b ",\\"st\\":\\"%%s\\",\\"own\\":%%b,\\"known\\":%%b,\\"line\\":%%d,\\"builtin\\":%%b,\\"msg\\":\\""
         (match e with Out_of_memory -> "mem" | Stack_overflow -> "stack" | _ -> "exn") own known line builtin;
       ap_hex (ap_cut (Printexc.to_string e)); Buffer.add_char ap_b '"';
       if not own then left := 0);
    Buffer.add_string ap_b "}\\n";
    Buffer.output_buffer out ap_b
  done;
  close_out out
""" % (" -> ".join([written(t) for t in types] + [written(meta["ret"])]), meta["name"], meta["wanted"],
       "".join("    let a%d = %s () in\n" % (i, writer(t, "r")) for i, t in enumerate(types)), row(), args,
       writer(meta["ret"], "w"), row())


def token(v, t):
    """A value as the words the OCaml program reads."""
    if t == "int":
        return str(v)
    if t == "bool":
        return "1" if v else "0"
    if t == "float":
        return struct.pack(">d", v).hex()
    if t == "string":
        return "s" + v.encode("latin-1").hex()
    return " ".join([str(len(v))] + [token(x, t[1]) for x in v])


def decode(v):
    """A value printed by the OCaml program."""
    if isinstance(v, list):
        return [decode(x) for x in v]
    if isinstance(v, dict):
        if "f" in v:
            return struct.unpack(">d", bytes.fromhex(v["f"]))[0]
        if "s" in v:
            return bytes.fromhex(v["s"]).decode("latin-1")
        return Opaque(str(v.get("x", "a value that cannot be shown")))
    return Opaque("the unit value") if v is None else v


def identical(a, b):
    if isinstance(a, list) or isinstance(b, list):
        return isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and all(identical(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and (a == b or (isinstance(a, float) and repr(a) == repr(b)))


def clause(text):
    """A clause as a tree whose string constants are bytes, as the strings of the values are."""
    tree = ast.parse(text, mode="eval").body
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant) and isinstance(n.value, str):
            n.value = octets(n.value)
    return tree


class Stop(Exception):
    """Nothing can be concluded, and why."""


def compile_in(work, compiler, meta):
    """The path of the test program."""
    for name, body in (("ap_shim.ml", SHIM), ("source.ml", meta["source"]), ("ap_main.ml", main_program(meta))):
        with open(os.path.join(work, name), "w", encoding="utf-8", newline="") as fh:
            fh.write(body)

    def step(what, *argv):
        try:
            r = subprocess.run([compiler, "-w", "-a", "-g"] + list(argv), cwd=work, capture_output=True, timeout=60,
                               stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            raise Stop("%s did not finish in 60 seconds" % what)
        if r.returncode:
            rows = [x.strip() for x in r.stderr.decode("utf-8", "replace").split("\n")]
            at = next((k for k, x in enumerate(rows) if x.startswith("Error")), None)
            told = " ".join(x for x in rows[at:] if x) if at is not None else " ".join(rows[-3:])
            line = next((x for x in rows if x.startswith("File ")), "")
            line = re.search(r"lines? (\d+)", line)
            raise Stop("%s failed%s: %s" % (what, " at line " + line.group(1) if line and "source" in argv[-1] else "", told[:200]))
        return r.stdout.decode("utf-8", "replace")
    step("compiling the test program", "-c", "ap_shim.ml")
    interface = step("compiling the file", "-open", "Ap_shim", "-i", "source.ml")
    if not re.search(r"^val\s+%s\s*:" % re.escape(meta["name"]), interface, re.M):
        raise Stop("%s is not a definition of the top level of the file" % meta["name"])
    why = state(blank(meta["source"]), set(meta["functions"]), interface)
    if why:
        raise Stop("not run on generated inputs: %s" % why)
    step("compiling the file", "-open", "Ap_shim", "-c", "source.ml")
    step("compiling the call of the function with the types that were read", "-o", "ap_run", "ap_shim.cmx", "source.cmx", "ap_main.ml")
    return os.path.join(work, "ap_run")


def calls(program, work, meta, keys):
    """The rows of one run of the test program on the cases `keys`."""
    def limit():
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
        except Exception:
            pass
    source, target = os.path.join(work, "cases.txt"), os.path.join(work, "rows.txt")
    with open(source, "w") as fh:
        fh.write(" ".join([str(len(keys))] + [" ".join([k] + [token(v, t) for v, t in zip(meta["cases"][k], meta["types"])])
                                              for k in keys]))
    if os.path.exists(target):
        os.remove(target)
    try:
        r = subprocess.run([program, source, target], cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=LIMIT,
                           stdin=subprocess.DEVNULL, preexec_fn=limit if os.name == "posix" else None)
    except subprocess.TimeoutExpired:
        raise Stop("the calls did not finish in %d seconds" % LIMIT)
    if r.returncode:
        said = [x for x in r.stderr.decode("utf-8", "replace").split("\n") if x.strip()]
        fatal = [x for x in said if x.startswith("Fatal error")]
        if not os.path.exists(target):
            raise Stop("the top-level code of the file failed: %s" % ((fatal or said or ["exit code %d" % r.returncode])[0][:200]))
        raise Stop("the test program ended abnormally (code %d): %s" % (r.returncode, (fatal or said or [""])[0][:200]))
    with open(target, encoding="utf-8") as fh:
        return [json.loads(x) for x in fh if x.strip()]


def judge(row, meta, trees):
    """What one call showed: ("fail", clause, outcome) | ("declined", text) | ("ok", [clause j evaluated])."""
    case = meta["cases"][str(row["i"])]
    if not identical(decode(row["in"]), case):
        raise Stop("the arguments OCaml received are not the generated ones (case %d)" % row["i"])
    if row["st"] == "mem":
        raise Stop("a call ran out of memory")
    if row["st"] != "ok":
        text = bytes.fromhex(row["msg"]).decode("utf-8", "replace").replace('File "source.ml", line', "line")
        if row["own"]:
            if row["builtin"] and unclear_raise(blank(meta["source"])):
                raise Stop("%s was raised by a `raise` whose argument may be an exception that was caught before; the "
                           "function's own decision and a failure cannot be told apart" % text[:120])
            return ("declined", text)
        if not row["known"] and row["st"] != "stack":
            raise Stop("an exception could not be attributed: %s" % text[:120])
        return ("fail", -1, "raises %s%s" % (text[:260], " (line %d)" % row["line"] if row["line"] and "line " not in text else ""))
    result = decode(row["r"])
    env = {"now": dict(zip(meta["params"], decode(row["out"]))), "old": dict(zip(meta["params"], case)), "result": result}
    seen = []
    for j, tree in enumerate(trees):
        try:
            value = truth(evaluate(tree, env))
        except (NoValue, RecursionError):
            seen.append(False)
            continue
        if not value:
            # a function that returns () or changes an argument is judged by the arguments after the call
            after = ["%s = %s" % (p, show(env["now"][p])) for p in meta["params"] if not identical(env["now"][p], env["old"][p])]
            return ("fail", j, ("()" if meta["ret"] == "unit" else show(result)) + (
                " and leaves " + ", ".join(after) if after else ""))
        seen.append(True)
    return ("ok", seen)


def run(path, compiler):
    """Compiles and runs the test program, evaluates the ensures clauses, prints the one JSON line."""
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work = os.path.dirname(os.path.abspath(path))
    trees = [clause(t) for t in meta["ensures"]]
    program = compile_in(work, compiler, meta)
    ran, last = 0, None
    held = [0] * len(trees)
    for row in calls(program, work, meta, list(meta["cases"])):
        got = judge(row, meta, trees)
        if got[0] == "declined":
            last = got[1]
            continue
        if got[0] == "fail":
            # the same input alone, in a fresh process: a failure that needs earlier calls is not one of this input
            again = calls(program, work, meta, [str(row["i"])])
            if len(again) != 1 or judge(again[0], meta, trees)[:2] != got[:2]:
                raise Stop("a failure was not repeated when its input was run alone; the function keeps state between calls")
            return {"ran": ran + 1, "failure": {"case": row["i"], "clause": got[1], "outcome": got[2]}, "held": held}
        ran += 1
        for j, ok in enumerate(got[1]):
            held[j] += 1 if ok else 0
    if ran == 0 and last is not None:
        raise Stop("the function raised an exception of its own (%s) on every input that satisfies the requires clauses" % last[:80])
    return {"ran": ran, "failure": None, "held": held}


if __name__ == "__main__":
    try:
        print(json.dumps(run(sys.argv[1], sys.argv[2])))
    except (Stop, ValueError) as e:
        sys.stderr.write("not tested: %s\n" % re.sub(r"\s+", " ", str(e)))
        sys.exit(3)
    sys.exit(0)


# ------------------------------------------------------------------ the plug-in

from ..langtest import Language, Unreadable      # noqa: E402

CALLS = {"len": 1, "old": 1, "implies": 2, "abs": 1, "tdiv": 2, "rem": 2}


def check(n, params, bound=()):
    """Raises Unreadable unless `evaluate` knows every form in the tree."""
    go = lambda x, b=bound: check(x, params, b)
    if isinstance(n, ast.Constant):
        if type(n.value) not in (bool, int, str, float) or type(n.value) is float and not math.isfinite(n.value):
            raise Unreadable("a constant of another kind")
    elif isinstance(n, ast.Name):
        if n.id not in bound and n.id != "result" and n.id not in params:
            raise Unreadable("the name %s" % n.id)
    elif isinstance(n, ast.BoolOp):
        [go(v) for v in n.values]
    elif isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.Not, ast.USub)):
        go(n.operand)
    elif isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
        go(n.left), go(n.right)
    elif isinstance(n, ast.Compare):
        if any(type(op) not in (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE) for op in n.ops):
            raise Unreadable("a comparison of another kind")
        [go(x) for x in [n.left] + n.comparators]
    elif isinstance(n, ast.Subscript):
        if isinstance(n.slice, ast.Slice):
            raise Unreadable("a slice")
        go(n.value), go(n.slice)
    elif isinstance(n, ast.IfExp):
        go(n.test), go(n.body), go(n.orelse)
    elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
        f, a = n.func.id, n.args
        if f in CALLS and len(a) == CALLS[f] or f in ("min", "max") and a:
            [go(x) for x in a]
        elif f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
            go(a[1]), go(a[2]), check(a[3], params, bound + (a[0].id,))
        elif f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
            g = a[0].generators[0]
            if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                if len(g.iter.args) not in (1, 2) or g.iter.keywords:
                    raise Unreadable("a range with a step")
                [go(x) for x in g.iter.args]
            else:
                go(g.iter)
            check(a[0].elt, params, bound + (g.target.id,))
        else:
            raise Unreadable("the call %s" % f)
    else:
        raise Unreadable("the form %s" % type(n).__name__)


NAME = re.compile(r"[a-z_][\w']*")


def closing(b, i):
    """The position after the bracket that closes the one at i."""
    depth = 0
    for j in range(i, len(b)):
        if b[j] in "([{":
            depth += 1
        elif b[j] in ")]}":
            depth -= 1
            if depth == 0:
                return j + 1
    raise ValueError("a bracket is not closed")


def until(b, i, stop):
    """The position of `stop` ("=" or "->") outside brackets, from i on."""
    depth = 0
    for j in range(i, len(b)):
        if b[j] in "([{":
            depth += 1
        elif b[j] in ")]}":
            depth -= 1
        elif depth == 0 and b.startswith(stop, j):
            return j
    raise ValueError("no %s after the parameters" % stop)


def arrows(t):
    """The parts of a type at its outer arrows."""
    out, i = [], 0
    while True:
        try:
            j = until(t, i, "->")
        except ValueError:
            return out + [t[i:].strip()]
        out.append(t[i:j].strip())
        i = j + 2


def read_type(t):
    """"int" | "bool" | "string" | "float" | ("list", type) | ("array", type), or None."""
    t = re.sub(r"\s+", " ", t or "").strip()
    if t.startswith("(") and closing(t, 0) == len(t):
        return read_type(t[1:-1])
    m = re.match(r"^(.+?) ?\b(list|array)$", t, re.S)
    if m and (m.group(1)[-1] == ")" or t[len(m.group(1))] == " "):
        inner = read_type(m.group(1))
        return (m.group(2), inner) if inner else None
    return t if t in ("int", "bool", "string", "float") else None


def parameters(b, i, stop):
    """Reads parameters from i to `stop`: ([(name, type or None)], result type or None, end, why not)."""
    params = []
    while True:
        while i < len(b) and b[i].isspace():
            i += 1
        if b.startswith(stop, i):
            return params, None, i + len(stop), None
        if i >= len(b):
            raise ValueError("a definition does not end")
        if b[i] == ":":
            j = until(b, i + 1, stop)
            return params, re.sub(r"\s+", " ", b[i + 1:j]).strip(), j + len(stop), None
        if b[i] in "~?":
            m = NAME.search(b, i)
            return params, None, i, "%s%s (%s argument)" % (b[i], m.group(0) if m else "", "a labelled" if b[i] == "~" else "an optional")
        if b[i] == "(":
            j = closing(b, i)
            inner = b[i + 1:j - 1].strip()
            m = re.match(r"^([a-z_][\w']*)\s*(?::\s*(.+))?$", inner, re.S)
            if inner == "":
                return params, None, i, "() (a unit argument)"
            if re.match(r"^type\b", inner):
                return params, None, i, "(%s) (a polymorphic function)" % inner
            if re.match(r"^module\b", inner):
                return params, None, i, "(%s) (a module argument)" % re.sub(r"\s+", " ", inner)
            if not m or m.group(1) == "_":
                return params, None, i, "parameter %d (a pattern, not a name)" % (len(params) + 1)
            params.append((m.group(1), re.sub(r"\s+", " ", m.group(2)).strip() if m.group(2) else None))
            i = j
            continue
        m = NAME.match(b, i)
        if not m or m.group(0) == "_":
            return params, None, i, "parameter %d (a pattern, not a name)" % (len(params) + 1)
        params.append((m.group(0), None))
        i = m.end()


OUTSIDE = r"(?:Unix|UnixLabels|Sys|Random|Obj|Domain|Thread|Mutex|Condition|Semaphore|Effect|Gc|Weak|Ephemeron|Marshal|Dynlink|" \
          r"Filename|Printexc|Callback|Arg|Runtime_events|In_channel|Out_channel|Digest|CamlinternalOO|CamlinternalLazy)\b"


class OCaml(Language):
    name = "ocaml"
    suffixes = (".ml",)
    needs = ("ocamlopt",)
    file = "unit.json"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # Nothing that reaches outside the function, is random or runs in parallel is run on generated
    # inputs. The patterns are read on the raw text: one in a comment refuses the file too.
    refuse = (
        r"\b" + OUTSIDE + r"(?=\s*\.)", r"(?:\bopen!?|\binclude|\bmodule|=|\()\s*" + OUTSIDE,
        r"^\s*external\b", r"^\s*include\b", r"^\s*#\s*(?:\d|[a-z]+\b)",
        r"\bopen_(?:in|out)\w*", r"\bstdin\b", r"\bread_(?:line|int|float)\w*", r"(?<![\w.])exit\s*(?:\d|\()", r"\bat_exit\b",
        r"\bdo_at_exit\b", r"\bScanf\s*\.\s*(?:scanf|Scanning)\b", r"\bunsafe_\w+", r"\bHashtbl\s*\.\s*randomize\b",
        # the names that Ap_shim defines must not be reached around it
        r"\b(?:open!?|=)\s*Stdlib\b(?!\s*\.)", r"\bStdlib\s*\.\s*(?:raise\w*|failwith|invalid_arg|exit|\()",
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        clean = blank(text)
        out = []
        for k, s, e in regions(clean):
            m = LET.match(clean, s)
            if k not in ("let", "and") or not m or m.group(1) in ("_", "rec") or re.compile(r"\s*(?:,|::|as\b)").match(clean, m.end()):
                continue            # not a definition, or one of a pattern
            f = self.signature(text, clean[:e], m.group(1), s, m.end())
            if f:
                out.append(f)
        for f in out:
            # a second definition of the name, wherever it starts, may be the one the file exports
            again = len(re.findall(r"^[ \t]*(?:let(?:[ \t]+rec)?|and)\s+%s(?![\w'])" % re.escape(f["name"]), clean, re.M))
            if again > 1:
                f["params"] = [("%s (a name defined more than once in the file)" % f["name"], None)] + f["params"]
        return out

    def signature(self, text, b, name, start, at):
        """The function whose `let` starts at `start`, or None for a value that is not a function."""
        said = self.comment_type(text, start, name)
        ret = None
        try:
            params, ret, end, why = parameters(b, at, "=")
            if not params and not why:
                whole, ret = ret, None
                body = re.compile(r"[\s(]*(fun|function)\b").match(b, end)
                if not body:
                    return None
                if body.group(1) == "function":
                    params, why = [], "the argument of `function` (give it a name: let %s (x : int) ... = match x with ...)" % name
                else:
                    params, ret, _, why = parameters(b, body.end(), "->")
                if whole and re.search(r"'|\btype\b", whole):
                    why = why or "%s (a polymorphic type)" % whole
                said = whole or said
        except ValueError as e:
            params, why = [], "a parameter (%s)" % e
        parts = arrows(said) if said else []
        if len(parts) > len(params) and not why:
            params = [(p, t or parts[i]) for i, (p, t) in enumerate(params)]
            ret = ret or " -> ".join(parts[len(params):])
        listed, types = [], []
        for p, t in params:
            tree = read_type(t) if t else None
            types.append(tree)
            if t is None:
                listed.append(("%s (write its type: (%s : int))" % (p, p), None))
            elif tree is None:
                listed.append(("%s (the type %s%s)" % (p, t, ", which is polymorphic" if "'" in t else ""), None))
            elif p == "result":
                listed.append(("result (a parameter with the name of the returned value)", None))
            else:
                listed.append((p, t))
        if len({p for p, _ in params}) != len(params):
            why = why or "a parameter name used twice"
        if why:
            listed.append((why, None))
        elif not ret:
            listed.append(("the result (write its type: let %s ... : int = ...)" % name, None))
        elif not (ret == "unit" or read_type(ret)):
            listed.append(("the result (the type %s)" % ret, None))
        return {"name": name, "line": text.count("\n", 0, start) + 1, "params": listed, "ret": ret, "types": types}

    @staticmethod
    def comment_type(text, start, name):
        """The type from `(* val name : type *)` in the comment lines directly above."""
        for row in reversed(text[:start].split("\n")[:-1]):
            if not re.match(r"^\s*(?:\(\*|\*)", row):
                return None
            m = re.match(r"^\s*\(\*+\s*val\s+%s\s*:\s*(.+?)\s*\*\)\s*$" % re.escape(name), row)
            if m:
                return m.group(1)
        return None

    def kind(self, t):
        tree = read_type(t)

        def of(x):
            return {"string": "str"}.get(x, x) if isinstance(x, str) else "list:" + of(x[1])
        return of(tree) if tree else None

    # --- clauses and values ------------------------------------------------------------
    def expr(self, n, params, bound=(), old=False):
        """A clause is not printed as OCaml. It is checked to be one `evaluate` knows and handed on as
        text; `run` evaluates it exactly."""
        check(n, params, tuple(bound))
        return ast.unparse(n)

    def value(self, v, t):
        """A generated or given value as the exact value OCaml will hold, or Unreadable."""
        if t == "int" and type(v) is int and INTS[0] <= v <= INTS[1]:
            return v
        if t == "bool" and isinstance(v, bool):
            return v
        if t == "float" and type(v) in (int, float):
            try:
                return float(v)
            except OverflowError:
                pass
        if t == "string" and isinstance(v, str):
            try:
                return octets(v)
            except UnicodeEncodeError:
                pass
        if isinstance(t, tuple) and isinstance(v, list):
            return [self.value(x, t[1]) for x in v]
        raise Unreadable("a value that is not a %s" % written(t))

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        """The description of the run (JSON); `run` writes the OCaml files from it."""
        params = [p for p, _ in fn["params"]]
        trees = [clause(t) for t in requires]
        kept = {}
        for i, case in enumerate(cases):
            try:
                case = [self.value(v, t) for v, t in zip(case, fn["types"])]
                env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
                if not all(truth(evaluate(t, env)) for t in trees):
                    continue
            except (Unreadable, NoValue, RecursionError):
                continue
            kept[str(i)] = case
            if len(kept) >= WANTED * 3:
                break
        ret = "unit" if fn["ret"] == "unit" else read_type(fn["ret"])
        return json.dumps({"name": fn["name"], "params": params, "types": fn["types"], "ret": ret, "ensures": list(ensures),
                           "cases": kept, "wanted": WANTED, "source": source, "functions": [f["name"] for f in self.functions(source)]})

    def command(self, path, work):
        from ..backends import find_tool
        # three compilations of at most 60 seconds and two runs
        return [([sys.executable, "-I", os.path.abspath(__file__), path, find_tool("ocamlopt") or "ocamlopt"], 240 + 2 * LIMIT)]

    def environment(self, work):
        env = Language.environment(self, work)
        for key in ("OCAMLPARAM", "OCAMLRUNPARAM", "CAMLRUNPARAM", "OCAMLFLAGS", "BUILD_PATH_PREFIX_MAP", "OCAML_COLOR"):
            env.pop(key, None)          # these change how the compiler or the program behaves
        return env


LANGUAGE = OCaml()
