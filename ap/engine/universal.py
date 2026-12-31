"""Universal mode, first version: verify a function through its real executions.

The function is never translated by hand-written lowering. A small tracer for
its language runs the real function on concrete inputs and records every
primitive operation and every branch. The trace is replayed symbolically, so
each executed path yields a path condition and a result that hold for every
input taking that path. Paths are explored until none is left (each branch is
flipped with Z3 and the new input is run for real), and the contract is checked
on every path.

Statuses:
  counterexample_confirmed  a real execution failed, or broke an ensures clause
  paths_proved              every feasible path was executed and replayed, and
                            the contract holds on each for all its inputs
  bounded_no_violation      the path budget ran out first; not a proof
  inconclusive / unsupported  no claim

Trusted for paths_proved: the tracer of the language (its table of operator
meanings), the replay below, Z3, and that the function's behaviour depends
only on its arguments. Every explored input is also run without the tracer and
the two results compared; a difference withdraws any proof.
"""
import ast
import copy
import json
import os
import re
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import threading
import time

import z3

from . import procs, api, ir, names as names_check, rounding, spec as spec_lang, state, unfixed
from .vc import decode, sval

try:
    # An optional shortcut of Z3 5 for nonlinear arithmetic. On powers it can compute with ever larger numbers, and there it
    # looks neither at its time limit nor at an interruption. Without it an answer may be "unknown", never a different one.
    z3.set_param("smt.arith.nl.grobner_gcd_test", False)
except z3.Z3Exception:      # an older Z3, which does not have it
    pass

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sym")


class Refused(Exception):
    """The function is outside what this version traces."""


# ---------------------------------------------------------------- terms

def fdiv(a, b):
    return z3.If(b > 0, a / b, (-a) / (-b))


def tdiv(a, b):
    return z3.If(a >= 0, z3.If(b > 0, a / b, -(a / (-b))), z3.If(b > 0, -((-a) / b), (-a) / (-b)))


def wrap(width, signed, a):
    m = 1 << width
    r = a % m
    return z3.If(r >= m // 2, r - m, r) if signed else r


def bits(a, b, name, width, signed):
    """A C bitwise operator or shift on the two's-complement form of two integers of this width.
    The tracer has already checked that a shift count lies in 0..width-1."""
    x, y = z3.Int2BV(a, width), z3.Int2BV(b, width)
    r = {"and": lambda: x & y, "or": lambda: x | y, "xor": lambda: x ^ y, "shl": lambda: x << y,
         "ashr": lambda: x >> y, "lshr": lambda: z3.LShR(x, y)}[name]()
    return z3.BV2Int(r, bool(signed))


OPS = {
    "add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "neg": lambda a: -a,
    "fdiv": fdiv, "fmod": lambda a, b: a - b * fdiv(a, b), "tdiv": tdiv, "trem": lambda a, b: a - b * tdiv(a, b),
    "eq": lambda a, b: a == b, "ne": lambda a, b: a != b, "lt": lambda a, b: a < b, "le": lambda a, b: a <= b,
    "gt": lambda a, b: a > b, "ge": lambda a, b: a >= b, "and": z3.And, "or": z3.Or, "not": z3.Not,
    "b2i": lambda a: z3.If(a, z3.IntVal(1), z3.IntVal(0)),
    "sel": lambda a, i: z3.Select(a, i), "sto": lambda a, i, v: z3.Store(a, i, v),
    "karr_int": lambda: z3.K(z3.IntSort(), z3.IntVal(0)),
    "karr_str": lambda: z3.K(z3.IntSort(), z3.StringVal("")),
    "karr_bool": lambda: z3.K(z3.IntSort(), z3.BoolVal(False)), "scode": lambda a: char_code(a),
    "slen": z3.Length, "ssub": lambda s, a, n: z3.SubString(s, a, n), "sat": lambda s, i: z3.SubString(s, i, 1), "scat": z3.Concat,
    "sin": lambda a, b: z3.Contains(b, a), "spre": z3.PrefixOf, "ssuf": z3.SuffixOf,
    "sidx": lambda s, t: z3.IndexOf(s, t, 0), "slt": lambda a, b: str_order(a, b, True), "sle": lambda a, b: str_order(a, b, False),
    # Python float: IEEE double, round to nearest even. Conversions are only emitted inside the
    # ranges where they are exact (see to_float and f2i in the Python tracer).
    "f_add": lambda a, b: z3.fpAdd(z3.RNE(), a, b), "f_sub": lambda a, b: z3.fpSub(z3.RNE(), a, b),
    "f_mul": lambda a, b: z3.fpMul(z3.RNE(), a, b), "f_div": lambda a, b: z3.fpDiv(z3.RNE(), a, b),
    "f_neg": z3.fpNeg, "f_abs": z3.fpAbs, "f_eq": z3.fpEQ, "f_ne": lambda a, b: z3.Not(z3.fpEQ(a, b)),
    "f_lt": z3.fpLT, "f_le": z3.fpLEQ, "f_gt": z3.fpGT, "f_ge": z3.fpGEQ, "f_nan": z3.fpIsNaN, "f_inf": z3.fpIsInf,
    "i2f": lambda a: z3.fpSignedToFP(z3.RNE(), z3.Int2BV(a, 64), z3.Float64()),
    "f2i_rtz": lambda a: z3.BV2Int(z3.fpToSBV(z3.RTZ(), a, z3.BitVecSort(64)), True),
    "f2i_rne": lambda a: z3.BV2Int(z3.fpToSBV(z3.RNE(), a, z3.BitVecSort(64)), True),
}
SORTS = {"int": z3.IntSort, "bool": z3.BoolSort, "str": z3.StringSort, "float": z3.Float64}
DEFAULT = {"int": 0, "bool": False, "str": "", "float": 0.0}
NONE = ("none",)


def lookup(i, values, at=0):
    """The value of a constant table at an index that is known to lie inside it."""
    if all(v == values[0] for v in values):
        return z3.IntVal(values[0])
    half = len(values) // 2
    return z3.If(i < at + half, lookup(i, values[:half], at), lookup(i, values[half:], at + half))


def one_char(t):
    """Whether a string term is, by its form, at most one character long."""
    if z3.is_string_value(t):
        return len(t.as_string()) <= 1 and len(decode(t.as_string())) <= 1
    return (z3.is_app(t) and t.decl().kind() == z3.Z3_OP_SEQ_EXTRACT and z3.is_int_value(t.arg(2))
            and t.arg(2).as_long() == 1)


def char_code(a):
    """ord() of a one-character string. The solver's alphabet ends at U+2FFFF and Python's at
    U+10FFFF: the solver's last character stands for every character from there up, so its code
    is any number in that range, not one number. Nothing false about ord() of a high character
    can then be proved."""
    code, high = z3.StrToCode(a), z3.FreshInt("high_code")
    clipped = z3.If(high < 0x2FFFF, z3.IntVal(0x2FFFF), z3.If(high > 0x10FFFF, z3.IntVal(0x10FFFF), high))
    return z3.If(code == 0x2FFFF, clipped, code)


def str_order(a, b, strict):
    """Python orders strings by code point. Between two strings of at most one character that
    is the order of their codes, with -1 for the empty string, which the solver decides far
    faster than the order of strings."""
    if one_char(a) and one_char(b):
        x, y = z3.StrToCode(a), z3.StrToCode(b)
        return x < y if strict else x <= y
    return a < b if strict else a <= b


def value(v):
    if isinstance(v, bool):
        return z3.BoolVal(v)
    if isinstance(v, str):
        return sval(v)
    return z3.FPVal(v, z3.Float64()) if isinstance(v, float) else z3.IntVal(v)


def is_fp(t):
    return z3.is_expr(t) and t.sort().kind() == z3.Z3_FLOATING_POINT_SORT


SCALAR_KINDS = ("int", "bool", "str", "float")


def find_def(tree, name):
    """(function node, class node or None) for `f` or `Class.method`."""
    owner, _, last = name.rpartition(".")
    for n in tree.body:
        if not owner and isinstance(n, ast.FunctionDef) and n.name == name:
            return n, None
        if owner and isinstance(n, ast.ClassDef) and n.name == owner:
            for m in n.body:
                if isinstance(m, ast.FunctionDef) and m.name == last:
                    return m, n
    return None, None


# Built-in exception classes that a class of the file may extend. Not OSError and its kin, whose constructor chooses the
# class, nor those that Gate does not accept by name.
EXTENDED = {"Exception", "ValueError", "TypeError", "KeyError", "IndexError", "LookupError", "ArithmeticError", "RuntimeError",
            "ZeroDivisionError", "OverflowError", "AssertionError", "NotImplementedError", "UserWarning", "Warning"}


def class_forms(tree, foreign=None, depth=0):
    """The classes this version can define: {name: {fields, mode, parent, error}}. A class may extend one class of the file
    that stands before it, or a built-in exception (`error`: its objects are raised, never made as arguments).
    mode "fields": a dataclass with the generated constructor, so every state its field types
    allow is a state the constructor produces. mode "init": the object is whatever a written
    constructor makes of its arguments, which need not be every state the class can be in."""
    out, seen, foreign = {}, set(), foreign or {}
    typed = {a.asname or a.name for n in tree.body if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "typing"
             for a in n.names if a.name == "Generic"}
    abstract = {a.asname or a.name for n in tree.body if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "abc"
                for a in n.names if a.name == "ABC" and a.asname is None}
    given = {x.name for x in tree.body if isinstance(x, (ast.ClassDef, ast.FunctionDef))}
    for c in tree.body:
        if not isinstance(c, ast.ClassDef):
            continue
        if c.name in seen:          # defined twice: which one is meant depends on the place
            out.pop(c.name, None)
            continue
        seen.add(c.name)
        # Generic[T] as the last base gives the class nothing that a run could show
        generic = [b for b in c.bases[-1:] if isinstance(b, ast.Subscript) and isinstance(b.value, ast.Name) and b.value.id in typed - given]
        bases = [b for b in c.bases if b not in generic]
        if c.keywords or len(bases) > 1:
            continue
        base = bases[0].id if bases and isinstance(bases[0], ast.Name) else None
        above, error, before = None, False, {"fields": [], "mode": None, "data": False}
        if bases and not (base in {"object"} | abstract and base not in given):
            if base in out:
                above, error, before = base, out[base]["error"], out[base]
            elif base in foreign and foreign[base][0] == "from" and base not in given and depth < 4:
                before = foreign_form(foreign[base], depth)
                if before is None:
                    continue
                above, error = base, before["error"]
            elif base in EXTENDED and base not in given:
                error = True
            else:
                continue
        decos = [ast.unparse(d) for d in c.decorator_list]
        if any(not re.fullmatch(r"dataclass(\((frozen|eq|order|repr)=(True|False)(, (frozen|eq|order|repr)=(True|False))*\))?", d)
               for d in decos) or decos and error:
            continue
        methods = {m.name: m for m in c.body if isinstance(m, ast.FunctionDef)}
        init = methods.get("__init__")
        if {"__new__", "__setattr__", "__getattr__", "__getattribute__", "__del__", "__slots__", "__init_subclass__",
                "__set_name__", "__class_getitem__"} & set(methods):
            continue
        data, named, free = bool(decos), before.get("named", []), before.get("free", [])
        if decos:
            body = ast.unparse(c)
            if init or "InitVar" in body or "init=False" in body or "kw_only" in body or "KW_ONLY" in body:
                continue
            if above and not before["data"] and before["fields"]:
                continue            # the generated constructor does not call the written one
            fields = dict(before["fields"] if before["data"] else [])
            fields.update((x.target.id, x.annotation) for x in c.body
                          if isinstance(x, ast.AnnAssign) and isinstance(x.target, ast.Name)
                          and "ClassVar" not in ast.unparse(x.annotation))
            fields, named = list(fields.items()), []
            free = [x.target.id for x in c.body if isinstance(x, ast.AnnAssign) and isinstance(x.target, ast.Name) and x.value is not None]
            mode = "init" if "__post_init__" in methods or before["mode"] == "init" else "fields"
        elif init:
            a = init.args
            fields, mode = [(x.arg, x.annotation) for x in (a.posonlyargs + a.args)[1:] + a.kwonlyargs], "init"
            named = [x.arg for x in a.kwonlyargs]
            plain_ = (a.posonlyargs + a.args)[1:]
            free = [x.arg for x in plain_[len(plain_) - len(a.defaults):] if x not in a.posonlyargs] if a.defaults else []
            free += [x.arg for x, d in zip(a.kwonlyargs, a.kw_defaults) if d is not None]
            if a.posonlyargs:
                free = []
        elif above:
            fields, mode, data = before["fields"], before["mode"], before["data"]
        else:
            fields, mode = [], "init"
        out[c.name] = {"fields": fields, "mode": mode, "parent": above, "error": error, "data": data,
                       "named": named, "free": free, "generic": generic}
    return out


FORMS = {}


def foreign_form(entry, depth):
    """The form of a class that another file of the project defines. What its notes name is meant in that file, so only
    plain types are taken over."""
    _, _, attr, file, _ = entry
    try:
        with open(file, encoding="utf-8") as fh:
            text = fh.read()
        if (file, text) not in FORMS:
            tree = ast.parse(text)
            FORMS[(file, text)] = class_forms(tree, local_imports(tree, file), depth + 1)
    except (OSError, SyntaxError, ValueError, RecursionError):
        return None
    got = FORMS[(file, text)].get(attr)
    return got and dict(got, generic=[], fields=[(n, a if annotation_kind(a) is not None else None) for n, a in got["fields"]])


def class_table(tree):
    """Those of the classes whose objects can be built from typed values."""
    return {k: v for k, v in class_forms(tree, local_imports(tree, SOURCE[0])).items() if not v["error"]}


# What the constructor accepts, exactly, apart from the last days of short months.
PARTS = {"year": (1, 9999), "month": (1, 12), "day": (1, 31), "hour": (0, 23), "minute": (0, 59), "second": (0, 59)}
SEQ = 3     # composite sequences are tried up to this length; a result over them is never a proof
MAKERS = {"date": [("year", "int"), ("month", "int"), ("day", "int")],
          "datetime": [("year", "int"), ("month", "int"), ("day", "int"), ("hour", "int"), ("minute", "int"),
                       ("second", "int")],
          "timedelta": [("days", "int"), ("seconds", "int")],
          "path": [("text", "str")]}
INJECTED = {"typing": {"Dict", "List", "Optional", "Tuple", "Set", "FrozenSet", "Any", "Union", "Sequence", "Iterable",
                       "Mapping", "Callable", "Iterator", "Final"},
            "dataclasses": {"dataclass", "field"}, "datetime": {"date", "datetime", "timedelta"},
            "pathlib": {"Path", "PurePath", "PurePosixPath"}, "abc": {"ABC", "abstractmethod"}}


# names of types that the tester supplies as well (sym/py_test.py)
RUN_INJECTED = {"typing": {"TypeVar", "Literal", "MutableSequence", "MutableMapping", "AbstractSet", "Collection"},
                "collections.abc": {"Sequence", "Iterable", "Mapping", "MutableSequence", "MutableMapping", "Collection", "Set", "Callable",
                                    "Iterator"}}


def layout(names, kinds, classes):
    """The flat list of solver inputs [(path, kind)] and, per parameter, how to rebuild the
    argument from them: an index, ["obj", class, [[field, shape], ...]], ["tuple", [shape, ...]],
    ["seq", constructor, index of the length, [shape, ...]] or ["make", name, [[part, shape], ...]].
    Also the ranges some flat inputs are confined to: [(index, low, high)]."""
    flat, ranges = [], []

    def place(path, kind, depth):
        if depth > 3:
            raise Refused("values nested more than three deep (%s)" % path)
        if isinstance(kind, list) and kind[0] == "tuple":
            return ["tuple", [place("%s[%d]" % (path, i), k, depth + 1) for i, k in enumerate(kind[1])]]
        if isinstance(kind, list) and kind[0] == "seq":
            n = len(flat)
            flat.append((path + ".len", "int"))
            ranges.append((n, 0, SEQ))
            items = []
            for i in range(SEQ):
                before = len(flat)
                items.append(place("%s[%d]" % (path, i), kind[2], depth + 1))
                if kind[1] == "bytes":
                    ranges.append((before, 0, 255))
            return ["seq", kind[1], n, items]
        if isinstance(kind, list) and kind[0] == "any":
            at = len(flat)
            flat.extend([(path + ".kind", "int"), (path + ".bool", "bool"), (path + ".int", "int"),
                         (path + ".str", "str"), (path + ".float", "float")])
            ranges.append((at, 0, 6))
            return ["any", at]
        if isinstance(kind, list) and kind[0] == "default":
            return ["default"]
        if isinstance(kind, list) and kind[0] == "make":
            parts = []
            for f, k in MAKERS[kind[1]]:
                if f in PARTS:
                    ranges.append((len(flat), *PARTS[f]))
                parts.append([f, place(path + "." + f, k, depth + 1)])
            return ["make", kind[1], parts]
        if kind.startswith("obj:"):
            cls = kind[4:]
            if depth > 3:
                raise Refused("objects nested more than three deep (%s)" % path)
            parts, left = [], []
            for fname, ann in classes[cls]["fields"]:
                fk = annotation_kind(ann, classes)
                if fk is None and fname in classes[cls]["free"]:
                    left.append(fname)      # an argument of another type that may be left out: it keeps its default
                    continue
                if fk is None:
                    raise Refused("%s.%s has no declared type that this version traces" % (cls, fname))
                parts.append([fname, place(path + "." + fname, fk, depth + 1)])
            by_name = [f for f, _ in parts if f in classes[cls]["named"] or left]
            if left:                        # then not every state of the class is reached
                classes[cls] = dict(classes[cls], mode="init", left=left)
            return ["obj", cls, parts, by_name]
        flat.append((path, kind))
        return len(flat) - 1
    return flat, [place(n, k, 0) for n, k in zip(names, kinds)], ranges


def build(shape, values, classes):
    """An argument as the clause compiler sees it, from flat solver terms."""
    if isinstance(shape, int):
        return values[shape]
    if shape[0] == "obj":
        return ("obj", {f: build(sub, values, classes) for f, sub in shape[2]}, classes[shape[1]]["mode"], shape[1])
    if shape[0] == "seq":
        return ("seq", values[shape[2]])        # only its length can be named in a clause
    return ("opaque",)


def children(shape):
    if isinstance(shape, int) or shape[0] in ("any", "default"):
        return []
    if shape[0] in ("obj", "make"):
        return [sub for _, sub in shape[2]]
    return shape[1] if shape[0] == "tuple" else shape[3]


def objects_in(shape):
    own = [shape[1]] if not isinstance(shape, int) and shape[0] == "obj" else []
    return own + [c for sub in children(shape) for c in objects_in(sub)]


def sequences_in(shape):
    own = [shape[1]] if not isinstance(shape, int) and shape[0] == "seq" else (
        ["value of any type"] if not isinstance(shape, int) and shape[0] == "any" else [])
    return own + [c for sub in children(shape) for c in sequences_in(sub)]


def annotation_kind(node, classes=None):
    """The tracer's name for a Python annotation, or None when this version has no proxy for it."""
    if node is None:
        return None
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        try:
            return annotation_kind(ast.parse(node.value, mode="eval").body, classes)
        except SyntaxError:
            return None
    if isinstance(node, ast.Name):
        if classes and node.id in classes:
            return "obj:" + node.id
        if node.id == "bytes":
            return ["seq", "bytes", "int"]
        if node.id in ("date", "datetime", "timedelta"):
            return ["make", node.id]
        if node.id in ("Path", "PurePath", "PurePosixPath"):
            return ["make", "path"]
        if node.id in ("Any", "object"):
            return ["any"]
        if node.id in ("list", "List"):
            return ["seq", "list", ["any"]]
        if node.id in ("dict", "Dict"):
            return ["seq", "dict", ["tuple", ["str", ["any"]]]]
        return node.id if node.id in SCALAR_KINDS else None
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        sides = [node.left, node.right]
        rest = [x for x in sides if not (isinstance(x, ast.Constant) and x.value is None)]
        inner = annotation_kind(rest[0]) if len(rest) == 1 else None
        return "opt:" + inner if optional(inner) else None
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        head = node.value.id
        args = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
        if head in ("list", "List", "Sequence") and len(args) == 1:
            inner = annotation_kind(args[0], classes)
            if inner in SCALAR_KINDS and head != "Sequence":
                return "list:" + inner
            return ["seq", "list", inner] if inner is not None else None
        if head in ("set", "Set", "frozenset", "FrozenSet") and len(args) == 1:
            inner = annotation_kind(args[0], classes)
            return ["seq", "set" if head in ("set", "Set") else "frozenset", inner] if inner in SCALAR_KINDS else None
        if head in ("tuple", "Tuple") and args:
            if len(args) == 2 and isinstance(args[1], ast.Constant) and args[1].value is Ellipsis:
                inner = annotation_kind(args[0], classes)
                return ["seq", "tuple", inner] if inner is not None else None
            inner = [annotation_kind(x, classes) for x in args]
            return ["tuple", inner] if None not in inner else None
        if head in ("dict", "Dict", "Mapping") and len(args) == 2:
            k, v = annotation_kind(args[0]), annotation_kind(args[1], classes)
            if k in ("int", "str") and v in SCALAR_KINDS and head != "Mapping":
                return "dict:%s:%s" % (k, v)
            # any other value type: a few real dicts are built and tried, which is never a proof
            return ["seq", "dict", ["tuple", [k, v]]] if k in ("int", "str") and v is not None else None
        if head == "Optional" and len(args) == 1:
            inner = annotation_kind(args[0])
            return "opt:" + inner if optional(inner) else None
        if head == "Union" and len(args) == 2:
            rest = [x for x in args if not (isinstance(x, ast.Constant) and x.value is None)]
            inner = annotation_kind(rest[0]) if len(rest) == 1 else None
            return "opt:" + inner if optional(inner) else None
    return None


def optional(inner):
    return isinstance(inner, str) and not inner.startswith(("opt", "obj"))


def from_default(node):
    """The type of a parameter that has no annotation but a constant default of a scalar type."""
    if isinstance(node, ast.Constant) and type(node.value) in (int, bool, str, float):
        return type(node.value).__name__
    return None


def assumed_types(tree, name):
    """[(parameter, type)] taken from defaults: an assumption about callers, said in the result."""
    n, _ = find_def(tree, name)
    if n is None:
        return []
    params = n.args.posonlyargs + n.args.args
    defaults = [None] * (len(params) - len(n.args.defaults)) + list(n.args.defaults)
    return [(x.arg, from_default(d)) for x, d in zip(params, defaults) if x.annotation is None and from_default(d)]


def python_kinds(tree, name, classes):
    n, owner = find_def(tree, name)
    if n is None:
        return None
    a = n.args
    params = a.posonlyargs + a.args + a.kwonlyargs
    kinds = [annotation_kind(x.annotation, classes) for x in params]
    defaults = [None] * (len(params) - len(a.kwonlyargs) - len(a.defaults)) + list(a.defaults) + list(a.kw_defaults)
    for k, (x, d) in enumerate(zip(params, defaults)):
        if x.annotation is None and from_default(d):
            kinds[k] = from_default(d)
        elif x.annotation is not None and kinds[k] is None and d is not None and not a.posonlyargs:
            kinds[k] = ["default"]      # of a type without a proxy, and it may be left out: never a proof
    kinds += [["default"] for x in (a.vararg, a.kwarg) if x]
    static = any(isinstance(d, ast.Name) and d.id == "staticmethod" for d in n.decorator_list)
    if owner is not None and params and not static:
        kinds[0] = "obj:" + owner.name if owner.name in classes else None
    return kinds


def kind_of(t):
    """The tracer's name for a parameter type, or None when this version has no proxy for it."""
    if t is None:
        return None
    if t.kind in ("bool", "str"):
        return t.kind
    if t.kind in ("int", "bv"):
        return "int"
    if ir.is_map(t):
        k, v = kind_of(t.elem.parts[0]), kind_of(t.elem.parts[1])
        return "dict:%s:%s" % (k, v) if k in ("int", "str") and v in ("int", "str", "bool") else None
    if t.kind == "ref" and t.elem is not None and t.elem.kind in ("int", "bool"):
        return "list:" + t.elem.kind
    if t.kind == "ref" and t.elem is not None and t.elem.kind == "bv" and t.elem.width in (8, 16, 32, 64):
        return "list:int"       # an array of machine integers: its elements are kept within their type
    return None


def symbol(k, kind):
    """The solver's view of input k: a term, or (tag, array, array-or-length)."""
    parts = kind.split(":")
    if parts[0] == "opt":
        return ("opt", z3.Bool("in%d.none" % k), symbol(k, kind[4:]))
    if parts[0] == "list":
        return ("list", z3.Array("in%d.arr" % k, z3.IntSort(), SORTS[parts[1]]()), z3.Int("in%d.len" % k))
    if parts[0] == "dict":
        return ("dict", z3.Array("in%d.has" % k, SORTS[parts[1]](), z3.BoolSort()),
                z3.Array("in%d.val" % k, SORTS[parts[1]](), SORTS[parts[2]]()))
    return z3.Const("in%d" % k, SORTS[kind]())


def ground(kind, v):
    """A concrete argument as solver terms, for evaluating a clause on a real run."""
    parts = kind.split(":")
    if parts[0] == "opt":
        inner = kind[4:]
        blank = [] if inner.split(":")[0] in ("list", "dict") else DEFAULT[inner]
        return ("opt", z3.BoolVal(v is None), ground(inner, blank if v is None else v))
    if parts[0] == "list":
        arr = z3.K(z3.IntSort(), value(DEFAULT[parts[1]]))
        for i, x in enumerate(v):
            arr = z3.Store(arr, i, value(x))
        return ("list", arr, z3.IntVal(len(v)))
    if parts[0] == "dict":
        has = z3.K(SORTS[parts[1]](), z3.BoolVal(False))
        val = z3.K(SORTS[parts[1]](), value(DEFAULT[parts[2]]))
        for a, b in v:
            has, val = z3.Store(has, value(a), True), z3.Store(val, value(a), value(b))
        return ("dict", has, val)
    return value(v)


def clause(e, env):
    """An AIR clause as a Z3 term over the inputs and the result."""
    k = e[0]
    if k == "const":
        return value(e[1])
    if k in ("oldvar", "oldlen", "oldload"):
        # the value on entry: the same as now, except for an array the function has written
        entry = dict(env, **env.get("$old", {}))
        if k == "oldvar":
            return clause(("var", e[1]), entry)
        if k == "oldlen":
            return clause(("len", ("var", e[1][1])), entry)
        return clause(("load", e[1], ("var", e[2][1]), e[3]), entry)
    if k == "var":
        if e[1] == "$result" and env.get(e[1]) is None:
            raise Refused("the result of a run that returned nothing")
        if isinstance(env[e[1]], tuple):
            raise Refused("a whole list or dict used as a value")
        return env[e[1]]
    if k in ("len", "load"):
        if e[-2 if k == "load" else 1][0] != "var":
            raise Refused("a %s of something that is not a parameter" % k)
        tag, a, b = env[e[-2 if k == "load" else 1][1]]
        if k == "len":
            if tag != "list":
                raise Refused("the size of a dict")
            return b
        return z3.Select(b if e[1].startswith("mv:") else a, clause(e[3], env))
    if k in ("forall", "exists"):
        v = z3.Int("q_" + e[1])
        body = clause(e[4], dict(env, **{e[1]: v}))
        span = z3.And(clause(e[2], env) <= v, v < clause(e[3], env))
        return z3.ForAll([v], z3.Implies(span, body)) if k == "forall" else z3.Exists([v], z3.And(span, body))
    if k == "wrap":
        return wrap(e[1], e[2], clause(e[3], env))
    if k == "implies":
        return z3.Implies(clause(e[1], env), clause(e[2], env))
    if k == "ite":
        return z3.If(*[clause(x, env) for x in e[1:4]])
    if k in OPS:
        return OPS[k](*[clause(x, env) for x in e[1:]])
    raise Refused("a clause using %s" % k)


YES = z3.BoolVal(True)


def both(*parts):
    """A conjunction that leaves out what is plainly true."""
    parts = [p for p in parts if not z3.is_true(p)]
    return YES if not parts else parts[0] if len(parts) == 1 else z3.And(*parts)


def sided(da, a, db, b):
    """When a two-sided condition has a value: both sides have one, or one side has a value that
    settles the condition alone. `a` and `b` say when that side does NOT settle it."""
    if z3.is_true(da) and z3.is_true(db):
        return YES
    left = both(da, YES if z3.is_true(db) else z3.Implies(a(), db))
    right = both(db, YES if z3.is_true(da) else z3.Implies(b(), da))
    return z3.Or(left, right)


def within(i, n):
    """An index inside a sequence of n elements. In clauses a negative index does not count from the end."""
    return z3.And(0 <= i, i < n)


def every_one(v, span, body):
    return YES if z3.is_true(body) else z3.ForAll([v], z3.Implies(span, body))


def defined(e, env):
    """When an AIR clause (or a value inside it) has a value at all: every index lies inside its
    list or string, every key is in its dict, no divisor is zero. The solver's own terms are total:
    without this `a[5] == a[5]` would hold for an empty list."""
    k = e[0]
    if k == "oldload":
        return defined(("load", e[1], ("var", e[2][1]), e[3]), dict(env, **env.get("$old", {})))
    if k in ("const", "var", "oldvar", "oldlen", "len"):
        return YES
    if k == "load":
        d = defined(e[3], env)
        if e[1].startswith("mh:"):
            return d
        tag, a, b = env[e[2][1]]
        at = clause(e[3], env)
        return both(d, z3.Select(a, at) if e[1].startswith("mv:") else within(at, b))
    if k in ("forall", "exists"):
        v = z3.Int("q_" + e[1])
        inner = dict(env, **{e[1]: v})
        span = z3.And(clause(e[2], env) <= v, v < clause(e[3], env))
        return both(defined(e[2], env), defined(e[3], env), every_one(v, span, defined(e[4], inner)))
    if k == "wrap":
        return defined(e[3], env)
    if k in ("and", "or", "implies"):
        a, b = (lambda: clause(e[1], env)), (lambda: clause(e[2], env))
        no = lambda f: (lambda: z3.Not(f()))
        return sided(defined(e[1], env), a if k != "or" else no(a), defined(e[2], env), b if k == "and" else no(b))
    if k == "ite":
        d, x, y = [defined(t, env) for t in e[1:4]]
        if z3.is_true(x) and z3.is_true(y):
            return d
        c = clause(e[1], env)
        return both(d, z3.Implies(c, x), z3.Implies(z3.Not(c), y))
    parts = [defined(x, env) for x in e[1:]]
    if k in ("fdiv", "fmod", "tdiv", "trem"):
        by = clause(e[2], env)
        if not (z3.is_int_value(by) and by.as_long() != 0):
            parts.append(by != 0)
    elif k == "sat":
        parts.append(within(clause(e[2], env), z3.Length(clause(e[1], env))))
    elif k == "scode":
        parts.append(z3.Length(clause(e[1], env)) == 1)
    return both(*parts)


class PyClause:
    """A clause in Python expression syntax, for values the shared clause language has no type
    for: floats (IEEE double, as Python evaluates them), None and optional values. Integers are
    mathematical; // and % are Python's. A comparison in which a value is None is false, except
    `is None`, `is not None`, `== None` and `!=`, which mean what they mean in Python."""

    CMP = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge"}

    def __init__(self, text):
        parts = spec_lang._split_implies(text)
        self.sides = [PyClause(p.strip()) for p in parts] if parts else None
        try:
            self.tree = None if parts else ast.parse(text.strip(), mode="eval").body
        except SyntaxError as e:
            raise spec_lang.SpecError("the clause does not parse: %s" % e.msg)

    def __call__(self, env):
        if self.sides:
            return z3.Implies(self.sides[0](env), self.sides[1](env))
        return self.cond(self.tree, env)

    def cond(self, n, env):
        t, g = self.ev(n, env)
        if not z3.is_bool(t):
            raise Refused("a clause that is not a condition")
        return z3.And(*g, t) if g else t

    @staticmethod
    def lift(a, b):
        """An integer constant beside a float is that float; anything else must already agree."""
        if is_fp(a) and z3.is_int_value(b):
            return a, z3.FPVal(float(b.as_long()), z3.Float64())
        if is_fp(b) and z3.is_int_value(a):
            return z3.FPVal(float(a.as_long()), z3.Float64()), b
        if is_fp(a) != is_fp(b) or (z3.is_expr(a) and z3.is_expr(b) and a.sort() != b.sort()):
            raise Refused("a clause mixing values of different types")
        return a, b

    def plain(self, n, env):
        t, g = self.ev(n, env)
        if not z3.is_expr(t):
            raise Refused("a whole list, dict or None used as a value in a clause")
        return t, g

    def ev(self, n, env):
        """(term, [conditions under which it is a value at all])."""
        if isinstance(n, ast.Constant):
            return (NONE if n.value is None else value(n.value)), []
        if isinstance(n, (ast.Name, ast.Attribute)):
            v = self.lookup(n, env)
            if isinstance(v, tuple) and v[0] == "opt":
                return v[2], [z3.Not(v[1])]
            return v, []
        if isinstance(n, ast.BoolOp):
            parts = [self.cond(x, env) for x in n.values]
            return (z3.And(*parts) if isinstance(n.op, ast.And) else z3.Or(*parts)), []
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return z3.Not(self.cond(n.operand, env)), []
            t, g = self.plain(n.operand, env)
            if isinstance(n.op, ast.USub):
                return (z3.fpNeg(t) if is_fp(t) else -t), g
            if isinstance(n.op, ast.UAdd):
                return t, g
        if isinstance(n, ast.IfExp):
            (a, ga), (b, gb) = self.plain(n.body, env), self.plain(n.orelse, env)
            a, b = self.lift(a, b)
            return z3.If(self.cond(n.test, env), a, b), ga + gb
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, ast.Pow) and all(isinstance(x, ast.Constant) and type(x.value) is int and 0 <= x.value <= 1000
                                                 for x in (n.left, n.right)):
                return z3.IntVal(n.left.value ** n.right.value), []
            (a, ga), (b, gb) = self.plain(n.left, env), self.plain(n.right, env)
            a, b = self.lift(a, b)
            name = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod",
                    ast.Div: "div"}.get(type(n.op))
            if is_fp(a) and name in ("add", "sub", "mul", "div"):
                return OPS["f_" + name](a, b), ga + gb
            if z3.is_int(a) and name in ("add", "sub", "mul", "fdiv", "fmod"):
                return OPS[name](a, b), ga + gb
            if z3.is_string(a) and name == "add":
                return z3.Concat(a, b), ga + gb
            raise Refused("the operator %s on these values in a clause" % type(n.op).__name__)
        if isinstance(n, ast.Compare):
            terms = [self.ev(x, env) for x in [n.left] + n.comparators]
            parts = [self.compare(o, terms[i], terms[i + 1], [n.left] + n.comparators, i, env)
                     for i, o in enumerate(n.ops)]
            return (z3.And(*parts) if len(parts) > 1 else parts[0]), []
        if isinstance(n, ast.Subscript):
            base = self.whole(n.value, env)
            i, gi = self.plain(n.slice, env)
            if isinstance(base, tuple) and base[0] == "list":
                return z3.Select(base[1], i), gi
            if isinstance(base, tuple) and base[0] == "dict":
                return z3.Select(base[2], i), gi
            if z3.is_string(base):
                return z3.SubString(base, i, 1), gi
            if isinstance(base, tuple) and base[0] == "items":
                # A returned tuple or list: its elements, by position. An index outside it makes
                # the condition it stands in false, since the real expression would fail.
                items = base[1]
                if z3.is_int_value(i):
                    k = i.as_long()
                    if not 0 <= k < len(items):
                        return z3.IntVal(0), gi + [z3.BoolVal(False)]
                    return items[k], gi
                if not items:
                    return z3.IntVal(0), gi + [z3.BoolVal(False)]
                if any(x.sort() != items[0].sort() for x in items):
                    raise Refused("a computed index into a result whose elements have different types")
                term = items[-1]
                for k in range(len(items) - 2, -1, -1):
                    term = z3.If(i == k, items[k], term)
                return term, gi + [z3.And(i >= 0, i < len(items))]
            raise Refused("an index into something that is not a list, dict or str")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                base = self.whole(a[0], env)
                if isinstance(base, tuple) and base[0] == "list":
                    return base[2], []
                if isinstance(base, tuple) and base[0] == "seq":
                    return base[1], []
                if isinstance(base, tuple) and base[0] == "items":
                    return z3.IntVal(len(base[1])), []
                if z3.is_string(base):
                    return z3.Length(base), []
                raise Refused("the size of a dict")
            if f == "old" and len(a) == 1:
                return self.ev(a[0], dict(env, **env.get("$old", {})))
            if f == "sum" and len(a) == 1:
                return self.total(a[0], env)
            if f == "ord" and len(a) == 1:
                # the code of one character. Of a str that is not one character long Python has
                # no value; the solver's term is then -1, like an index beyond a list, which is
                # some value: a clause is only meaningful where Python can evaluate it.
                t, g = self.plain(a[0], env)
                if not z3.is_string(t):
                    raise Refused("ord of something that is not a str")
                return char_code(t), g
            if f == "implies" and len(a) == 2:
                return z3.Implies(self.cond(a[0], env), self.cond(a[1], env)), []
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                v = z3.Int("q_" + a[0].id)
                (lo, g1), (hi, g2) = self.plain(a[1], env), self.plain(a[2], env)
                body = self.cond(a[3], dict(env, **{a[0].id: v}))
                span = z3.And(lo <= v, v < hi)
                q = z3.ForAll([v], z3.Implies(span, body)) if f == "forall" else z3.Exists([v], z3.And(span, body))
                return q, g1 + g2
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp):
                return self.quantified(f == "all", a[0].elt, a[0].generators, env), []
            if f == "abs" and len(a) == 1:
                t, g = self.plain(a[0], env)
                return (z3.fpAbs(t) if is_fp(t) else z3.If(t >= 0, t, -t)), g
            if f in ("min", "max") and len(a) == 2:
                (x, gx), (y, gy) = self.plain(a[0], env), self.plain(a[1], env)
                x, y = self.lift(x, y)
                less = z3.fpLT(y, x) if is_fp(x) else y < x
                return (z3.If(less, y, x) if f == "min" else z3.If(less, x, y)), gx + gy
            if f in ("tdiv", "rem") and len(a) == 2:
                (x, gx), (y, gy) = self.plain(a[0], env), self.plain(a[1], env)
                if z3.is_int(x) and z3.is_int(y):
                    return OPS["tdiv" if f == "tdiv" else "trem"](x, y), gx + gy
        raise Refused("a clause using %s" % type(n).__name__)

    def defined(self, env):
        """When the clause has a value at all; see `defined`."""
        if self.sides:
            a, b = self.sides
            return sided(a.defined(env), lambda: a(env), b.defined(env), lambda: z3.Not(b(env)))
        return self.has(self.tree, env)

    def has(self, n, env):
        if isinstance(n, (ast.Constant, ast.Name, ast.Attribute)):
            return YES
        if isinstance(n, ast.BoolOp):
            out, conj = self.has(n.values[0], env), isinstance(n.op, ast.And)
            for i, x in enumerate(n.values[1:], 1):
                before = ast.BoolOp(n.op, n.values[:i]) if i > 1 else n.values[0]
                yes = lambda t: (lambda: self.cond(t, env) if conj else z3.Not(self.cond(t, env)))
                out = sided(out, yes(before), self.has(x, env), yes(x))
            return out
        if isinstance(n, ast.UnaryOp):
            return self.has(n.operand, env)
        if isinstance(n, ast.IfExp):
            d, x, y = self.has(n.test, env), self.has(n.body, env), self.has(n.orelse, env)
            if z3.is_true(x) and z3.is_true(y):
                return d
            c = self.cond(n.test, env)
            return both(d, z3.Implies(c, x), z3.Implies(z3.Not(c), y))
        if isinstance(n, ast.BinOp):
            parts = [self.has(n.left, env), self.has(n.right, env)]
            if isinstance(n.op, (ast.FloorDiv, ast.Mod, ast.Div)):
                parts.append(self.not_zero(n.right, env))
            return both(*parts)
        if isinstance(n, ast.Compare):
            return both(*[self.has(x, env) for x in [n.left] + n.comparators])
        if isinstance(n, ast.Subscript):
            base, i = self.whole(n.value, env), self.plain(n.slice, env)[0]
            parts = [self.has(n.value, env), self.has(n.slice, env)]
            if isinstance(base, tuple) and base[0] == "dict":
                parts.append(z3.Select(base[1], i))
            else:
                size = (base[2] if isinstance(base, tuple) and base[0] == "list" else
                        z3.IntVal(len(base[1])) if isinstance(base, tuple) and base[0] == "items" else z3.Length(base))
                inside = z3.simplify(within(i, size))
                parts.append(YES if z3.is_true(inside) else within(i, size))
            return both(*parts)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1:
                return self.has(a[0], dict(env, **env.get("$old", {})))
            if f == "implies" and len(a) == 2:
                return sided(self.has(a[0], env), lambda: self.cond(a[0], env),
                             self.has(a[1], env), lambda: z3.Not(self.cond(a[1], env)))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                v = z3.Int("q_" + a[0].id)
                span = z3.And(self.plain(a[1], env)[0] <= v, v < self.plain(a[2], env)[0])
                return both(self.has(a[1], env), self.has(a[2], env),
                            every_one(v, span, self.has(a[3], dict(env, **{a[0].id: v}))))
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp):
                return self.has_each(a[0].elt, a[0].generators, env)
            if f == "sum" and len(a) == 1:
                if not isinstance(a[0], ast.GeneratorExp):
                    return self.has(a[0], env)
                g = a[0].generators[0]          # sum(xs[k] for k in range(n)): total() admits no other form
                count = g.iter.args[0]
                return both(self.has(count, env), self.plain(count, env)[0] <= self.whole(a[0].elt.value, env)[2])
            parts = [self.has(x, env) for x in a]
            if f == "ord" and len(a) == 1:
                parts.append(z3.Length(self.plain(a[0], env)[0]) == 1)
            if f in ("tdiv", "rem") and len(a) == 2:
                parts.append(self.not_zero(a[1], env))
            return both(*parts)
        raise Refused("a clause using %s" % type(n).__name__)

    def not_zero(self, n, env):
        t = self.plain(n, env)[0]
        there = z3.simplify(z3.Not(z3.fpIsZero(t)) if is_fp(t) else t != 0)
        return YES if z3.is_true(there) else there

    def has_each(self, body, gens, env):
        """The body has a value for every element that the `for`s and their `if`s let through."""
        if not gens:
            return self.has(body, env)
        g = gens[0]
        self.COUNT[0] += 1
        v = z3.Int("q%d_%s" % (self.COUNT[0], g.target.id))
        it, first = g.iter, YES
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range":
            first = both(*[self.has(x, env) for x in it.args])
            bounds = [self.plain(x, env)[0] for x in it.args]
            lo, hi, bound = (bounds[0] if len(bounds) == 2 else z3.IntVal(0)), bounds[-1], v
        else:
            first, base = self.has(it, env), self.whole(it, env)
            if isinstance(base, tuple):
                lo, hi, bound = z3.IntVal(0), base[2], z3.Select(base[1], v)
            else:
                lo, hi, bound = z3.IntVal(0), z3.Length(base), z3.SubString(base, v, 1)
        inner = dict(env, **{g.target.id: bound})
        rest = self.has_each(body, gens[1:], inner)
        for c in reversed(g.ifs):
            rest = both(self.has(c, inner), YES if z3.is_true(rest) else z3.Implies(self.cond(c, inner), rest))
        return both(first, every_one(v, z3.And(lo <= v, v < hi), rest))

    COUNT = [0]

    def quantified(self, every, body, gens, env):
        """all(...) / any(...) over `for v in range(...)` or `for x in <a list>`, as Python reads
        it: each `for` ranges over integer positions, and an `if` filters them."""
        if not gens:
            return self.cond(body, env)
        g = gens[0]
        if g.is_async or not isinstance(g.target, ast.Name):
            raise Refused("a clause whose 'for' does not bind one plain name")
        fast = self.every_character(every, body, gens, env)
        if fast is not None:
            return fast
        self.COUNT[0] += 1
        v = z3.Int("q%d_%s" % (self.COUNT[0], g.target.id))
        it = g.iter
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" \
                and not it.keywords and len(it.args) in (1, 2):
            bounds = [self.plain(x, env) for x in it.args]
            (lo, glo) = bounds[0] if len(bounds) == 2 else (z3.IntVal(0), [])
            (hi, ghi) = bounds[-1]
            if not (z3.is_int(lo) and z3.is_int(hi)):
                raise Refused("a range whose bounds are not integers")
            guards, bound = glo + ghi, v
        else:
            base = self.whole(it, env)
            if z3.is_expr(base) and z3.is_string(base):       # the characters of a str, in order
                lo, hi, guards, bound = z3.IntVal(0), z3.Length(base), [], z3.SubString(base, v, 1)
            elif isinstance(base, tuple) and base[0] == "list":
                lo, hi, guards, bound = z3.IntVal(0), base[2], [], z3.Select(base[1], v)
            else:
                raise Refused("a clause that ranges over something that is not range(...), a list or a str")
        inner = dict(env, **{g.target.id: bound})
        span = z3.And(lo <= v, v < hi, *[self.cond(c, inner) for c in g.ifs])
        rest = self.quantified(every, body, gens[1:], inner)
        q = z3.ForAll([v], z3.Implies(span, rest)) if every else z3.Exists([v], z3.And(span, rest))
        return z3.And(*guards, q) if guards else q

    def total(self, n, env):
        """sum(xs) of a list of integers, and sum(xs[k] for k in range(n)), its first n elements:
        the solver's recursive definition of the sum of a prefix."""
        guards = []
        if isinstance(n, ast.GeneratorExp):
            g = n.generators[0]
            it, e = g.iter, n.elt
            if (len(n.generators) != 1 or g.ifs or g.is_async or not isinstance(g.target, ast.Name)
                    or not (isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range"
                            and len(it.args) == 1 and not it.keywords)
                    or not (isinstance(e, ast.Subscript) and isinstance(e.slice, ast.Name)
                            and e.slice.id == g.target.id)
                    or any(isinstance(x, ast.Name) and x.id == g.target.id for x in ast.walk(e.value))):
                raise Refused("a sum that is not sum(xs) or sum(xs[k] for k in range(n))")
            base = self.whole(e.value, env)
            count, guards = self.plain(it.args[0], env)
        else:
            base, count = self.whole(n, env), None
        if not (isinstance(base, tuple) and base[0] == "list" and base[1].sort().range() == z3.IntSort()):
            raise Refused("a sum over something that is not a list of integers")
        if count is None:
            count = base[2]
        elif not z3.is_int(count):
            raise Refused("a range whose bound is not an integer")
        return prefix_sum()(base[1], count), guards

    def every_character(self, every, body, gens, env):
        """`all(P(s[k]) for k in range(len(s)))`, `all(P(c) for c in s)` and the same with any,
        where P only compares the character with one-character literals: the string is then a
        word over the characters that satisfy P, which the solver decides as membership in a
        regular language. The two statements are equivalent; None when the clause is not of
        this shape, or `range(n)` is not provably within the string (then the general form)."""
        g = gens[0]
        if len(gens) != 1 or g.ifs:
            return None
        it, name, prefix = g.iter, g.target.id, None
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range":
            if it.keywords or len(it.args) != 1:
                return None
            n = it.args[0]
            if (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "len"
                    and len(n.args) == 1 and not n.keywords):
                text, by_index = n.args[0], True
            else:
                # range(n) for some other n: the first n characters, where n lies within the
                # string; the general form where it does not
                found = [x.value for x in ast.walk(body) if isinstance(x, ast.Subscript)
                         and isinstance(x.slice, ast.Name) and x.slice.id == name]
                if not found or getattr(self, "general_only", False):
                    return None
                text, by_index, prefix = found[0], True, n
        else:
            text, by_index = it, False
        if any(isinstance(x, ast.Name) and x.id == name for x in ast.walk(text)):
            return None
        shape = ast.dump(text)

        def char(e):
            if by_index:
                return (isinstance(e, ast.Subscript) and ast.dump(e.value) == shape
                        and isinstance(e.slice, ast.Name) and e.slice.id == name)
            return isinstance(e, ast.Name) and e.id == name

        sort = z3.ReSort(z3.StringSort())
        anything, top = z3.AllChar(sort), 0x2FFFF
        literal = lambda e: (isinstance(e, ast.Constant) and type(e.value) is str and len(e.value) == 1
                             and ord(e.value) <= top)
        span = lambda a, b: z3.Range(value(chr(a)), value(chr(b))) if a <= b else z3.Empty(sort)
        outside = lambda r: z3.Intersect(anything, z3.Complement(r))

        def one(op, x, flipped):
            c = ord(x)
            if flipped:     # literal OP character
                op = {ast.Lt: ast.Gt, ast.LtE: ast.GtE, ast.Gt: ast.Lt, ast.GtE: ast.LtE}.get(type(op), type(op))
            else:
                op = type(op)
            if op is ast.Eq:
                return span(c, c)
            if op is ast.NotEq:
                return outside(span(c, c))
            if op is ast.Lt:
                return span(0, c - 1)
            if op is ast.LtE:
                return span(0, c)
            if op is ast.Gt:
                return span(c + 1, top)
            if op is ast.GtE:
                return span(c, top)
            return None

        def cls(e):
            if isinstance(e, ast.BoolOp):
                parts = [cls(v) for v in e.values]
                if any(x is None for x in parts):
                    return None
                out = parts[0]
                for x in parts[1:]:
                    out = z3.Intersect(out, x) if isinstance(e.op, ast.And) else z3.Union(out, x)
                return out
            if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
                inner = cls(e.operand)
                return None if inner is None else outside(inner)
            if not isinstance(e, ast.Compare):
                return None
            terms, out = [e.left] + list(e.comparators), None
            for a, op, b in zip(terms, e.ops, terms[1:]):
                if isinstance(op, (ast.In, ast.NotIn)):
                    if not (char(a) and isinstance(b, ast.Constant) and type(b.value) is str
                            and all(ord(ch) <= top for ch in b.value)):
                        return None
                    r = z3.Empty(sort)
                    for ch in b.value:
                        r = z3.Union(r, span(ord(ch), ord(ch)))
                    r = outside(r) if isinstance(op, ast.NotIn) else r
                elif char(a) and literal(b):
                    r = one(op, b.value, False)
                elif literal(a) and char(b):
                    r = one(op, a.value, True)
                else:
                    return None
                if r is None:
                    return None
                out = r if out is None else z3.Intersect(out, r)
            return out

        allowed = cls(body)
        if allowed is None:
            return None
        CHAR_CLASSES["seen"] = True
        if not CHAR_CLASSES["on"]:
            return None
        base, guards = self.plain(text, env)
        if not z3.is_string(base):
            return None
        whole = base
        if prefix is not None:
            count, more = self.plain(prefix, env)
            if not z3.is_int(count):
                return None
            guards, base = guards + more, z3.SubString(whole, 0, count)
        if every:
            fact = z3.InRe(base, z3.Star(allowed))
        else:       # some character satisfies P: not every character fails it
            fact = z3.Not(z3.InRe(base, z3.Star(outside(allowed))))
        if prefix is not None:
            self.general_only = True
            try:
                general = self.quantified(every, body, gens, env)
            finally:
                self.general_only = False
            return z3.If(z3.And(0 <= count, count <= z3.Length(whole)), z3.And(*guards, fact), general)
        return z3.And(*guards, fact) if guards else fact

    def lookup(self, n, env):
        """The environment's value for a name or a chain of fields of an object."""
        if isinstance(n, ast.Name):
            key = "$result" if n.id == "result" else n.id
            if env.get(key) is None:
                raise Refused("the name %s, which is not a parameter%s" % (n.id, "" if key != "$result" else
                                                                             " of a run that returned a value"))
            return env[key]
        base = self.lookup(n.value, env) if isinstance(n.value, (ast.Name, ast.Attribute)) else None
        if not (isinstance(base, tuple) and base[0] == "obj"):
            raise Refused("an attribute of something that is not an object parameter")
        if base[2] != "fields":
            raise Refused("an attribute of a %s, whose constructor is written by hand: its attributes are "
                          "not its constructor's arguments" % base[3])
        if n.attr not in base[1]:
            raise Refused("the attribute %s, which is not a field of %s" % (n.attr, base[3]))
        return base[1][n.attr]

    def whole(self, n, env):
        if isinstance(n, (ast.Name, ast.Attribute)):
            v = self.lookup(n, env)
            if isinstance(v, tuple):
                return v[2] if v[0] == "opt" else v
        return self.plain(n, env)[0]

    def none_flag(self, pair, node, env):
        """Whether an operand is None, as a condition."""
        if pair[0] is NONE:
            return z3.BoolVal(True)
        try:
            v = self.lookup(node, env) if isinstance(node, (ast.Name, ast.Attribute)) else None
        except Refused:
            v = None
        return v[1] if isinstance(v, tuple) and v[0] == "opt" else z3.BoolVal(False)

    def compare(self, o, left, right, nodes, i, env):
        ln, rn = self.none_flag(left, nodes[i], env), self.none_flag(right, nodes[i + 1], env)
        if isinstance(o, (ast.Is, ast.IsNot)):
            if left[0] is not NONE and right[0] is not NONE:
                raise Refused("'is' between two values that are not None")
            same = z3.And(ln, rn)
            return same if isinstance(o, ast.Is) else z3.Not(same)
        if isinstance(o, ast.In):
            base = self.whole(nodes[i + 1], env)
            if isinstance(base, tuple) and base[0] == "dict" and z3.is_expr(left[0]):
                return z3.And(*left[1], z3.Select(base[1], left[0]))
            if z3.is_string(base) and z3.is_string(left[0]):
                return z3.And(*left[1], z3.Contains(base, left[0]))
            raise Refused("'in' on something that is not a dict or a str")
        if type(o) not in self.CMP:
            raise Refused("the comparison %s in a clause" % type(o).__name__)
        name = self.CMP[type(o)]
        if left[0] is NONE or right[0] is NONE:
            both_none = z3.And(ln, rn)
            return both_none if name == "eq" else z3.Not(both_none) if name == "ne" else z3.BoolVal(False)
        if not (z3.is_expr(left[0]) and z3.is_expr(right[0])):
            raise Refused("a whole list or dict compared in a clause")
        a, b = left[0], right[0]
        mixed = (is_fp(a) and z3.is_int(b) and not z3.is_int_value(b)) or (
            is_fp(b) and z3.is_int(a) and not z3.is_int_value(a))
        if mixed:
            # Python compares an int with a float exactly, as numbers; NaN equals nothing and an
            # infinity lies beyond every int.
            if is_fp(b):
                a, b = b, a
                name = {"lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}.get(name, name)
            finite = z3.Not(z3.Or(z3.fpIsNaN(a), z3.fpIsInf(a)))
            fr, ir = z3.fpToReal(a), z3.ToReal(b)
            up, down = z3.And(z3.fpIsInf(a), z3.fpIsPositive(a)), z3.And(z3.fpIsInf(a), z3.fpIsNegative(a))
            core = {"eq": z3.And(finite, fr == ir), "ne": z3.Not(z3.And(finite, fr == ir)),
                    "lt": z3.Or(down, z3.And(finite, fr < ir)), "le": z3.Or(down, z3.And(finite, fr <= ir)),
                    "gt": z3.Or(up, z3.And(finite, fr > ir)), "ge": z3.Or(up, z3.And(finite, fr >= ir))}[name]
            valued = z3.And(z3.Not(ln), z3.Not(rn), core)
            if name == "eq":
                return z3.Or(z3.And(ln, rn), valued)
            if name == "ne":
                return z3.Not(z3.Or(z3.And(ln, rn), z3.And(z3.Not(ln), z3.Not(rn), z3.And(finite, fr == ir))))
            return valued
        a, b = self.lift(a, b)
        core = OPS[("f_" if is_fp(a) else "s" if z3.is_string(a) and name in ("lt", "le") else "") + name](a, b) \
            if not (z3.is_string(a) and name in ("gt", "ge")) else OPS["s" + {"gt": "lt", "ge": "le"}[name]](b, a)
        valued = z3.And(z3.Not(ln), z3.Not(rn), core)
        if name == "eq":
            return z3.Or(z3.And(ln, rn), valued)
        if name == "ne":
            return z3.Not(z3.Or(z3.And(ln, rn), z3.And(z3.Not(ln), z3.Not(rn), OPS["f_eq" if is_fp(a) else "eq"](a, b))))
        return valued


class Compiled:
    """A clause ready to be stated over an environment of solver terms."""

    def __init__(self, text, parse_old, python):
        self.text, self.old, self.new = text, None, None
        try:
            self.old = parse_old(text if python else c_ops(text))
        except Exception:
            if not python:
                raise
        if python:
            try:
                self.new = PyClause(text)
            except spec_lang.SpecError:
                if self.old is None:
                    raise

    def __call__(self, env):
        if self.old is not None and env.get("$result") is not NONE:
            try:
                if isinstance(env.get("$result"), tuple) and env["$result"][0] == "items" and self.new is not None:
                    return self.new(env)
                return clause(self.old, env)
            except (z3.Z3Exception, KeyError, TypeError):
                if self.new is None:        # the Python reading handles mixed int and float
                    raise
        if self.new is None:
            if self.old is not None and "'$result'" not in repr(self.old):
                return clause(self.old, env)
            raise Refused("a result that is None in a clause of the shared language")
        return self.new(env)

    def defined(self, env):
        """When this clause has a value, read the same way as __call__ reads it."""
        if self.old is not None and env.get("$result") is not NONE:
            try:
                if isinstance(env.get("$result"), tuple) and env["$result"][0] == "items" and self.new is not None:
                    return self.new.defined(env)
                clause(self.old, env)
                return defined(self.old, env)
            except (z3.Z3Exception, KeyError, TypeError):
                if self.new is None:
                    raise
        if self.new is None:
            return defined(self.old, env)
        return self.new.defined(env)


class Segment:
    """A stretch of one execution between two cut points. `start` is "entry" or a loop line;
    every local that could differ between executions is a fresh unknown at a loop start.
    `key` says which stretches start in the same way: the same loop line is not enough. A local may be an int on one visit
    and a str on another, not be bound yet, or still be the argument itself on the first visit and any value later; what
    is impossible after one such start can happen after another."""

    def __init__(self, start, assume_env, key=None):
        self.start, self.assume_env, self.steps, self.end = start, assume_env, [], None
        self.key = start if key is None else (start,) + key

    @property
    def signature(self):
        return tuple(st["tag"] for st in self.steps)


class Path:
    """One traced execution, in two views: exact (terms over the function's inputs, used to
    find new inputs) and local (terms over the unknowns introduced at loop heads, used for
    what is claimed about every execution)."""

    def __init__(self, trace, inputs, keys=None, calls=None):
        self.inputs, self.root, self.called = inputs, {}, set()
        self.exact, self.local = {}, {}
        self.segments = [Segment("entry", None)]
        self.count = 0
        for ev in trace["events"]:
            seg = self.segments[-1]
            if ev[0] == "op":
                for view in (self.exact, self.local):
                    if ev[2] == "wrap":
                        view[("t", ev[1])] = wrap(ev[3][1], ev[3][2], self.term(ev[3][0], view))
                    elif ev[2] == "tab":
                        view[("t", ev[1])] = lookup(self.term(ev[3][0], view), ev[3][1])
                    elif ev[2] == "bits":
                        view[("t", ev[1])] = bits(self.term(ev[3][0], view), self.term(ev[3][1], view), *ev[3][2:])
                    else:
                        view[("t", ev[1])] = OPS[ev[2]](*[self.term(r, view) for r in ev[3]])
                if ev[2] in ("sel", "sto"):
                    base = ev[3][0]
                    owner = base.get("in") if base.get("f") in ("has", "val") else self.root.get(base.get("t"))
                    if owner is not None:
                        self.root[ev[1]] = owner
                        if keys is not None:
                            keys.setdefault(owner, []).append(self.term(ev[3][1], self.exact))
            elif ev[0] in ("br", "chk"):
                e, l = self.term(ev[1], self.exact), self.term(ev[1], self.local)
                self.add(seg, e if ev[2] else z3.Not(e), l if ev[2] else z3.Not(l), (ev[0], ev[3], bool(ev[2])))
            elif ev[0] == "pin":
                e, l = self.term(ev[1], self.exact), self.term(ev[1], self.local)
                self.add(seg, e == value(ev[2]), l == value(ev[2]), ("pin", ev[3], ev[2]), (e, l))
            elif ev[0] == "callbr":
                # Whether none of the callee's raise conditions holds for these arguments: a
                # decision of this path. Where one may hold, the call is followed, not cut.
                _, at, callee, refs, none_holds = ev
                spec, conds = calls[callee], []
                for view in (self.exact, self.local):
                    args = [("list", self.term(r["list"][0], view), self.term(r["list"][1], view))
                            if "list" in r else self.term(r, view) for r in refs]
                    scope = dict(spec.get("consts") or {})
                    scope.update(zip(spec["params"], args))
                    c = z3.And([z3.BoolVal(True)] + [z3.Not(rc(scope)) for rc in spec["raises"]])
                    conds.append(c if none_holds else z3.Not(c))
                self.add(seg, conds[0], conds[1], ("br", at, bool(none_holds)))
            elif ev[0] == "call":
                # A call cut by the callee's contract: the result is a new unknown in both views.
                # The requires clauses are a check at this point; the ensures clauses are all
                # that is known about the result.
                _, at, callee, refs, hid, kind = ev
                spec = calls[callee]
                self.called.add(callee)
                parts = []
                for view, tag in ((self.exact, "e"), (self.local, "l")):
                    args = [("list", self.term(r["list"][0], view), self.term(r["list"][1], view))
                            if "list" in r else self.term(r, view) for r in refs]
                    known = [z3.BoolVal(True)]
                    if kind.startswith("list:"):
                        view[("h", hid - 1)] = z3.Array("%s()%s%d" % (callee, tag, hid), z3.IntSort(), SORTS[kind[5:]]())
                        view[("h", hid)] = z3.Int("len(%s())%s%d" % (callee, tag, hid))
                        result = ("list", view[("h", hid - 1)], view[("h", hid)])
                        known.append(view[("h", hid)] >= 0)
                    else:
                        view[("h", hid)] = z3.Const("%s()%s%d" % (callee, tag, hid), SORTS[kind]())
                        result = view[("h", hid)]
                    scope = dict(spec.get("consts") or {})
                    scope.update(zip(spec["params"], args))
                    scope["$result"] = result
                    parts.append((z3.And([z3.BoolVal(True)] + [c(scope) for c in spec["requires"]]),
                                  z3.And(known + [c(scope) for c in spec["ensures"]])))
                self.add(seg, parts[0][0], parts[1][0], ("chk", at, True))
                self.add(seg, parts[0][1], parts[1][1], ("assume", at, callee))
            elif ev[0] == "know":
                # what the type of a value read from an input guarantees: a fact, not a decision
                _, r, low, high = ev
                self.add(seg, z3.And(self.term(r, self.exact) >= low, self.term(r, self.exact) <= high),
                         z3.And(self.term(r, self.local) >= low, self.term(r, self.local) <= high),
                         ("assume", 0, "type range"))
            elif ev[0] == "cut":
                idle = set(ev[3]) if len(ev) > 3 else set()      # what the code from here on cannot look at
                seg.end = ("cut", ev[1], {v: (e[0], self.term(e[1], self.local) if len(e) == 2 else (
                    "list", self.term(e[1], self.local), self.term(e[2], self.local))) for v, e in ev[2].items()})
            elif ev[0] == "havoc":
                env = dict(self.segments[-1].end[2])
                ranges = []
                for hid, kind, var, old, *bounds in ev[2]:
                    self.exact[("h", hid)] = self.term(old, self.exact)
                    if kind.startswith("arrfix:"):
                        # an array argument the function can write: any contents, the same length
                        self.local[("h", hid)] = z3.Array("%s@%d" % (var, hid), z3.IntSort(), SORTS[kind[7:]]())
                        env[var] = ("list:" + kind[7:], ("list", self.local[("h", hid)], self.term(bounds[0], self.local)))
                        continue
                    if kind.startswith("arr:"):     # a list the function is building: its contents ...
                        self.local[("h", hid)] = z3.Array("%s@%d" % (var, hid), z3.IntSort(), SORTS[kind[4:]]())
                        pending_kind = "list:" + kind[4:]
                        continue
                    if kind == "len":           # ... and its length, which follows them in the event
                        self.local[("h", hid)] = z3.Int("len(%s)@%d" % (var, hid))
                        env[var] = (pending_kind, ("list", self.local[("h", hid - 1)], self.local[("h", hid)]))
                        ranges.append(self.local[("h", hid)] >= 0)
                        continue
                    self.local[("h", hid)] = z3.Const("%s@%d" % (var, hid), SORTS[kind]())
                    env[var] = (kind, self.local[("h", hid)])
                    if bounds:      # a machine integer: the unknown lies within its type
                        ranges.append(z3.And(self.local[("h", hid)] >= bounds[0], self.local[("h", hid)] <= bounds[1]))
                new = {var for _, _, var, *_ in ev[2]}
                self.segments.append(Segment(ev[1], env, tuple(sorted(
                    (var, str(kind), "any" if var in new else str(term)) for var, (kind, term) in env.items() if var not in idle))))
                seg = self.segments[-1]
                if ranges:
                    self.add(seg, z3.BoolVal(True), z3.And(ranges), ("assume", ev[1], "type ranges"))
        self.outcome = trace["outcome"]
        # what each written array argument holds at the end: {argument position: (exact, local)}
        self.final = {int(k): (self.term(v["arr"], self.exact), self.term(v["arr"], self.local))
                      for k, v in (self.outcome.get("final") or {}).items()}
        ret = self.outcome.get("ret")
        self.result = (None if ret is None else "opaque" if "opaque" in ret else
                       tuple(("list", self.term(ret["list"][0], view), self.term(ret["list"][1], view))
                             for view in (self.exact, self.local)) if "list" in ret else
                       (("items", [self.term(r, self.exact) for r in ret["items"]]),
                        ("items", [self.term(r, self.local) for r in ret["items"]])) if "items" in ret else
                       (self.term(ret, self.exact), self.term(ret, self.local)))
        self.segments[-1].end = (("fail",) if "fail" in self.outcome else ("skip",) if "skip" in self.outcome
                                 else ("ret",))

    def add(self, seg, exact, local, tag, pinned=None):
        seg.steps.append({"exact": exact, "local": local, "tag": tag, "at": self.count, "pinned": pinned})
        self.count += 1

    def term(self, r, view):
        if "in" in r:
            v = self.inputs[r["in"]]
            if isinstance(v, tuple) and v[0] == "opt":
                if r.get("f") == "none":
                    return v[1]
                v = v[2]
            return v[{"arr": 1, "has": 1, "len": 2, "val": 2}[r["f"]]] if "f" in r else v
        if "t" in r:
            return view[("t", r["t"])]
        if "h" in r:
            return view[("h", r["h"])]
        return value(r["c"])

    @property
    def steps(self):
        return [st for seg in self.segments for st in seg.steps]

    @property
    def signature(self):
        return tuple(st["tag"] for st in self.steps)


# ---------------------------------------------------------------- what may be executed

SAFE_BUILTINS = {
    "float", "round", "iter", "next", "map", "filter", "frozenset", "BaseException", "SystemExit", "LookupError",
    "property", "staticmethod", "object", "bytes",
    "len", "range", "abs", "min", "max", "sum", "int", "str", "bool", "isinstance", "enumerate", "zip", "sorted",
    "reversed", "list", "dict", "tuple", "set", "any", "all", "print", "divmod", "ord", "chr", "repr",
    "True", "False", "None", "Exception", "ValueError", "TypeError", "KeyError", "IndexError", "ZeroDivisionError",
    "AssertionError", "RuntimeError", "ArithmeticError", "OverflowError", "StopIteration", "NotImplementedError",
    "ImportError", "ModuleNotFoundError", "EOFError", "BufferError", "FloatingPointError", "SyntaxError", "UnicodeError",
    "UnicodeEncodeError", "UnicodeDecodeError", "UnicodeTranslateError", "Warning", "UserWarning", "DeprecationWarning",
    "PendingDeprecationWarning", "RuntimeWarning", "FutureWarning", "SyntaxWarning", "ImportWarning", "UnicodeWarning",
    "BytesWarning", "ResourceWarning", "EncodingWarning",
}
# Not accepted: AttributeError and NameError, which a traced value could cause where the real one does not, and MemoryError and
# RecursionError, which depend on the machine. These are accepted only where os_error_plain says so:
OS_ERRORS = {"OSError", "IOError", "EnvironmentError", "FileNotFoundError", "FileExistsError", "PermissionError",
             "IsADirectoryError", "NotADirectoryError", "ConnectionError", "BrokenPipeError", "ConnectionResetError",
             "ConnectionAbortedError", "ConnectionRefusedError", "BlockingIOError", "ChildProcessError", "InterruptedError",
             "ProcessLookupError"}


def os_error_plain(node):
    """The names of OS_ERRORS in `node` used only as `raise X`, `X(one value)` or in an except clause. OSError(n, text) is made
    as another class when n is a known error number: that choice happens inside the interpreter, where no branch is seen."""
    good = set()
    for n in ast.walk(node):
        spots = []
        if isinstance(n, ast.Call) and len(n.args) <= 1 and not n.keywords and not any(isinstance(a, ast.Starred) for a in n.args):
            spots = [n.func]
        elif isinstance(n, ast.Raise):
            spots = [n.exc]
        elif isinstance(n, ast.ExceptHandler):
            spots = n.type.elts if isinstance(n.type, ast.Tuple) else [n.type]
        good.update(id(x) for x in spots if isinstance(x, ast.Name))
    every = {x.id: True for x in ast.walk(node) if isinstance(x, ast.Name) and x.id in OS_ERRORS}
    for x in ast.walk(node):
        if isinstance(x, ast.Name) and x.id in OS_ERRORS and id(x) not in good:
            every[x.id] = False
    return {k for k, ok in every.items() if ok}


UNSAFE_NODES = (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal, ast.ClassDef, ast.AsyncFunctionDef, ast.Await,
                ast.Yield, ast.YieldFrom, ast.With, ast.AsyncWith, ast.AsyncFor)


def literal(node):
    try:
        ast.literal_eval(node)
        return True
    except (ValueError, SyntaxError, TypeError, MemoryError, RecursionError):
        return False


def plain_enum(c, tree):
    """class Status(Enum) with values that are literals: running it makes the members and does nothing else."""
    got = {a.asname or a.name for n in tree.body if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "enum"
           for a in n.names if a.name in ("Enum", "IntEnum", "StrEnum")}
    names = [b.id if isinstance(b, ast.Name) else None for b in c.bases]
    return bool(names) and not c.keywords and not c.decorator_list and names[-1] in got and all(
        n in ("str", "int") for n in names[:-1]) and not any(
            isinstance(m, ast.FunctionDef) and m.name.startswith("__") and m.name != "__str__" for m in c.body)


def plain_record(c, tree):
    """class P(NamedTuple) or class R(TypedDict) with annotated fields only, and for the first plain methods."""
    got = {a.asname or a.name: a.name for n in tree.body if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module == "typing"
           for a in n.names if a.name in ("NamedTuple", "TypedDict")}
    if len(c.bases) != 1 or not isinstance(c.bases[0], ast.Name) or c.bases[0].id not in got or c.decorator_list or any(
            k.arg != "total" or not isinstance(k.value, ast.Constant) for k in c.keywords):
        return False
    named = got[c.bases[0].id] == "NamedTuple"
    return all(isinstance(m, ast.AnnAssign) and isinstance(m.target, ast.Name) or isinstance(m, ast.Expr) and isinstance(m.value, ast.Constant) or
               named and isinstance(m, ast.FunctionDef) and not m.name.startswith("_") for m in c.body)


def class_parts(c):
    """[(names, nodes, reason or None)] for what stands in the body of a class: the reason says why that part cannot be used.
    A method that is only declared again for type checkers (@overload) is not a part."""
    out, at = [], {}
    overload = lambda x: isinstance(x, ast.FunctionDef) and any(ast.unparse(d) in ("overload", "typing.overload", "t.overload")
                                                                 for d in x.decorator_list)
    last = {x.name: x for x in c.body if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef))}
    for x in c.body:
        if overload(x) and not overload(last[x.name]):
            continue
        if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names = [x.name]
        elif isinstance(x, (ast.Assign, ast.AnnAssign)):
            targets = x.targets if isinstance(x, ast.Assign) else [x.target]
            if not all(isinstance(t, ast.Name) for t in targets):
                return [([], [x], "a class attribute of %s is set in a form outside this version" % c.name)]
            names = [t.id for t in targets]
        else:
            names = []
        why = class_body_is_plain(c, [x])
        same = next((at[n] for n in names if n in at), None)
        if same is not None:            # bound twice: @x.setter, or a second definition; the parts go together
            if out[same][2] is None and not isinstance(x, ast.FunctionDef):
                why = why or "%s.%s is set more than once" % (c.name, names[0])
            out[same] = (sorted(set(out[same][0] + names)), out[same][1] + [x], out[same][2] or why)
            at.update((n, same) for n in names)
            continue
        at.update((n, len(out)) for n in names)
        out.append((names, [x], why))
    return out


def class_body_is_plain(c, body=None):
    """Fields with literal defaults, a docstring, and methods: nothing that runs outside code
    when the class is defined."""
    for x in c.body if body is None else body:
        if isinstance(x, ast.FunctionDef):
            if any(not (isinstance(d, ast.Name) and d.id in ("property", "staticmethod", "abstractmethod")) for d in x.decorator_list):
                return "%s.%s is decorated" % (c.name, x.name)
        elif isinstance(x, ast.AnnAssign):
            v = x.value
            factory = (isinstance(v, ast.Call) and isinstance(v.func, ast.Name) and v.func.id == "field" and not v.args
                       and all(k.arg in ("default", "default_factory") and (literal(k.value) or isinstance(
                           k.value, ast.Name) and k.value.id in ("list", "dict", "set")) for k in v.keywords))
            if v is not None and not literal(v) and not factory:
                return "the default of %s.%s is not a literal" % (c.name, getattr(x.target, "id", "?"))
        elif isinstance(x, ast.Assign):
            if not literal(x.value):
                return "a class attribute of %s is not a literal" % c.name
        elif not (isinstance(x, ast.Pass) or isinstance(x, ast.Expr) and isinstance(x.value, ast.Constant)):
            return "%s contains %s" % (c.name, type(x).__name__)
    return None


# Standard modules whose functions only compute: no files, network, clock, randomness or process
# state. A call into one is run for real on the concrete values of its arguments, which the path
# records; what is concluded then holds for those values, so such a result is bounded, never a proof.
PURE = {"math", "re", "json", "string", "statistics", "hashlib", "base64", "textwrap", "unicodedata", "fractions",
        "decimal", "bisect", "heapq", "html", "binascii", "struct", "zlib", "urllib.parse", "itertools",
        "collections", "operator", "functools", "cmath", "difflib", "numbers", "enum", "copy"}


MUTATORS = {"append", "extend", "insert", "remove", "pop", "clear", "sort", "reverse", "add", "discard", "update",
            "setdefault", "popitem", "appendleft", "extendleft", "popleft", "rotate", "subtract",
            "intersection_update", "difference_update", "symmetric_difference_update", "move_to_end"}


SOURCE = [None]     # the path of the file being checked, when it is a file of a project


def locate(module, level, path):
    """(dotted name, file) of a module of the same project as the file at `path`, or None. The
    project's import root is the first folder above the file that is not a package."""
    here = os.path.dirname(os.path.abspath(path))
    parts, top = [], here
    while os.path.isfile(os.path.join(top, "__init__.py")) and os.path.dirname(top) != top:
        parts.insert(0, os.path.basename(top))
        top = os.path.dirname(top)
    if level:
        if level - 1 > len(parts):
            return None
        base = parts[:len(parts) - (level - 1)]
        dotted = ".".join(base + (module.split(".") if module else []))
    else:
        dotted = module
        if dotted.split(".")[0] in sys.stdlib_module_names:
            return None
    if not dotted or not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", dotted):
        return None
    for root in dict.fromkeys([top, here]):
        stem = os.path.join(root, *dotted.split("."))
        for file in (stem + ".py", os.path.join(stem, "__init__.py")):
            if os.path.isfile(file) and os.path.getsize(file) <= 400_000:
                return dotted, file
    return None


def unit_package(path):
    here, parts = os.path.dirname(os.path.abspath(path)), []
    while os.path.isfile(os.path.join(here, "__init__.py")) and os.path.dirname(here) != here:
        parts.insert(0, os.path.basename(here))
        here = os.path.dirname(here)
    return ".".join(parts)


def local_imports(tree, path):
    """Names a file binds by importing from other files of its project:
    {name: ("from", module, attribute, file, statement) or ("module", module, file, statement)}."""
    out = {}
    if not path:
        return out
    for n in tree.body:
        if isinstance(n, ast.ImportFrom):
            for a in n.names:
                if a.name == "*":
                    continue
                sub = locate((n.module + "." if n.module else "") + a.name, n.level, path)
                if sub:
                    out[a.asname or a.name] = ("module", sub[0], sub[1], n)
                    continue
                found = locate(n.module or "", n.level, path) if (n.module or n.level) else None
                if found:
                    out[a.asname or a.name] = ("from", found[0], a.name, found[1], n)
        elif isinstance(n, ast.Import):
            for a in n.names:
                if "." in a.name and not a.asname:
                    continue
                found = locate(a.name, 0, path)
                if found:
                    out[a.asname or a.name] = ("module", found[0], found[1], n)
    return out


FRAMES = re.compile(r"^(gi|cr|ag|tb|f)_(frame|code|globals|locals|builtins|back|next|yieldfrom|await|trace)$")
CLOCK = {"today", "now", "utcnow", "fromtimestamp", "astimezone", "timestamp"}      # the time, or the local time zone
OFTEN = {"getcontext", "setcontext", "localcontext", "kde_random", "samples"}       # shared state, or random numbers


def in_pure(name):
    return any(name == m or name.startswith(m + ".") or m.startswith(name + ".") for m in PURE)


def bound_object(stmt, name):
    """What the import statement `stmt` of a pure standard module binds `name` to."""
    import importlib
    for a in stmt.names:
        if isinstance(stmt, ast.ImportFrom):
            if (a.asname or a.name) == name:
                return getattr(importlib.import_module(stmt.module), a.name, None)
        elif a.asname == name or (not a.asname and a.name.split(".")[0] == name):
            module = importlib.import_module(a.name)
            return module if a.asname else importlib.import_module(name)
    return None


def reaches_out(nodes, library, dates):
    """A reason when code that uses only pure standard modules still gets at something else through them: another module
    that one of them imports (json.codecs.builtins.open), its private parts, the clock, the time zone, random numbers, or
    the frame of a generator. `library`: {name: import statement}; `dates`: could a value be a date?"""
    import types
    bound = {}
    for name, stmt in library.items():
        try:
            bound[name] = bound_object(stmt, name)
        except Exception as e:
            return "the module of %s could not be loaded (%s)" % (name, type(e).__name__)
    for node in nodes:
        inner, called = set(), {id(x.func): x for x in ast.walk(node) if isinstance(x, ast.Call)}

        def look(n):
            """The module, class or function that a dotted name means, or None. Raises Refused."""
            if isinstance(n, ast.Name):
                return bound.get(n.id)
            if not isinstance(n, ast.Attribute):
                return None
            base = look(n.value)
            if not isinstance(base, types.ModuleType):
                return None
            inner.add(id(n.value))
            public = getattr(base, "__all__", None)
            out = getattr(base, n.attr, None)
            if isinstance(out, types.ModuleType):
                if n.attr.startswith("_") or not in_pure(out.__name__):
                    raise Refused("%s.%s is another module" % (base.__name__, n.attr))
            elif n.attr.startswith("_") or (public is not None and n.attr not in public and out is not None):
                raise Refused("%s.%s is not part of what that module offers" % (base.__name__, n.attr))
            return out
        texts = [x.value for x in ast.walk(node) if isinstance(x, ast.Constant) and isinstance(x.value, str)]
        attrs = {x.attr for x in ast.walk(node) if isinstance(x, ast.Attribute)}
        try:
            found = {}
            for n in ast.walk(node):
                if isinstance(n, (ast.Name, ast.Attribute)):
                    found[id(n)] = (n, look(n))
        except Refused as e:
            return str(e)
        for k, (n, what) in found.items():
            if isinstance(what, types.ModuleType) and k not in inner:
                return "the module %s is used as a value" % what.__name__
            where = getattr(what, "__module__", "") or ""
            if getattr(what, "__name__", "") in ("attrgetter", "methodcaller") and where.lstrip("_") == "operator":
                args = called[k].args if k in called else [None]
                for a in args if what.__name__ == "attrgetter" else args[:1]:
                    parts = a.value.split(".") if isinstance(a, ast.Constant) and isinstance(a.value, str) else ["_"]
                    if any(x.startswith("_") or x in CLOCK | OFTEN or FRAMES.match(x) for x in parts):
                        return "operator.%s with a name that is not plain" % what.__name__
            if getattr(what, "__name__", "") in OFTEN:
                return "%s reads or changes state that others share, or random numbers" % what.__name__
        for a in sorted(attrs):
            if FRAMES.match(a):
                return "it reads the attribute %s, which leads to the interpreter" % a
            if a in CLOCK and dates:
                return "it uses .%s, which can depend on the time of the run or on the time zone" % a
            if a in OFTEN and bound:
                return "it uses .%s, which reads or changes state that others share, or random numbers" % a
        if "format" in attrs and any(re.search(r"\{[^{}]*__", t) for t in texts):
            return "a format text that reads a special attribute"
        if dates and (any(":%s" in t for t in texts) or "strftime" in attrs and any("%s" in t for t in texts) or any(
                isinstance(x, ast.FormattedValue) and x.format_spec and "%s" in ast.unparse(x.format_spec)
                for x in ast.walk(node))):
            return "%s in the format of a date, which depends on the time zone"
    return None


def outside_names(node):
    """The names a function takes from outside itself, by Python's own rules of scope. A name bound in an inner function,
    a lambda or a comprehension is local there and nowhere else: `[open for open in xs]` leaves `open(..)` the built-in."""
    import symtable
    out = set()

    def go(table, top):
        for s in table.get_symbols():
            # symtable takes any table named "top" for the module: in a function of that name every local is "global" too
            if s.is_referenced() and (top or s.is_global() and (not s.is_local() or s.is_declared_global())):
                out.add(s.get_name())
        for t in table.get_children():
            go(t, False)
    go(symtable.symtable(ast.unparse(node), "unit", "exec"), True)
    return out


def rewritten_names(node):
    """A reason when the tracer's rewriting of `node`, which goes by spelling, would not keep its meaning, or when a text could
    be made in a place it does not see."""
    bound, loops, spots = set(), False, set()
    for x in ast.walk(node):
        if isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del)):
            bound.add(x.id)
        elif isinstance(x, ast.arg):
            bound.add(x.arg)
        elif isinstance(x, (ast.FunctionDef, ast.ExceptHandler)) and x.name and x is not node:
            bound.add(x.name)
        loops = loops or isinstance(x, ast.For)
        good = []
        if isinstance(x, ast.Call):
            good = [x.func] + x.args + [k.value for k in x.keywords]
            if isinstance(x.func, ast.Name) and x.func.id == "isinstance":
                good += [e for a in x.args if isinstance(a, ast.Tuple) for e in a.elts]
        elif isinstance(x, ast.Attribute):
            good = [x.value]
        elif isinstance(x, ast.Compare):
            good = [x.left] + x.comparators + [e for c in x.comparators if isinstance(c, (ast.Tuple, ast.List)) for e in c.elts]
        elif isinstance(x, ast.MatchClass):
            good = [x.cls]
        spots.update(id(g) for g in good)
        for note in (getattr(x, "annotation", None), getattr(x, "returns", None)):
            if isinstance(note, ast.AST):
                spots.update(id(y) for y in ast.walk(note))
    if loops and bound & {"range", "len"}:
        return "it gives %s a meaning of its own" % sorted(bound & {"range", "len"})[0]
    calls = {id(x.func) for x in ast.walk(node) if isinstance(x, ast.Call)}
    for x in ast.walk(node):
        if isinstance(x, ast.Name) and x.id == "str" and isinstance(x.ctx, ast.Load):
            if "str" in bound and id(x) not in calls:
                return "it gives str a meaning of its own"
            if "str" not in bound and id(x) not in spots:
                return "it keeps str as a value, and a text it makes later can show an address"
        if isinstance(x, ast.Attribute) and x.attr in ("format", "format_map") and id(x) not in calls:
            return "it keeps .%s as a value, and a text it makes later can show an address" % x.attr
    return None


# Built-ins with nothing outside the program to reach, which the tracer has no meaning for: fine where the code just runs.
RUN_BUILTINS = {"bin", "hex", "oct", "pow", "type", "complex", "AttributeError", "callable", "hasattr"}


def bound_nowhere(tree):
    """A test: is this name given a value nowhere in the file, nor by Python itself? Using it is then a NameError."""
    import builtins
    known, open_ = set(dir(builtins)) | {"exit", "quit", "help", "copyright", "credits", "license", "_"}, False
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            for a in n.names:
                known.add(a.asname or a.name.split(".")[0])
                open_ = open_ or a.name in ("*", "builtins")
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            known.add(n.name)
        elif isinstance(n, ast.Name):
            if not isinstance(n.ctx, ast.Load):
                known.add(n.id)
            open_ = open_ or n.id in ("globals", "exec", "eval", "vars", "setattr", "__dict__", "__builtins__")
        elif isinstance(n, ast.arg):
            known.add(n.arg)
        elif isinstance(n, (ast.Global, ast.Nonlocal)):
            known.update(n.names)
        elif isinstance(n, ast.Attribute):
            open_ = open_ or n.attr in ("__dict__", "__globals__")
        for part in ("name", "rest"):           # except ... as e; case ... as x; case [*rest]; type parameters
            v = getattr(n, part, None)
            if isinstance(v, str):
                known.add(v)
    # the tester supplies these names itself, so running would not show that they are missing
    known |= {x for names in list(INJECTED.values()) + list(RUN_INJECTED.values()) for x in names}
    return lambda name: not open_ and name not in known and not name.startswith("__")


WIRE, UNKNOWN = "_ap_outside", "_ap_unknown"


def note_names(note):
    """The names in an annotation, also inside a text; None when it is more than names, brackets and `|`."""
    out = set()
    for x in ast.walk(note):
        if isinstance(x, ast.Name):
            out.add(x.id)
        elif isinstance(x, ast.Constant) and isinstance(x.value, str):
            try:
                inner = note_names(ast.parse(x.value, mode="eval").body)
            except (SyntaxError, ValueError, RecursionError):
                inner = {""}
            if inner is None:
                return None
            out |= inner
        elif isinstance(x, (ast.Call, ast.NamedExpr, ast.Await, ast.Yield, ast.YieldFrom, ast.Lambda, ast.ListComp, ast.GeneratorExp,
                            ast.SetComp, ast.DictComp)):
            return None
    return out


def without_notes(node, known, made=None):
    """(`node` without the type notes that have no effect on a run, the notes to blank out in the text). A note on a local
    name is never evaluated. One in the signature is evaluated when the function is defined, before any call, and then only
    kept. `made`: the notes of the parameters say how arguments are made; those for which it says yes stay, and the others are
    named UNKNOWN, a type that nothing makes a value of."""
    node, gone = copy.deepcopy(node), []

    def drop(note):
        got = None if note is None else note_names(note)
        return got is not None and not got <= known
    a = node.args
    for x in a.posonlyargs + a.args + a.kwonlyargs + [y for y in (a.vararg, a.kwarg) if y]:
        if x.annotation is not None and note_names(x.annotation) is not None and (not made(x.annotation) if made else drop(x.annotation)):
            if made:
                x.annotation.stands = UNKNOWN
            gone.append(x.annotation)
            x.annotation = None
    if drop(node.returns):
        gone.append(node.returns)
        node.returns = None

    def inside(n):
        for x in ast.iter_child_nodes(n):
            if isinstance(x, ast.ClassDef):
                continue
            if isinstance(x, ast.AnnAssign) and note_names(x.annotation) is not None:
                x.annotation = ast.copy_location(ast.Constant(None), x.annotation)
            inside(x)
    inside(node)
    return node, gone


def blank_notes(lines, notes):
    """`lines` with each of these annotations replaced by `object` (or what it `stands` for), on the same lines."""
    for n in sorted(notes, key=lambda n: (n.lineno, n.col_offset), reverse=True):
        word = getattr(n, "stands", "object").encode()
        first, last = n.lineno - 1, n.end_lineno - 1
        a, b = lines[first].encode(), lines[last].encode()
        if first == last:
            lines[first] = (a[:n.col_offset] + word + a[n.end_col_offset:]).decode()
        else:
            lines[first] = (a[:n.col_offset] + b"(" + word).decode()
            lines[first + 1:last] = [""] * (last - first - 1)
            lines[last] = (b")" + b[n.end_col_offset:]).decode()


def gate_python(text, name, foreign=None, needs=None, names=None, running=False, wires=False):
    """The function in a form that may be run (see gate_once). `wires`: a method or attribute of a class that the gate does
    not accept is replaced by a wire, which ends the run as "not analysed" the moment anything touches it. A run that does
    not touch it is a run of the real code, since nothing else about the class differs."""
    cut = {}
    while True:
        wanted = set()
        try:
            out = gate_once(text, name, foreign, wanted, names, running, cut, wires)
        except Refused as e:
            part = getattr(e, "part", None)
            if not wires or part is None or part in cut or len(cut) >= 200:
                raise
            cut[part] = str(e)
            continue
        if needs is not None:
            needs.update(wanted)
        return out


def gate_once(text, name, foreign, needs, names, running, cut, wires):
    """The function may be run on inputs the solver chooses only if it is self-contained: it
    reads nothing but its arguments, literal module constants, harmless built-ins and other
    such functions of the file. Returns the file with everything else blanked out (line
    numbers kept), so that nothing else in the file is executed either.

    `running`: the code will only be run, not traced. Then a few more harmless built-ins may be used, a pure standard
    module may be imported inside the function, and a name that is defined nowhere is let through: the run shows it."""
    why = names_check.spelling(text, "python")
    if why:
        raise Refused(why)
    try:
        tree = ast.parse(text)
    except SyntaxError as e:
        raise Refused("the file does not parse: %s" % e.msg)
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    classes = {n.name: n for n in tree.body if isinstance(n, ast.ClassDef)}
    buildable = forms = class_forms(tree, foreign)
    if running:
        buildable = dict(buildable, **{n: {} for n, c in classes.items() if plain_enum(c, tree) or plain_record(c, tree)})
    # A name the tracer supplies is accepted only where the file imports that very name from
    # that very module: otherwise it would stand for something else in the real program.
    supplied = set()
    for n in tree.body:
        if isinstance(n, ast.ImportFrom) and n.level == 0 and n.module in INJECTED:
            supplied.update(a.name for a in n.names if a.asname is None and a.name in INJECTED[n.module])
        if running and isinstance(n, ast.ImportFrom) and n.level == 0 and n.module in RUN_INJECTED:
            supplied.update(a.name for a in n.names if a.asname is None and a.name in RUN_INJECTED[n.module])
    supplied -= set(defs) | set(classes)
    pure = PURE | {"datetime", "typing", "collections.abc"} if running else PURE         # what reads the clock is refused by its name (reaches_out)
    library = {}                    # name bound by an import of a pure standard module -> its statement
    for n in tree.body:
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name in pure:
                    library[a.asname or a.name.split(".")[0]] = n
        elif isinstance(n, ast.ImportFrom) and n.level == 0 and n.module in PURE | (pure & {"typing", "collections.abc"}):
            for a in n.names:
                if a.name != "*":
                    library[a.asname or a.name] = n
    for bound in set(defs) | set(classes):
        library.pop(bound, None)
    for n in ast.walk(tree):        # `import urllib.request` adds to the name that `import urllib.parse` bound
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.asname is None and "." in a.name and a.name not in pure and a.name != "collections.abc":
                    library.pop(a.name.split(".")[0], None)
    safe = SAFE_BUILTINS | supplied | (RUN_BUILTINS if running else set())
    missing = bound_nowhere(tree) if running else lambda name: False
    local = {}                      # name bound by an import inside a function -> its statement
    consts, needs_ = {}, {}
    for n in tree.body:
        value = n.value if isinstance(n, (ast.Assign, ast.AnnAssign)) else None
        target = (n.targets[0] if isinstance(n, ast.Assign) and len(n.targets) == 1 else
                  n.target if isinstance(n, ast.AnnAssign) else None)
        if value is None or not isinstance(target, ast.Name):
            continue
        if running and "TypeVar" in supplied and isinstance(value, ast.Call) and isinstance(value.func, ast.Name) \
                and value.func.id == "TypeVar" and len(value.args) == 1 and isinstance(value.args[0], ast.Constant) and not value.keywords:
            consts[target.id], needs_[target.id] = n, set()      # stands for any type: the tests use one
            continue
        try:
            ast.literal_eval(value)
            consts[target.id], needs_[target.id] = n, set()
            continue
        except (ValueError, SyntaxError, TypeError, MemoryError, RecursionError):
            pass
        # A module value computed once from literals, earlier such values and pure standard
        # modules: the same every time the file is loaded, so it may be evaluated.
        used, plain = set(), True
        for x in ast.walk(n):
            if isinstance(x, UNSAFE_NODES + (ast.Lambda, ast.NamedExpr)) or (
                    isinstance(x, ast.Attribute) and x.attr.startswith("__")):
                plain = False
            elif isinstance(x, ast.Name) and isinstance(x.ctx, ast.Load):
                if x.id in consts or x.id in library:
                    used.add(x.id)
                elif x.id not in safe:
                    plain = False
        comps = [x for x in ast.walk(value) if isinstance(x, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))]
        if plain and not comps:
            consts[target.id], needs_[target.id] = n, used
    # A name assigned more than once at module level, or anywhere with `global`, is not a constant.
    counts = {}
    for n in tree.body:
        for x in ast.walk(n) if not isinstance(n, (ast.FunctionDef, ast.ClassDef)) else []:
            if isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del)):
                counts[x.id] = counts.get(x.id, 0) + 1
    for k in [k for k in consts if counts.get(k, 0) != 1]:
        del consts[k]
    # A module value that anything in the file changes is state, not a constant: a function that
    # reads it gives results that depend on what ran before, which no run from a fresh start shows.
    changed = set()
    for x in ast.walk(tree):
        base = None
        if isinstance(x, (ast.Subscript, ast.Attribute)) and isinstance(x.ctx, (ast.Store, ast.Del)):
            base = x.value
        elif isinstance(x, ast.AugAssign):
            base = x.target.value if isinstance(x.target, (ast.Subscript, ast.Attribute)) else x.target
        elif isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and x.func.attr in MUTATORS:
            base = x.func.value
        elif isinstance(x, ast.Global):
            changed.update(x.names)
        while isinstance(base, (ast.Subscript, ast.Attribute)):
            base = base.value
        if isinstance(base, ast.Name):
            changed.add(base.id)
    stateful = {k for k in consts if k in changed}
    foreign = {k: v for k, v in (foreign or {}).items() if k not in defs and k not in classes and k not in consts}
    needs = set() if needs is None else needs

    def take_foreign(local_name, user, attr=None):
        """A name from another file of the project: that file is gated for it as well."""
        entry = foreign[local_name]
        stmt = entry[-1]
        if isinstance(stmt, ast.Import) and len(stmt.names) != 1:
            raise Refused("%s uses %s, imported on a line that also imports other modules" % (user, local_name))
        if entry[0] == "from":
            needs.add((entry[1], entry[2], entry[3]))
        elif attr is None:
            raise Refused("%s uses the module %s as a value" % (user, local_name))
        else:
            needs.add((entry[1], attr, entry[2]))
        keep["import " + local_name] = stmt

    def take_const(c0, user):
        pending_ = [c0]
        while pending_:
            c_ = pending_.pop()
            if c_ in library:
                stmt = library[c_]
                if isinstance(stmt, ast.Import) and any(a.name not in pure for a in stmt.names):
                    raise Refused("%s uses %s, imported on a line that also imports other modules" % (user, c_))
                keep["import " + c_] = stmt
            elif c_ in stateful:
                raise Refused("%s uses %s, a module-level value that the file changes; the result would "
                              "depend on earlier calls" % (user, c_))
            elif c_ not in consts:
                raise Refused("%s uses %s, which is not a constant of the file" % (user, c_))
            elif "=" + c_ not in keep:
                keep["=" + c_] = consts[c_]
                pending_ += list(needs_of[c_])

    needs_of = needs_
    if names is None:
        target, owner = find_def(tree, name)
        if target is None:
            raise Refused("it is not a function or method at the top of the file")
        start = [owner.name if owner else name]
    else:
        start = list(names)
    keep, todo, units = {}, start, []
    asked = {}                      # what the function reaches -> what mentions it first
    notes, wired = [], []           # annotations to blank out; (names, nodes, why) of parts of classes to replace

    def refuse(e, at):
        """Refused, with the part of a class through which the function reaches what is refused, if there is one."""
        seen = set()
        while at is not None and at not in seen:        # functions that call each other mention each other
            seen.add(at)
            if "." in at and at != name:
                e.part = at
                break
            at = asked.get(at)
        return e
    known = safe | set(library) | set(consts)
    # other tools read the notes of the parameters themselves and get them as they are
    # what the tester can make a value of stays too: enumerations, and classes of this and other files that can be defined
    enums = {k for k, c in classes.items() if len(c.bases) == 1 and ast.unparse(c.bases[0]).split(".")[-1] in ("Enum", "IntEnum", "StrEnum", "Flag", "IntFlag")
             or running and plain_record(c, tree)}
    makes = (lambda note: annotation_kind(note, class_kinds) is not None or note_names(note) <= known | enums | set(forms) | set(foreign)
             ) if wires else (lambda note: True)
    class_kinds = {k: v for k, v in forms.items() if not v["error"]}
    here = None                     # what is being looked at
    try:
        while todo or units:
            if not units:
                f = here = todo.pop()
                if f in keep:
                    continue
                if f not in classes and f not in defs:
                    # (only when another file asked for this name)
                    if f in consts or f in stateful:
                        take_const(f, "another file")
                    elif f in foreign:
                        take_foreign(f, "another file")
                    else:
                        raise Refused("%s is not a function, class or constant at the top of its file" % f)
                    continue
                if f in classes:
                    # Any method of a class may be reached through an object, so all of them are checked.
                    if f not in buildable:
                        raise Refused("the class %s has bases, decorators or a constructor of a form outside "
                                      "this version" % f)
                    generic = forms[f]["generic"] if f in forms else []
                    notes.extend(generic)           # blanked out: `object` in its place
                    for b in [b for b in classes[f].bases if b not in generic]:
                        if b.id in library:         # an enumeration: its base comes from the module enum
                            keep["import " + b.id] = library[b.id]
                        elif b.id in classes:
                            asked.setdefault(b.id, f)
                            todo.append(b.id)
                        elif b.id in foreign:
                            take_foreign(b.id, f)
                    body_ = []
                    for names_, nodes, why in class_parts(classes[f]):
                        label = "%s.%s" % (f, names_[0]) if names_ else f
                        why = cut.get(label) or why
                        member = f not in forms and not all(isinstance(x, ast.FunctionDef) for x in nodes)      # of an enumeration
                        if why and (not wires or not names_ or label == name or member):
                            raise Refused(why)
                        if why:
                            wired.append((names_, nodes, "%s, which is not analysed: %s" % (label, why)))
                        else:
                            body_ += nodes
                    lost = {n for names_, nodes, _ in wired if nodes[0] in classes[f].body for n in names_}
                    for m in body_:             # a default is worked out in the class, where such a name means the wire
                        if isinstance(m, ast.FunctionDef) and lost & {
                                x.id for d in m.args.defaults + [y for y in m.args.kw_defaults if y]
                                for x in ast.walk(d) if isinstance(x, ast.Name)}:
                            here = "%s.%s" % (f, m.name)
                            raise Refused("a default of %s is an attribute that is not analysed" % here)
                    keep[f] = shell = copy.copy(classes[f])
                    shell.body = body_ or [ast.copy_location(ast.Pass(), classes[f])]
                    for k_, m in enumerate(body_):
                        if isinstance(m, ast.FunctionDef):
                            bare, gone = without_notes(m, known, makes if "%s.%s" % (f, m.name) == name or m.name == "__init__" else None)
                            notes.extend(gone)
                            shell.body[k_] = bare
                            units.append(("%s.%s" % (f, m.name), bare))
                    for x in body_:                 # field annotations and defaults run when the class is defined
                        if not isinstance(x, ast.FunctionDef):
                            for n in ast.walk(x):
                                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load):
                                    if n.id in defs or n.id in classes:
                                        asked.setdefault(n.id, f)
                                        todo.append(n.id)
                                    elif running and n.id in library and all(a.name in pure for a in library[n.id].names if isinstance(library[n.id], ast.Import)):
                                        keep["import " + n.id] = library[n.id]
                                    elif n.id not in safe:
                                        raise Refused("the class %s uses %s, which comes from outside" % (f, n.id))
                    continue
                if defs[f].decorator_list:
                    raise Refused("%s is decorated" % f)
                bare, gone = without_notes(defs[f], known, makes if f == name else None)
                notes.extend(gone)
                keep[f] = bare
                units.append((f, bare))
                continue
            f, node = units.pop()
            here = f
            above = {id(n.func.value) for n in ast.walk(node) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                     and isinstance(n.func.value, ast.Call) and not n.func.value.args and not n.func.value.keywords
                     and isinstance(n.func.value.func, ast.Name) and n.func.value.func.id == "super"} if "." in f else set()
            parents = {id(n.func) for n in ast.walk(node) if isinstance(n, ast.Call) and id(n) in above}     # super().m(..)
            outside = outside_names(node)
            why = rewritten_names(node)
            if why:
                raise Refused("%s cannot be traced: %s" % (f, why))
            bases = {id(x.value): x.attr for x in ast.walk(node)
                     if isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name)}
            plain_errors = os_error_plain(node)
            for n in ast.walk(node):
                if running and isinstance(n, (ast.Import, ast.ImportFrom)):
                    pure = (all(a.name in PURE for a in n.names) if isinstance(n, ast.Import) else
                            n.level == 0 and n.module in PURE and all(a.name != "*" for a in n.names))
                    bound = [a.asname or a.name.split(".")[0] for a in n.names]
                    if not pure or any(b in library or b in local or b in foreign for b in bound):
                        raise Refused("%s contains %s" % (f, type(n).__name__))
                    local.update((b, n) for b in bound)
                    continue
                if isinstance(n, UNSAFE_NODES) and not isinstance(n, ast.Nonlocal):
                    raise Refused("%s contains %s" % (f, type(n).__name__))
                if isinstance(n, ast.FunctionDef) and n is not node and n.decorator_list:
                    raise Refused("%s contains the decorated function %s" % (f, n.name))
                if not running and isinstance(n, ast.Compare) and any(isinstance(o, (ast.Is, ast.IsNot)) for o in n.ops) and not all(
                        isinstance(x, ast.Constant) and x.value is None for x in n.comparators):
                    raise Refused("%s uses 'is' on something other than None, which can tell a traced value "
                                  "from a real one" % f)
                if isinstance(n, ast.Attribute) and n.attr.startswith("__") and not (
                        n.attr == "__init__" and id(n.value) in above) and not (running and n.attr in ("__name__", "__qualname__")):
                    raise Refused("%s reads the attribute %s" % (f, n.attr))
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load) and n.id in outside:
                    if n.id in defs or n.id in classes:
                        asked.setdefault(n.id, f)
                        todo.append(n.id)
                    elif id(n) in parents:
                        pass
                    elif n.id in stateful or n.id in consts:
                        take_const(n.id, f)
                    elif n.id in library:
                        # the statement may import other things too: only pure modules may be on it
                        stmt = library[n.id]
                        if isinstance(stmt, ast.Import) and any(a.name not in pure for a in stmt.names):
                            raise Refused("%s uses %s, imported on a line that also imports other modules" % (f, n.id))
                        part = bases.get(id(n))
                        whole = [a.name for a in stmt.names if isinstance(stmt, ast.Import) and a.asname is None and a.name.startswith(n.id + ".")]
                        if whole and part and part not in [w.split(".")[1] for w in whole]:
                            raise Refused("%s uses %s.%s, and the file imports only %s" % (f, n.id, part, whole[0]))
                        keep["import " + n.id] = stmt
                    elif n.id in foreign:
                        take_foreign(n.id, f, bases.get(id(n)))
                    elif n.id not in safe and n.id not in plain_errors and not missing(n.id):
                        raise Refused("%s uses %s, which comes from outside the function" % (f, n.id))
    except Refused as e:
        raise refuse(e, here)
    why = names_check.python(tree, keep.values())
    if why:
        raise Refused(why)
    units = [n for n in keep.values() if not isinstance(n, (ast.Import, ast.ImportFrom))]
    brought = {k[7:] for k in keep if k.startswith("import ")}
    dates = any(b in foreign for b in brought) or any(
        isinstance(x, ast.Name) and x.id in ("date", "datetime") for n in units for x in ast.walk(n))
    bound = dict(local, **{b: library[b] for b in brought if b in library})
    why = reaches_out(units, bound, dates)
    if why:
        e = Refused("the function reaches outside itself: " + why)
        for c in units if wires else []:            # one method of a class alone may be the reason
            for m in c.body if isinstance(c, ast.ClassDef) else []:
                if isinstance(m, ast.FunctionDef) and reaches_out([m], bound, dates):
                    refuse(e, "%s.%s" % (c.name, m.name))
        raise e
    lines = text.split("\n")

    def span(node):
        return range(min([node.lineno] + [d.lineno for d in getattr(node, "decorator_list", [])]) - 1, node.end_lineno)
    wanted = {i for node in keep.values() for i in span(node)}
    dropped = [x for c in keep.values() if isinstance(c, ast.ClassDef) for x in classes[c.name].body
               if (x.lineno, x.col_offset) not in {(y.lineno, y.col_offset) for y in c.body}]
    blank_notes(lines, notes)
    gone_ = {i for x in dropped for i in span(x)}
    used = {i for c in keep.values() if isinstance(c, ast.ClassDef) for x in c.body for i in span(x) if not isinstance(x, ast.Pass)}
    used |= {c.lineno - 1 for c in keep.values() if isinstance(c, ast.ClassDef)}
    if gone_ & used:
        raise Refused("two parts of a class stand on one line, and one of them is outside this version")
    for i in gone_:
        lines[i] = ""
    for names_, nodes, why in wired:
        at = nodes[-1]
        lines[at.lineno - 1] = " " * at.col_offset + " = ".join(names_ + ["%s(%s)" % (WIRE, json.dumps(why[:300]))])
    return "\n".join(l if i in wanted else "" for i, l in enumerate(lines))


C_WORDS = {"if", "while", "for", "return", "switch", "do", "else", "case", "int", "long", "unsigned", "signed",
           "bool", "_Bool"}


def without_comments(src):
    """C, Java or Rust source with comments blanked and literals kept: a contract comment may
    name forall(...) or len(...), which are not calls of the program."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c in "\"'":
            j = i + 1
            while j < n and src[j] != c:
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
        elif src.startswith("//", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src.startswith("/*", i):
            j = src.find("*/", i + 2)
            out.append(" ")
            i = n if j < 0 else j + 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def gate_c(text, name, funcs):
    """Only functions of the file may be called: nothing from a library runs on chosen inputs."""
    todo, seen = [name], set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        src = funcs[f].get("source") or ""
        if "{" not in src:
            raise Refused("the source of %s is not available" % f)
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*\(", without_comments(src[src.index("{"):])):
            if m.group(1) in funcs:
                todo.append(m.group(1))
            elif m.group(1) not in C_WORDS:
                raise Refused("%s calls %s, which is not defined in this file" % (f, m.group(1)))


# ---------------------------------------------------------------- tracers

class PythonTracer:
    trust = ("the Python tracer's table of operator meanings for int, bool, float, str, list and dict, and its "
             "rewriting of for loops into loops over a position (ap/engine/sym/py_runtime.py)")

    def __init__(self, text, fn, work):
        source = SOURCE[0]
        needs = set()
        text = gate_python(text, fn["name"], local_imports(ast.parse(text), source) if source else None, needs, wires=True)
        self.path = os.path.join(work, "unit.py")
        with open(self.path, "w", encoding="utf-8") as fh:
            fh.write(text)
        self.name = fn["name"]
        # Other files of the project the function reaches: each is reduced, by the same gate, to
        # the functions, classes and constants that are needed, and loaded in place of the real file.
        self.modules, self.package = [], (unit_package(source) if source else "")
        wanted, files, done = {}, {}, {}
        while True:
            for module, attr, file in needs:
                wanted.setdefault(module, set()).add(attr)
                files[module] = file
            todo = [m for m in wanted if done.get(m) != frozenset(wanted[m])]
            if not todo:
                break
            if len(wanted) > 24:
                raise Refused("the function reaches more than 24 other files of the project")
            for module in todo:
                with open(files[module], encoding="utf-8") as fh:
                    other = fh.read()
                try:
                    tree = ast.parse(other)
                except SyntaxError as e:
                    raise Refused("the file %s does not parse: %s" % (os.path.basename(files[module]), e.msg))
                try:
                    gated = gate_python(other, None, local_imports(tree, files[module]), needs,
                                        names=sorted(wanted[module]), wires=True)
                except Refused as e:
                    raise Refused("in %s: %s" % (os.path.basename(files[module]), e))
                done[module] = frozenset(wanted[module])
                out = os.path.join(work, "mod_%d.py" % list(wanted).index(module))
                with open(out, "w", encoding="utf-8") as fh:
                    fh.write(gated)
                self.modules = [m for m in self.modules if m["name"] != module] + [{
                    "name": module, "file": out, "package": os.path.basename(files[module]) == "__init__.py"}]
        self.kinds = [kind_of(t) for _, t in fn["params"]]

    def run(self, inputs, plain=False):
        cmd = [sys.executable, "-I", os.path.join(HERE, "py_runtime.py"), self.path, self.name,
               json.dumps(self.kinds), json.dumps(inputs)] + (["--plain"] if plain else []) + (
                   ["--shape", json.dumps(self.shape)] if getattr(self, "shape", None) else []) + (
                   ["--cuts", json.dumps(self.cuts)] if getattr(self, "cuts", None) else []) + (
                   ["--calls", json.dumps(self.calls)] if getattr(self, "calls", None) else []) + (
                   ["--modules", json.dumps({"package": self.package, "modules": self.modules})]
                   if self.modules or self.package else [])
        r = procs.call(cmd, capture_output=True, text=True, timeout=20)
        if r.returncode != 0:
            return {"events": [], "outcome": {"unsupported": "the function could not be run: "
                                              + (r.stderr.strip().split("\n") or [""])[-1][:160]}}
        return json.loads(r.stdout)


C_TYPES = [(r"\bunsigned\s+char\b", "ap_u8"), (r"\bsigned\s+char\b", "ap_i8"),
           (r"\bunsigned\s+short(\s+int)?\b", "ap_u16"), (r"\b(signed\s+)?short(\s+int)?\b", "ap_i16"),
           (r"\bunsigned\s+long\s+long(\s+int)?\b|\bunsigned\s+long(\s+int)?\b", "ap_u64"),
           (r"\bunsigned(\s+int)?\b", "ap_u32"),
           (r"\b(signed\s+)?long\s+long(\s+int)?\b|\b(signed\s+)?long(\s+int)?\b", "ap_i64"),
           (r"\b(signed\s+)?int\b|\bsigned\b", "ap_i32"), (r"\b(_Bool|bool)\b", "ap_bool")]

# no copy is left out, so that returning a variable without a value is seen
C_TRACED = ["clang++", "-std=c++17", "-w", "-fno-elide-constructors", "-I", HERE]


def c_structs(text):
    """The names of the structs whose members are all traced values: `struct S`, and S after a typedef."""
    out = set()
    for m in re.finditer(r"(\btypedef\s+)?\bstruct\b\s*(\w+)?\s*\{([^{}]*)\}\s*(\w+)?", mask_c(text)):
        rows = [x.strip() for x in m.group(3).split(";") if x.strip()]
        parts = [re.fullmatch(r"([\w\s]*?)\b(\w+(?:\s*\[\s*\w+\s*\])*(?:\s*,\s*\w+(?:\s*\[\s*\w+\s*\])*)*)", x) for x in rows]
        if rows and all(p and c_tracked(p.group(1)) for p in parts):
            out |= {"struct " + m.group(2)} if m.group(2) else set()
            out |= {m.group(4)} if m.group(1) and m.group(4) else set()
    return out


def mask_c(text):
    """The text without comments and literals."""
    return re.sub(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'', " ", text, flags=re.S)


def c_tracked(name, structs=()):
    """Whether a C variable of this type is a traced value, or a struct of traced values."""
    if " ".join(name.split()) in structs:
        return True
    name = re.sub(r"\b(const|volatile|register)\b", "", name)
    for pattern, new in C_TYPES:
        name = re.sub(pattern, new, name)
    return re.fullmatch(r"\s*ap_\w+\s*", name) is not None


def c_forms(text, base=0):
    """Three forms of C that the traced types, being C++ classes, would read differently or not at all, written so that they
    mean the same: the value of c ? a : b has the common type of a and b; a switch decides about its values in their order;
    and a constant table checks its index and knows its contents."""
    from . import front_ts
    data = text.encode()
    tx = lambda n: n.text.decode("utf-8", "replace")

    def tables(n):
        """The declaration of a constant table as a table of traced values, or None."""
        d = n.children_by_field_name("declarator")
        marks = [tx(c) for c in n.children if c.type == "type_qualifier"]
        if len(d) != 1 or d[0].type != "init_declarator" or "const" not in marks or "volatile" in marks:
            return None
        name, items = d[0].child_by_field_name("declarator"), d[0].child_by_field_name("value")
        if name.type != "array_declarator" or items is None or items.type != "initializer_list" or \
                name.child_by_field_name("declarator").type != "identifier" or not c_tracked(tx(n.child_by_field_name("type"))) or \
                any(c.type in ("initializer_list", "initializer_pair") for c in items.named_children):
            return None
        size = name.child_by_field_name("size")
        return "static const ap::TableOf<%s>::type %s(%s, %s);" % (
            tx(n.child_by_field_name("type")), tx(name.child_by_field_name("declarator")),
            "ap::label(%s)" % tx(size) if size is not None else "-1", tx(items)) + "\n" * tx(n).count("\n")

    def labels(body):
        out, todo = [], [body]
        while todo:
            n = todo.pop(0)
            if n.type == "switch_statement":
                continue
            if n.type == "case_statement" and n.child_by_field_name("value") is not None:
                if any(c.type == "..." for c in n.children):
                    raise Refused("a range of values in a case")
                out.append(tx(n.child_by_field_name("value")))
            todo = list(n.children) + todo
        return out

    def render(n, depth=0):
        if n.type == "declaration" and n.parent.type == "translation_unit":
            made = tables(n)
            if made is not None:
                return made
        inner = depth + (n.type == "conditional_expression")
        if inner > 6:
            raise Refused("conditional expressions nested more than six deep")
        new = {}
        if n.type == "conditional_expression":
            a, b = n.child_by_field_name("consequence"), n.child_by_field_name("alternative")
            if a is None or b is None or a.type == "comma_expression":
                raise Refused("a conditional expression of a form outside this version")
            ta, tb = render(a, inner), render(b, inner)
            # the operands are named a second time for their types only: neither runs twice
            common = "ap::pick<decltype(ap::common(ap::val(%s), ap::val(%s)))>" % (ta, tb)
            new = {a.id: "%s(%s)" % (common, ta), b.id: "%s(%s)" % (common, tb)}
        elif n.type == "switch_statement":
            cond, body = n.child_by_field_name("condition"), n.child_by_field_name("body")
            new = {cond.id: "(ap::chosen(%d, %s, {%s}))" % (
                n.start_point[0] + 1 + base, render(cond, inner), ", ".join("ap::label(%s)" % x for x in labels(body)))}
        if not n.children:
            return tx(n)
        out, at = [], n.start_byte
        for c in n.children:
            out += [data[at:c.start_byte].decode(), new[c.id] if c.id in new else render(c, inner)]
            at = c.end_byte
        return "".join(out) + data[at:n.end_byte].decode()

    root = front_ts.parser("c").parse(data).root_node
    if not re.search(r"\?|\bswitch\b|\bconst\b[^;(]*\[", text):
        return text
    return data[:root.start_byte].decode() + render(root) + data[root.end_byte:].decode()


C_SCALAR = re.compile(r"^(const\s+)?((un)?signed\s+)?(int|long(\s+long)?(\s+int)?|_Bool|bool)$|^(const\s+)?(un)?signed$")


# Words that Python keeps for itself and C, Java and Rust let a parameter have. Python reads an identifier in mathematical
# letters as the plain one (NFKC) and never as a keyword, so the parsed clause holds the parameter's own name.
KEPT = re.compile(r"(?<![\w.])(from|lambda|def|del|pass|with|yield|global|nonlocal|raise|except|elif|import|class|try|finally|while|return|"
                  r"async|await|assert)(?!\w)")
BOLD = lambda m: "".join(chr(0x1D41A + ord(c) - 97) for c in m[1])
LITERAL = re.compile(r'"(?:[^"\\]|\\.)*"' + r"|'(?:[^'\\]|\\.)*'")
# `in` and `is` are operators after a value, and names everywhere else
PLACED = re.compile(r"(?<![\w.])(in|is)(?!\w)")


def names(text):
    """Parameters named like words of Python, written so that Python's parser reads them as names. Literals stay."""
    def placed(m):
        before = re.search(r"([\w)\]}\"'.]+)\s*$", m.string[:m.start()])
        value = before and before[1] not in ("and", "or", "not", "if", "else", "in", "is", "for")
        negated = re.search(r"[\w)\]}\"']\s+not\s+$", m.string[:m.start()]) and not re.search(r"\b(and|or|not|if|else)\s+not\s+$", m.string[:m.start()])
        return m[0] if value or negated else BOLD(m)
    out, at = [], 0
    for m in list(LITERAL.finditer(text)) + [None]:
        part = text[at:m.start()] if m else text[at:]
        # the literal before this part is a value: `'a' in s`
        lead = "''" if at and part else ""
        out.append(PLACED.sub(placed, lead + KEPT.sub(BOLD, part))[len(lead):])
        if m:
            out.append(m[0])
            at = m.end()
    return "".join(out)


class Native(ast.NodeTransformer):
    """all/any over one range as forall/exists; `/` and `%` as C, Java and Rust compute them. `//` rounds down."""

    def visit_BinOp(self, n):
        self.generic_visit(n)
        f = {ast.Div: "tdiv", ast.Mod: "rem"}.get(type(n.op))
        return ast.Call(ast.Name(f, ast.Load()), [n.left, n.right], []) if f else n

    def visit_Call(self, n):
        self.generic_visit(n)
        if not (isinstance(n.func, ast.Name) and n.func.id in ("all", "any") and len(n.args) == 1 and not n.keywords
                and isinstance(n.args[0], ast.GeneratorExp) and len(n.args[0].generators) == 1):
            return n
        g, body = n.args[0].generators[0], n.args[0].elt
        if g.is_async or not isinstance(g.target, ast.Name) or not (
                isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range"
                and len(g.iter.args) in (1, 2) and not g.iter.keywords):
            return n
        every = n.func.id == "all"
        for c in reversed(g.ifs):
            body = (ast.Call(ast.Name("implies", ast.Load()), [c, body], []) if every else ast.BoolOp(ast.And(), [c, body]))
        lo = g.iter.args[0] if len(g.iter.args) == 2 else ast.Constant(0)
        return ast.Call(ast.Name("forall" if every else "exists", ast.Load()), [g.target, lo, g.iter.args[-1], body], [])


def native(text):
    """A clause of a C, Java or Rust function (after `c_ops`) in the forms that every reader of clauses knows. What cannot be
    parsed is left as it is, and refused where it is read."""
    text = names(text)
    if not re.search(r"\b(?:all|any)\s*\(|(?<!/)/(?!/)|%", text):
        return text
    sides = spec_lang._split_implies(text)
    if sides:
        return "%s ==> %s" % (native(sides[0]).strip(), native(sides[1]).strip())
    try:
        tree = ast.parse(text.replace("->", ".AP_TO.").strip(), mode="eval")
    except (SyntaxError, ValueError, RecursionError):
        return text
    return names(ast.unparse(Native().visit(tree))).replace(".AP_TO.", "->")


def c_ops(text):
    """A clause written with C's operators, in the clause language: && || ! true false; and the
    length of an array or slice as Rust and Java write it, a.len() and a.length. Then `native`."""
    return native(c_operators(text))


def c_operators(text):
    lit = re.compile(r'"(?:[^"\\]|\\.)*"' + r"|'(?:[^'\\]|\\.)*'")

    def outside(t):
        t = re.sub(r"\b([A-Za-z_]\w*)\.(?:len\(\)|length\b(?!\s*\())", r"len(\1)", t)
        t = names_check.SUFFIX.sub(lambda m: m[1] or m[2], t)
        t = re.sub(r"&&", " and ", t)
        t = re.sub(r"\|\|", " or ", t)
        t = re.sub(r"!(?!=)", " not ", t)
        return re.sub(r"\bfalse\b", "False", re.sub(r"\btrue\b", "True", t))
    # a string or character literal is part of the claim: nothing inside one is rewritten
    out, at = [], 0
    for m in lit.finditer(text):
        out += [outside(text[at:m.start()]), m.group(0)]
        at = m.end()
    return "".join(out) + outside(text[at:])


# What may stand around a loop that is cut: nothing here holds a value that the head could not report.
C_AROUND = ("compound_statement", "if_statement", "else_clause", "while_statement", "for_statement", "do_statement")
RUST_NAMED = ("identifier", "mut_pattern", "mutable_specifier", "tuple_pattern", "_", "(", ")", ",")
RUST_AROUND = ("block", "expression_statement", "if_expression", "else_clause", "while_expression")


def reaches_itself(text, name, lang):
    """Whether a function may be entered again while it runs. Then a loop head can be reached while an outer call is
    half done, with values that no head can report, and none of its loops is cut. Decided by names alone: every word in
    a function's text counts as a call, and a mention outside all functions (a table, a macro, a field) counts too."""
    from . import front_ts
    data = text.encode()
    root = front_ts.parser(lang).parse(data).root_node
    kinds = {"c": ("function_definition",), "rust": ("function_item",),
             "java": ("method_declaration", "constructor_declaration")}[lang]
    words = lambda b: set(re.findall(r"[^\W\d]\w*", b.decode()))
    bodies, rest, last = {}, b"", 0

    def visit(n):
        nonlocal rest, last
        if n.type in kinds or n.type == "comment" or n.type.endswith("_comment") or (
                n.type == "declaration" and any(c.type == "function_declarator" for c in n.children)):
            rest += data[last:n.start_byte] + b" "
            last = n.end_byte
            if n.type not in kinds:
                return
            ident = n.child_by_field_name("name") or n.child_by_field_name("declarator")
            while ident is not None and ident.type != "identifier":
                ident = ident.child_by_field_name("declarator")
            body = n.child_by_field_name("body")
            if ident is None:
                rest += data[n.start_byte:n.end_byte] + b" "
            elif body is not None:
                bodies.setdefault(ident.text.decode(), set()).update(words(data[body.start_byte:body.end_byte]))
            return
        for c in n.children:
            visit(c)

    visit(root)
    rest += data[last:]
    if root.has_error or name not in bodies or name in words(rest):
        return True
    done, todo = set(), [name]
    while todo:
        f = todo.pop()
        if f in done:
            continue
        done.add(f)
        if name in bodies[f]:
            return True
        todo += [g for g in bodies[f] if g in bodies]
    return False


def c_loops(text, name, base=0, points=False):
    """With points=True: the places between the statements of the function's body where it can
    be cut in the same way (see the end of this function). Otherwise:
    the loops of a C function that can be cut at their head: {line: (byte offset at which the
    head call goes, text of that call)}. A loop is listed only when every variable it mentions
    is a parameter or a local of a plain integer type that is in scope at the head, so that the
    head call can report the whole state the loop can change. Files with variables outside
    functions, or with static ones, have no such loops: their state is not in that list."""
    from . import front_ts
    data = text.encode()
    root = front_ts.parser("c").parse(data).root_node
    tx = lambda n: data[n.start_byte:n.end_byte].decode()

    def walk(n):
        yield n
        for c in n.children:
            yield from walk(c)

    def fname(n):
        d = n.child_by_field_name("declarator")
        while d is not None and d.type != "identifier":
            d = d.child_by_field_name("declarator")
        return tx(d) if d is not None else None

    target = None
    for n in root.children:
        if n.type == "declaration" and not any(c.type == "function_declarator" for c in walk(n)):
            return {}
        if n.type == "function_definition" and fname(n) == name:
            target = n
    if target is None or re.search(r"\bstatic\b", text):
        return {}

    def declared(decl):
        """[(name, plain?)] for one declaration or parameter."""
        words = " ".join(tx(c) for c in decl.children if c.type in (
            "primitive_type", "sized_type_specifier", "type_qualifier", "type_identifier", "struct_specifier",
            "enum_specifier", "union_specifier"))
        plain_type = bool(C_SCALAR.match(" ".join(words.split())))
        out = []
        for c in decl.children_by_field_name("declarator"):
            inner = c.child_by_field_name("declarator") if c.type == "init_declarator" else c
            ident = inner
            while ident is not None and ident.type != "identifier":
                ident = ident.child_by_field_name("declarator")
            if ident is not None:
                array = plain_type and decl.type == "parameter_declaration" and inner.type in (
                    "pointer_declarator", "array_declarator") and inner.child_by_field_name("declarator") == ident
                out.append((tx(ident), "arr" if array else plain_type and inner.type == "identifier"))
        return out

    params = []
    for n in walk(target.child_by_field_name("declarator")):
        if n.type == "parameter_declaration":
            params += declared(n)
    arrays = {v for v, kind in params if kind == "arr"}
    written = set()         # the array parameters the function writes through an index
    if arrays:
        # An array parameter is not part of the state a loop changes only if nothing in the
        # function writes through an index and the array is used for nothing but indexing.
        for n in walk(target.child_by_field_name("body")):
            if n.type in ("assignment_expression", "update_expression"):
                left = n.child_by_field_name("left") or n.child_by_field_name("argument")
                while left is not None and left.type == "parenthesized_expression":
                    left = left.named_children[0] if left.named_children else None
                if left is not None and left.type == "subscript_expression" and left.child_by_field_name(
                        "argument").type == "identifier" and tx(left.child_by_field_name("argument")) in arrays:
                    written.add(tx(left.child_by_field_name("argument")))
                    continue
                if left is None or left.type != "identifier":
                    return {}
            if n.type == "identifier" and tx(n) in arrays and not (
                    n.parent.type == "subscript_expression" and n.parent.child_by_field_name("argument") == n):
                return {}
    everything = dict(params)
    for n in walk(target):
        if n.type == "declaration":
            everything.update(declared(n))
    assigned = set()
    for n in walk(target):
        if n.type == "assignment_expression" and n.child_by_field_name("left").type == "identifier":
            assigned.add(tx(n.child_by_field_name("left")))
        elif n.type == "update_expression" and n.child_by_field_name("argument").type == "identifier":
            assigned.add(tx(n.child_by_field_name("argument")))
        elif n.type == "pointer_expression" and tx(n).startswith("&"):
            return {}
    heads = [l for l in walk(target) if l.type in ("while_statement", "for_statement", "do_statement")]
    out = {}
    for loop in heads:
        cond = loop.child_by_field_name("condition")
        line = loop.start_point[0] + 1 + base
        if loop.type == "do_statement" or cond is None or sum(1 for l in heads if l.start_point[0] + 1 + base == line) > 1:
            continue
        scope = list(params)
        node, ok = loop, True
        own = []
        if loop.type == "for_statement":
            init = loop.child_by_field_name("initializer")
            if init is not None and init.type == "declaration":
                own = declared(init)
                scope += own
        while node is not target and node.parent is not None:
            parent = node.parent
            if parent.type == "compound_statement":
                for c in parent.children:
                    if c.start_byte >= node.start_byte:
                        break
                    if c.type == "declaration":
                        scope += declared(c)
            elif parent.type == "for_statement":
                init = parent.child_by_field_name("initializer")
                if init is not None and init.type == "declaration":
                    scope += declared(init)
            elif parent == target:
                break
            elif parent.type not in C_AROUND:
                ok = False          # a switch, a label, or an expression that is half evaluated at the head
            node = parent
        names = dict(scope)
        inside = set()
        for n in walk(loop):
            if n.type == "declaration":
                inside.update(v for v, _ in declared(n))
        inside -= {v for v, _ in own}
        for n in walk(loop):
            if n.type == "identifier" and tx(n) in everything and tx(n) not in names and tx(n) not in inside:
                ok = False          # a variable the loop uses that the head could not report
        if not ok or len(names) != len(scope) or not all(names.values()) or inside & set(names):
            continue                # shadowing, or a variable that is not a plain integer
        param_names = {v for v, _ in params}
        args = "".join(', "%s", &%s, %d' % (v, v, 0 if v in param_names and v not in assigned and v not in written else 1)
                       for v in names if names[v] != "arr" or v in written)
        at = cond.start_byte + (1 if loop.type == "while_statement" else 0)
        out[line] = (at, "ap::cut(%d%s), " % (line, args))
    if not points:
        return out
    # Cut points between the statements of the body. In front of a statement that follows an
    # `if` or a loop, the whole state is the parameters and the locals declared so far: if all
    # of those are plain integers with a value, the function can be cut there exactly as at a
    # loop head. A point is only a place where a cut is possible; nothing is cut unless a
    # checked assertion is given for it.
    found, scope, after_branch = {}, list(params), False
    body = target.child_by_field_name("body")
    param_names = {v for v, _ in params}
    for st in body.children if body is not None else []:
        if st.type in ("{", "}", "comment"):
            continue
        if st.type == "labeled_statement" or any(n.type in ("goto_statement", "labeled_statement") for n in walk(st)):
            return {}
        line = st.start_point[0] + 1 + base
        names = dict(scope)
        if after_branch and st.type != "declaration" and line not in out and line not in found and len(
                names) == len(scope) and all(names.values()):
            args = "".join(', "%s", &%s, %d' % (v, v, 0 if v in param_names and v not in assigned and v not in written else 1)
                           for v in names if names[v] != "arr" or v in written)
            found[line] = (st.start_byte, "ap::cut(%d%s); " % (line, args))
        if st.type == "declaration":
            if any(c.type != "init_declarator" for c in st.children_by_field_name("declarator")):
                return found        # a local without a value: no point after it can report the state
            scope += declared(st)
        after_branch = st.type in ("if_statement", "while_statement", "for_statement", "do_statement")
    return found


def c_array_params(text, name, arrays):
    """Edits that give each pointer or array parameter of the function the traced array type:
    {key: (start byte, replacement text, end byte)}."""
    from . import front_ts
    data = text.encode()
    root = front_ts.parser("c").parse(data).root_node
    tx = lambda n: data[n.start_byte:n.end_byte].decode()
    out = {}
    for fdef in root.children:
        if fdef.type != "function_definition":
            continue
        d = fdef.child_by_field_name("declarator")
        while d is not None and d.type != "function_declarator":
            d = d.child_by_field_name("declarator")
        if d is None or tx(d.child_by_field_name("declarator")) != name:
            continue
        found = set()
        for p in d.child_by_field_name("parameters").children:
            if p.type != "parameter_declaration":
                continue
            ident = p.child_by_field_name("declarator")
            while ident is not None and ident.type != "identifier":
                ident = ident.child_by_field_name("declarator")
            if ident is not None and tx(ident) in arrays:
                t = arrays[tx(ident)]
                found.add(tx(ident))
                out["param %s %s" % (name, tx(ident))] = (p.start_byte, "ap::Arr<%d, %s> %s" % (
                    t.width, "true" if t.signed else "false", tx(ident)), p.end_byte)
        # An element that is read is a plain value of its type; one that is written stays a place.
        todo = [fdef.child_by_field_name("body")]
        while todo:
            n = todo.pop()
            if n is None:
                continue
            todo.extend(n.children)
            if n.type != "subscript_expression" or n.child_by_field_name("argument").type != "identifier" or tx(
                    n.child_by_field_name("argument")) not in found:
                continue
            up, me = n.parent, n
            while up is not None and up.type == "parenthesized_expression":
                up, me = up.parent, up
            target = up is not None and (
                (up.type == "assignment_expression" and up.child_by_field_name("left") == me)
                or (up.type == "update_expression" and up.child_by_field_name("argument") == me)
                or up.type == "pointer_expression")
            if not target:
                out["read %s %d" % (name, n.end_byte)] = (n.end_byte, ".get()", n.end_byte)
    return out


def c_condition_lines(text, base=0):
    """The text with every condition of an if, a loop or ?: written AP_AT(line, condition), so
    that a traced decision names its source line. Nothing moves to another line."""
    from . import front_ts
    data = text.encode()
    root = front_ts.parser("c").parse(data).root_node
    marks, todo = [], [root]
    while todo:
        n = todo.pop()
        todo.extend(n.children)
        if n.type not in ("if_statement", "while_statement", "do_statement", "for_statement", "conditional_expression"):
            continue
        cond = n.child_by_field_name("condition")
        if cond is None or cond.has_error:
            continue
        a, b = cond.start_byte, cond.end_byte
        if cond.type == "parenthesized_expression" and n.type != "conditional_expression":
            a, b = a + 1, b - 1
        line = cond.start_point[0] + 1 + base
        # at one position: the outer condition opens first and closes last
        marks.append((a, 0, -(b - a), "AP_AT(%d, " % line))
        marks.append((b, 1, b - a, ")"))
    out, last = [], len(data)
    for pos, _, _, piece in sorted(marks, key=lambda m: (m[0], m[1], m[2]), reverse=True):
        out.append(data[pos:last].decode())
        out.append(piece)
        last = pos
    out.append(data[:last].decode())
    return "".join(reversed(out))


def c_instrument(text, loops):
    data = text.encode()
    for edit in sorted(loops.values(), reverse=True):
        at, call, end = edit if len(edit) == 3 else (edit[0], edit[1], edit[0])
        data = data[:at] + call.encode() + data[end:]
    return data.decode()


def c_candidates(text, fn, params, kinds, local_kinds):
    """As candidates(), for a C function: the integer variables the function assigns are the loop
    variables, the others are terms."""
    src = fn.get("source") or ""
    consts = [0, 1]
    for m in re.finditer(r"(?<![\w.])(\d{1,4})(?![\w.])", src):
        if int(m.group(1)) not in consts:
            consts.append(int(m.group(1)))
    assigned = set(re.findall(r"\b([A-Za-z_]\w*)\s*(?:=(?!=)|\+=|-=|\*=|/=|%=|\+\+|--)", src))
    assigned |= set(re.findall(r"(?:\+\+|--)\s*([A-Za-z_]\w*)", src))
    assigned |= {v for v in local_kinds if v.startswith("_ap_i")}      # the position in a for loop
    lens = ["len(%s)" % p for p, k in zip(params, kinds) if isinstance(k, str) and k.startswith("list:")]
    return candidate_clauses(consts[:6], assigned, lens, local_kinds)


class CTracer:
    trust = ("the C tracer's table of operator meanings for int, unsigned, long and unsigned long under LP64 "
             "(ap/engine/sym/anyproof_sym.hpp), and compiling the function as C++ with those types substituted")

    def __init__(self, text, fn, work):
        self.whole = text
        why, trusted = names_check.c(text, "cpp" if CPLUS[0] else "c", SOURCE[0], [f["name"] for f in api.parse_source(text, "c")])
        if why:
            raise Refused(why)
        if trusted or C_TRUST[0]:
            self.trust = self.trust + "; " + (trusted or C_TRUST[0])
        try:
            self.prepare(text, fn, work)
        except Refused:
            # Another function in the file may be what does not compile: try this one alone.
            if not fn.get("source") or fn["source"].strip() == text.strip():
                raise
            self.prepare(fn["source"], fn, work)

    def prepare(self, text, fn, work):
        if not shutil.which("clang++"):
            raise Refused("clang++ is not installed")
        every = api.parse_source(text, "c")
        gate_c(text, fn["name"], {f["name"]: f for f in every})
        structs = c_structs(text)
        why = state.reason(text, "c", fn["name"], lambda nodes, bodies, macros: unfixed.unseen(
            nodes, macros, lambda t: c_tracked(t, structs)))
        if why:
            raise Refused(why)
        self.fn = fn
        for name, t in fn["params"] + [("the result", fn["ret"])]:
            if t.kind == "void" and name == "the result":
                continue
            if name != "the result" and kind_of(t) == "list:int" and t.elem.kind == "bv":
                continue
            if t.kind != "bool" and t.kind != "bv":
                raise Refused("%s has a type outside this version (integers and bool)" % name)
        for word in ("sizeof", "goto", "union", "#define"):
            if word in text:
                raise Refused("the file uses %s" % word)
        real = text             # the untraced run is built from the source as it is
        try:
            text = c_condition_lines(text, fn["line"] - 1 if text is not self.whole else 0)
        except Exception:
            pass                # decisions then carry no line, as before
        try:
            # when the function is traced alone, its loops keep their line numbers in the file
            alone = real is not self.whole
            if reaches_itself(self.whole, fn["name"], "c"):
                raise Refused("the function can call itself")
            self.loops = c_loops(text, fn["name"], fn["line"] - 1 if alone else 0)
            self.loops.update(c_loops(text, fn["name"], fn["line"] - 1 if alone else 0, points=True))
        except Exception:
            self.loops = {}             # no loop is cut: every result is then from whole runs only
        self.cuts = []
        arrays = {n: t.elem for n, t in fn["params"] if t.kind == "ref"}
        edits = dict(self.loops)
        # every function of the file takes its arrays as traced arrays, so that one can be handed on
        for f in every:
            mine = {n: t.elem for n, t in f["params"]
                    if t is not None and t.kind == "ref" and getattr(t.elem, "kind", None) == "bv"}
            if mine:
                edits.update(c_array_params(text, f["name"], mine))
        first = fn["line"] - 1 if text is not self.whole and real is not self.whole else 0
        traced = c_forms(c_instrument(text, edits) if edits else text, first)
        for pattern, new in C_TYPES:
            traced = re.sub(pattern, new, traced)
        args, plain_args = [], []
        for k, (_, t) in enumerate(fn["params"]):
            if t.kind == "ref":
                args.append("ap::input_arr<%d, %s>(%d, argv[%d])" % (
                    t.elem.width, "true" if t.elem.signed else "false", k, k + 1))
                # in C a void pointer converts to the parameter's own type (long and long long are both
                # 64 bits here, and newer compilers reject passing a pointer to one as the other)
                plain_args.append("(%s *)ap_a%d" % (self.ctype(t.elem), k) if CPLUS[0] else "(void *)ap_a%d" % k)
            elif t.kind == "bool":
                args.append("ap::input_bool(%d, argv[%d])" % (k, k + 1))
                plain_args.append("(_Bool)(argv[%d][0] == '1')" % (k + 1))
            else:
                args.append("ap::input<%d, %s>(%d, argv[%d])" % (t.width, "true" if t.signed else "false", k, k + 1))
                plain_args.append("(%s)strto%sll(argv[%d], 0, 10)" % (self.ctype(t), "" if t.signed else "u", k + 1))
        call = "%s(%s)" % (fn["name"], ", ".join(args))
        end = "%s; ap::done_void();" % call if fn["ret"].kind == "void" else "ap::ret(%s);" % call
        src = ('#include "anyproof_sym.hpp"\n#define main anyproof_user_main\n%s\n#undef main\n'
               "int main(int argc, char **argv) { (void)argc; ap::setup(); %s }\n" % (traced, end))
        self.untraceable = None
        try:
            try:
                self.bin = self.build(work, "traced.cpp", src, C_TRACED)
            except Refused:
                if not self.loops:
                    raise
                # The head calls are what does not compile: trace without them, so no loop is cut.
                plain_traced = c_forms(c_instrument(text, {k: v for k, v in edits.items() if k not in self.loops}), first)
                self.loops = {}
                for pattern, new in C_TYPES:
                    plain_traced = re.sub(pattern, new, plain_traced)
                src = src.replace(traced, plain_traced)
                self.bin = self.build(work, "traced.cpp", src, C_TRACED)
        except Refused as e:
            if not SEEDS.get(fn["name"]):
                raise
            # Not traceable, but a proposed input can still be run on the real function.
            self.bin, self.untraceable = None, str(e)
        pcall = "%s(%s)" % (fn["name"], ", ".join(plain_args))
        # the arrays are made first and printed after the call: what the real function left in them
        make = "".join("void *ap_a%d = ap_arr(argv[%d], %d); " % (k, k + 1, t.elem.width // 8)
                       for k, (_, t) in enumerate(fn["params"]) if t.kind == "ref")
        dump = "".join('printf("final %d"); for (long i = 0; i < strtol(argv[%d], 0, 10); i++) '
                       'printf(" %s", (%s)((%s *)ap_a%d)[i]); printf("\\n"); ' % (
                           k, k + 1, "%lld" if t.elem.signed else "%llu",
                           "long long" if t.elem.signed else "unsigned long long", self.ctype(t.elem), k)
                       for k, (_, t) in enumerate(fn["params"]) if t.kind == "ref")
        if fn["ret"].kind == "void":
            show = '%s%s; %sprintf("null\\n");' % (make, pcall, dump)
        elif fn["ret"].kind == "bv" and not fn["ret"].signed:
            show = '%sunsigned long long ap_r = (unsigned long long)%s; %sprintf("%%llu\\n", ap_r);' % (make, pcall, dump)
        else:
            show = '%slong long ap_r = (long long)%s; %sprintf("%%lld\\n", ap_r);' % (make, pcall, dump)
        helper = ("static void *ap_arr(const char *s, int size) {\n"
                  "  long n = strtol(s, 0, 10); const char *p = s; while (*p && *p != ':') ++p; if (*p) ++p;\n"
                  "  char *a = n ? (char *)malloc((size_t)n * size) : (char *)malloc(8) + 8;  /* exactly n elements: one more is an error */\n"
                  "  for (long i = 0; i < n; i++) { long long v = strtoll(p, (char **)&p, 10); if (*p == ',') ++p;\n"
                  "    if (size == 1) ((char *)a)[i] = (char)v; else if (size == 2) ((short *)a)[i] = (short)v; "
                  "else if (size == 4) ((int *)a)[i] = (int)v; else ((long long *)a)[i] = v; }\n"
                  "  return a; }\n") if arrays else ""
        psrc = ("#include <stdio.h>\n#include <stdlib.h>\n#define main anyproof_user_main\n%s\n#undef main\n%s"
                "int main(int argc, char **argv) { (void)argc; %s return 0; }\n" % (real, helper, show))
        self.plain = self.build(
            work, "plain.cpp" if CPLUS[0] else "plain.c", psrc,
            (["clang++", "-std=c++17"] if CPLUS[0] else ["clang"]) + [
                "-w", "-O0", "-fno-sanitize-recover=all",
                "-fsanitize=address,undefined" if arrays else "-fsanitize=undefined"])
        self.arrays = bool(arrays)

    @staticmethod
    def ctype(t):
        return {(8, True): "signed char", (8, False): "unsigned char", (16, True): "short", (16, False): "unsigned short",
                (32, True): "int", (32, False): "unsigned", (64, True): "long long",
                (64, False): "unsigned long long"}[(t.width, t.signed)]

    @staticmethod
    def build(work, name, src, cmd):
        path = os.path.join(work, name)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src)
        out = path + ".bin"
        r = procs.call(cmd + [path, "-o", out], capture_output=True, text=True, timeout=120)
        if r.returncode != 0:
            first = next((x for x in r.stderr.split("\n") if "error" in x), "")
            raise Refused("the file does not compile for tracing: %s" % first.split("error:")[-1].strip()[:140])
        return out

    def run(self, inputs, plain=False):
        argv, sent = [], {}
        for v, (_, t) in zip(inputs, self.fn["params"]):
            if isinstance(v, list):
                # an element the path never read may come back from the solver outside its type
                low, high = -(1 << (t.elem.width - 1)), (1 << (t.elem.width - 1)) - 1
                if not t.elem.signed:
                    low, high = 0, (1 << t.elem.width) - 1
                sent[len(argv)] = [x if low <= x <= high else 0 for x in v]
                argv.append("%d:%s" % (len(v), ",".join(str(x) for x in sent[len(argv)])))
            else:
                argv.append(str(int(v)))
        env = dict(os.environ, AP_CUTS=",".join(str(c) for c in self.cuts if c in self.loops))
        # leaks of the harness itself are not a failure of the function (the sanitizer reports them on Linux)
        env["ASAN_OPTIONS"] = "detect_leaks=0"
        try:
            r = procs.call([self.plain if plain else self.bin] + argv, capture_output=True, text=True,
                               timeout=20, env=env)
        except subprocess.TimeoutExpired:
            if not plain:
                return {"events": [], "outcome": {"long": 1}}
            return {"events": [], "outcome": {"unsupported": "the run did not finish in 20 seconds"}}
        if plain:
            if r.returncode != 0:
                lines_ = [x for x in r.stderr.strip().split("\n") if "ERROR" in x or "runtime error" in x]
                return {"outcome": {"fail": "ub", "detail": (lines_ or r.stderr.strip().split("\n"))[0][-160:]}}
            lines_ = r.stdout.strip().split("\n")
            out = lines_[-1]
            changed = {}
            for row in lines_[:-1]:
                if row.startswith("final "):
                    k, *vals = row.split()[1:]
                    if [int(x) for x in vals] != sent[int(k)]:
                        changed[k] = [int(x) for x in vals]
            return {"outcome": dict({"ret": None if out == "null" else int(out)}, **({"changed": changed} if changed else {}))}
        if r.returncode != 0 or not r.stdout.strip():
            return {"events": [], "outcome": {"unsupported": "the traced run crashed"}}
        got = json.loads(r.stdout.strip().split("\n")[-1])
        # an array counts as changed when it holds other values at the end than it was given
        changed = {k: v["c"] for k, v in (got["outcome"].get("final") or {}).items() if v["c"] != sent[int(k)]}
        if changed:
            got["outcome"]["changed"] = changed
        return got


RUST_OK = {"len", "is_empty", "abs", "min", "max", "wrapping_add", "wrapping_sub", "wrapping_mul", "if", "while", "match", "return",
           "Some", "Ok", "Err"}


def gate_rust(text, name, funcs):
    """Only functions of the file and the few integer methods the tracer defines may be called."""
    todo, seen = [name], set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        src = funcs[f].get("source") or ""
        if "{" not in src:
            raise Refused("the source of %s is not available" % f)
        body = without_comments(src[src.index("{"):])
        # a slice or vector parameter may only be indexed and asked for its length
        arrays = {p for p, t in funcs[f]["params"] if t is not None and t.kind == "ref"}
        for word in ("unsafe", " as ", "static ", "extern", "::", "&", "["):
            if word == "[" and arrays and all(m in arrays for m in re.findall(r"([A-Za-z_]\w*)?\s*\[", body)):
                continue
            if word in body:
                raise Refused("%s uses '%s', which is outside this version" % (f, word.strip()))
        for a in arrays:
            for m in re.finditer(r"\b%s\b(?!\s*\[|\.len\(\)|\.is_empty\(\))" % re.escape(a), body):
                raise Refused("%s uses the slice %s other than by indexing or its length" % (f, a))
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*\(", body):
            if m.group(1) in funcs:
                todo.append(m.group(1))
            elif m.group(1) not in RUST_OK:
                raise Refused("%s calls %s, which is not defined in this file" % (f, m.group(1)))
    return seen


def rust_loops(source, first_line):
    """A Rust function with its loops given a head call: (new source, {line}). `while c {..}` gets
    the call in front of its condition; `for p in a..b {..}` becomes a while loop over a hidden
    position, which is what Rust's own loop does for integers. Every binding declared `mut` that
    the loop mentions must be in scope at the head, since those are all it can change; a loop
    for which that cannot be established is left as it is and is never cut."""
    from . import front_ts
    data = source.encode()
    root = front_ts.parser("rust").parse(data).root_node
    tx = lambda n: data[n.start_byte:n.end_byte].decode()

    def walk(n):
        yield n
        for c in n.children:
            yield from walk(c)

    target = next((n for n in root.children if n.type == "function_item"), None)
    if target is None:
        return source, set()

    def bound(pattern, mut=False):
        """[(name, mutable)] for the identifiers a pattern binds."""
        if pattern is None:
            return []
        if pattern.type == "identifier":
            return [(tx(pattern), mut)]
        if pattern.type == "mut_pattern":
            return [(tx(c), True) for c in pattern.children if c.type == "identifier"]
        out = []
        for c in pattern.children:
            out += bound(c, False) if c.type in ("identifier", "mut_pattern", "tuple_pattern") else []
        return out

    def is_mut(node):
        return any(c.type == "mutable_specifier" for c in node.children)

    params = []
    for n in target.child_by_field_name("parameters").children:
        if n.type == "parameter":
            params += [(v, m, "given") for v, m in bound(n.child_by_field_name("pattern"), is_mut(n))]
    all_mut = {tx(n.parent.child_by_field_name("pattern")) for n in walk(target)
               if n.type == "mutable_specifier" and n.parent.type in ("parameter", "let_declaration")
               and n.parent.child_by_field_name("pattern") is not None
               and n.parent.child_by_field_name("pattern").type == "identifier"}
    all_mut |= {tx(c) for n in walk(target) if n.type == "mut_pattern" for c in n.children if c.type == "identifier"}
    edits, lines = [], set()
    loops = [n for n in walk(target) if n.type in ("while_expression", "for_expression", "loop_expression")]
    for loop in loops:
        line = first_line + loop.start_point[0]
        if loop.type == "loop_expression" or sum(1 for l in loops if l.start_point[0] == loop.start_point[0]) > 1:
            continue
        if any(c.type in ("loop_label", "label") for c in loop.children):
            continue
        scope, node, depth, depths = list(params), loop, 0, {}
        while node is not target and node.parent is not None:
            parent = node.parent
            if parent.type == "block":
                for c in parent.children:
                    if c.start_byte >= node.start_byte:
                        break
                    if c.type == "let_declaration":
                        pat = c.child_by_field_name("pattern")
                        if any(x.type not in RUST_NAMED for x in walk(pat)):
                            scope = None        # a pattern whose names are not listed here
                            break
                        # where `mut` goes, so that the head can replace the value: None when it cannot be put there
                        at = pat.start_byte if pat is not None and pat.type == "identifier" else None
                        here = [(v, m, at) for v, m in bound(pat, is_mut(c))]
                        if any(depths.get(v, depth) != depth for v, _, _ in here):
                            scope = None        # a name of an outer block that is hidden here and comes back later
                            break
                        depths.update({v: depth for v, _, _ in here})
                        scope += here
                if scope is None:
                    break
                depth += 1
            elif parent is target or parent == target:
                break
            elif parent.type not in RUST_AROUND or parent.type == "if_expression" and any(
                    x.type in ("let_condition", "let_chain") for x in walk(parent.child_by_field_name("condition"))):
                # An operand, an argument, a `let` value, a match arm: something is half evaluated at the head. A `for`
                # that is not rewritten holds a position the head cannot report.
                scope = None
                break
            node = parent
        if scope is None:
            continue
        names = {}
        for v, m, at in scope:
            names[v] = (m, at)      # a later binding of the same name is the one in scope
        names.pop("_", None)
        # A local that is never assigned again still has a value that depends on the path to the loop, so it is
        # an unknown at the head like the others; only a parameter keeps its value.
        if any(not m and at is None for m, at in names.values()):
            continue
        thaw = [at for m, at in names.values() if not m and at != "given"]
        names = {v: m or at != "given" for v, (m, at) in names.items()}
        used = {tx(n) for n in walk(loop) if n.type == "identifier"}
        if (used & all_mut) - {v for v, m in names.items() if m}:
            # the loop mentions a mutable binding that the head cannot report; unless it is
            # declared inside the loop itself, the loop is not cut
            inner = set()
            for n in walk(loop):
                if n.type == "let_declaration":
                    inner |= {v for v, _ in bound(n.child_by_field_name("pattern"), is_mut(n))}
            if (used & all_mut) - {v for v, m in names.items() if m} - inner:
                continue
        body = loop.child_by_field_name("body")
        fixed = [v for v, m in names.items() if not m]
        moved = [v for v, m in names.items() if m]
        if loop.type == "while_expression":
            cond = loop.child_by_field_name("condition")
            if cond is None or cond.type in ("let_condition", "let_chain"):
                continue
            call = 'ap::cut("L%d", &[%s], &mut [%s]); ' % (
                line, ", ".join('("%s", &%s)' % (v, v) for v in fixed),
                ", ".join('("%s", &mut %s)' % (v, v) for v in moved))
            edits.append((cond.start_byte, cond.start_byte, "{ " + call))
            edits.append((cond.end_byte, cond.end_byte, " }"))
        else:
            value, pat = loop.child_by_field_name("value"), loop.child_by_field_name("pattern")
            if value is None or value.type != "range_expression" or pat is None or (
                    pat.type != "identifier" and tx(pat) != "_"):
                continue
            parts = [c for c in value.children]
            if len(parts) != 3 or tx(parts[1]) != "..":
                continue
            lo_, hi_ = parts[0], parts[2]
            i, n = "_ap_i%d" % line, "_ap_n%d" % line
            ty = ": ap::IDefault" if lo_.type == "integer_literal" and hi_.type == "integer_literal" else ""
            call = 'ap::cut("L%d", &[%s], &mut [%s]); ' % (
                line, ", ".join('("%s", &%s)' % (v, v) for v in fixed),
                ", ".join('("%s", &mut %s)' % (v, v) for v in moved + [n, i]))
            head = "{ let mut %s%s = %s; let mut %s%s = %s; if %s > %s { %s = %s; } while { %s%s < %s } { let %s = %s; %s += ap::one(); " % (
                n, ty, tx(hi_), i, ty, tx(lo_), i, n, i, n, call, i, n, tx(pat), i, i)
            edits.append((loop.start_byte, body.start_byte + 1, head))
            edits.append((body.end_byte, body.end_byte, " }"))
        lines.add(line)
        edits += [(at, at, "mut ") for at in thaw]
    for start, end, new in sorted(set(edits), reverse=True):
        data = data[:start] + new.encode() + data[end:]
    return data.decode(), lines


class RustTracer:
    trust = ("the Rust tracer's table of operator meanings for fixed-width integers with overflow checks on "
             "(ap/engine/sym/anyproof_sym.rs), and compiling the function with those types and its integer "
             "literals substituted")

    def __init__(self, text, fn, work):
        if not shutil.which("rustc"):
            raise Refused("rustc is not installed")
        funcs = {f["name"]: f for f in api.parse_source(text, "rust")}
        used = gate_rust(text, fn["name"], funcs)
        why = names_check.rust(text) or names_check.rust_function(text, used)
        if why:
            raise Refused(why)
        for name, t in fn["params"] + [("the result", fn["ret"])]:
            if name == "the result" and t.kind in ("void", "bool"):
                continue
            if name != "the result" and t.kind == "ref" and getattr(t.elem, "kind", None) == "bv":
                continue
            if t.kind != "bv":
                raise Refused("%s has a type outside this version (fixed-width integers)" % name)
        self.fn = fn
        original = "\n".join(funcs[f]["source"] for f in sorted(used))
        self.cuts, self.loops = [], set()

        def substituted(code):
            code = re.sub(r"(?<![\w.])(\d[\d_]*)(?![\w.])", r"lit(\1)", code)
            code = re.sub(r"\b([iu])(8|16|32|64|size)\b",
                          lambda m: "ap::Int<%s, %s>" % ("64" if m.group(2) == "size" else m.group(2),
                                                         "true" if m.group(1) == "i" else "false"), code)
            # a shared slice or vector of integers is the tracer's array
            return re.sub(r"&\s*(?:\[\s*(ap::Int<[^>]*>)\s*\]|Vec\s*<\s*(ap::Int<[^>]*>)\s*>)",
                          lambda m: "&ap::Arr" + (m.group(1) or m.group(2))[7:], code)
        try:
            if reaches_itself(text, fn["name"], "rust"):
                raise Refused("the function can call itself")
            mine, self.loops = rust_loops(fn["source"], fn["line"])
        except Exception:
            mine, self.loops = fn["source"], set()
        traced = substituted("\n".join(mine if f == fn["name"] else funcs[f]["source"] for f in sorted(used)))
        with open(os.path.join(HERE, "anyproof_sym.rs"), encoding="utf-8") as fh:
            runtime = fh.read()
        args = ", ".join(
            "&ap::input_arr::<%d, %s>(%d, &a[%d])" % (t.elem.width, "true" if t.elem.signed else "false", k, k + 1)
            if t.kind == "ref" else
            "ap::input::<%d, %s>(%d, &a[%d])" % (t.width, "true" if t.signed else "false", k, k + 1)
            for k, (_, t) in enumerate(fn["params"]))
        src = ("#![allow(warnings)]\n%s\n%s\nfn main() { ap::install(); let a: Vec<String> = std::env::args().collect(); "
               "ap::Out::done(%s(%s)); }\n" % (runtime, traced, fn["name"], args))
        try:
            self.bin = self.build(work, "traced.rs", src)
        except Refused:
            if not self.loops:
                raise
            # The head calls are what does not compile: trace without them, so no loop is cut.
            self.loops = set()
            self.bin = self.build(work, "traced.rs", src.replace(traced, substituted(original)))
        pargs = ", ".join(
            "&a[%d].splitn(2, ':').nth(1).unwrap().split(',').filter(|s| !s.is_empty())"
            ".map(|s| s.parse::<%s>().unwrap()).collect::<Vec<%s>>()" % (k + 1, self.rtype(t.elem), self.rtype(t.elem))
            if t.kind == "ref" else "a[%d].parse::<%s>().unwrap() as _" % (k + 1, self.rtype(t))
            for k, (_, t) in enumerate(fn["params"]))
        show = ("%s(%s); println!(\"null\");" if fn["ret"].kind == "void" else "println!(\"{}\", %s(%s) as i128);") % (
            fn["name"], pargs)
        psrc = ("#![allow(warnings)]\n%s\nfn main() { let a: Vec<String> = std::env::args().collect(); %s }\n"
                % (original, show))
        self.plain = self.build(work, "plain.rs", psrc)

    @staticmethod
    def rtype(t):
        return "%s%d" % ("i" if t.signed else "u", t.width)

    @staticmethod
    def build(work, name, src):
        path = os.path.join(work, name)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src)
        out = path + ".bin"
        r = procs.call(["rustc", "--edition", "2021", "-C", "debuginfo=0", "-C", "overflow-checks=on", "-o", out,
                            path], capture_output=True, text=True, timeout=180)
        if r.returncode != 0:
            first = next((x for x in r.stderr.split("\n") if x.startswith("error")), "")
            raise Refused("the function does not compile for tracing: %s" % first[:150])
        return out

    def run(self, inputs, plain=False):
        argv = []
        for v, (_, t) in zip(inputs, self.fn["params"]):
            if isinstance(v, list):
                # an element the path never read may come back from the solver outside its type
                low, high = (-(1 << (t.elem.width - 1)), (1 << (t.elem.width - 1)) - 1) if t.elem.signed else (
                    0, (1 << t.elem.width) - 1)
                argv.append("%d:%s" % (len(v), ",".join(str(x if low <= x <= high else 0) for x in v)))
            else:
                argv.append(str(int(v)))
        env = dict(os.environ, AP_CUTS=",".join(str(c) for c in self.cuts if c in self.loops))
        try:
            r = procs.call([self.plain if plain else self.bin] + argv, capture_output=True, text=True,
                               timeout=20, env=env)
        except subprocess.TimeoutExpired:
            if not plain:
                return {"events": [], "outcome": {"long": 1}}
            return {"events": [], "outcome": {"unsupported": "the run did not finish in 20 seconds"}}
        if plain:
            if r.returncode != 0:
                return {"outcome": {"fail": "panic", "detail": r.stderr.strip().split("\n")[0][-160:]}}
            out = r.stdout.strip().split("\n")[-1]
            return {"outcome": {"ret": None if out == "null" else int(out)}}
        if r.returncode != 0 or not r.stdout.strip():
            return {"events": [], "outcome": {"unsupported": "the traced run crashed"}}
        return json.loads(r.stdout.strip().split("\n")[-1])


JAVA_ARITH = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}
JAVA_CMP = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge", "==": "eq", "!=": "ne"}
JAVA_TYPES = {"int": 32, "long": 64, "boolean": "bool", "int[]": "arr32", "long[]": "arr64"}


def java_array(k):
    """Whether a Java kind is an array of int or long (read only in this version)."""
    return isinstance(k, str) and k.startswith("arr")


class JavaRewriter:
    """Rewrites one static method over int, long and boolean into calls on AP.V values. Any
    construct not listed here is refused, so nothing is traced with a meaning it was not given."""

    def __init__(self, methods):
        self.methods, self.vars, self.called = methods, {}, set()
        self.scopes, self.assigned, self.loops, self.cut = [], set(), set(), False
        self.headed = set()         # every line that had a head, never reduced

    def head(self, n):
        """The head call for a loop, or '' when the loop cannot be cut: every local in scope must
        have had a value since its declaration, and a boolean one must never be assigned, since
        a boolean is not traced and cannot be replaced by an unknown."""
        if not self.cut:
            return ""
        names = [v for scope in self.scopes for v in scope]
        line = n.start_point[0] + 1
        if line in self.headed or any(not ready for scope in self.scopes for ready in scope.values()):
            self.loops.discard(line)    # a second head on the line: neither is cut (the first head call then does nothing)
            self.headed.add(line)
            return ""
        self.headed.add(line)
        parts = ["AP.cutBegin(%d)" % line]
        for v in names:
            given = v in self.scopes[0]         # a parameter; any other local depends on the path to the loop
            if java_array(self.vars[v]):
                continue                    # never assigned and never changed: the same array throughout
            if self.vars[v] == "bool":
                if v in self.assigned or not given:
                    return ""
                parts.append('AP.seenBool("%s", %s)' % (v, v))
            elif v in self.assigned or not given:
                parts.append('AP.yes(%s = AP.seen("%s", %s, true))' % (v, v, v))
            else:
                parts.append('AP.yes(AP.seen("%s", %s, false))' % (v, v))
        self.loops.add(line)
        return " & ".join(parts + ["AP.cutEnd()"]) + " && "

    def kind(self, node):
        t = re.sub(r"\s+", "", node.text.decode())
        if t not in JAVA_TYPES:
            raise Refused("the type %s" % t)
        return JAVA_TYPES[t]

    def f(self, node, name):
        return node.child_by_field_name(name)

    def held(self, ty, text, target):
        if java_array(ty) or java_array(target):
            if ty != target:
                raise Refused("an array used as a number or the reverse")
            return text
        if (ty == "bool") != (target == "bool"):
            raise Refused("a boolean used as a number or the reverse")
        return text if ty == "bool" else "AP.as(%d, %s)" % (target, text)

    def method(self, node):
        self.vars = {}
        params = []
        self.scopes, self.assigned = [{}], set()
        todo = [node]
        while todo:
            x = todo.pop()
            todo += x.children
            if x.type == "assignment_expression":
                self.assigned.add(x.child_by_field_name("left").text.decode())
            elif x.type == "update_expression" and x.named_children:
                self.assigned.add(x.named_children[0].text.decode())
        for p in self.f(node, "parameters").named_children:
            if p.type != "formal_parameter":
                raise Refused("a parameter form outside this version")
            k = self.kind(self.f(p, "type"))
            self.vars[self.f(p, "name").text.decode()] = k
            self.scopes[0][self.f(p, "name").text.decode()] = True
            params.append("%s %s" % ("boolean" if k == "bool" else "AP.A" if java_array(k) else "AP.V",
                                     self.f(p, "name").text.decode()))
        rt = self.f(node, "type").text.decode()
        self.ret = None if rt == "void" else self.kind(self.f(node, "type"))
        if java_array(self.ret):
            raise Refused("a method that returns an array")
        for name, k in self.vars.items():
            if java_array(k) and any(a == name or a.startswith(name + "[") for a in self.assigned):
                raise Refused("the array %s is assigned or changed; arrays are read only in this version" % name)
        head = "static %s %s(%s) " % ("void" if self.ret is None else "boolean" if self.ret == "bool" else "AP.V",
                                       self.f(node, "name").text.decode(), ", ".join(params))
        return head + self.stmt(self.f(node, "body"))

    def stmt(self, n):
        t = n.type
        if t == "block":
            self.scopes.append({})
            try:
                return "{ " + " ".join(self.stmt(c) for c in n.named_children) + " }"
            finally:
                self.scopes.pop()
        if t == "local_variable_declaration":
            k, out = self.kind(self.f(n, "type")), []
            for d in n.named_children:
                if d.type != "variable_declarator":
                    continue
                name, val = self.f(d, "name").text.decode(), self.f(d, "value")
                if self.vars.get(name, k) != k or self.f(d, "dimensions") is not None:
                    raise Refused("the local %s declared twice with different types, or an array" % name)
                self.vars[name] = k
                self.scopes[-1][name] = val is not None
                decl = ("boolean " if k == "bool" else "AP.V ") + name
                out.append(decl + ";" if val is None else "%s = %s;" % (decl, self.held(*self.expr(val)[::-1], k)))
            return " ".join(out)
        if t == "expression_statement":
            return self.effect(n.named_children[0]) + ";"
        if t == "if_statement":
            alt = self.f(n, "alternative")
            return "if (%s) %s%s" % (self.cond(self.f(n, "condition")), self.stmt(self.f(n, "consequence")),
                                     " else " + self.stmt(alt) if alt is not None else "")
        if t == "while_statement":
            head = self.head(n)
            return "while (%s(%s)) %s" % (head, self.cond(self.f(n, "condition")), self.stmt(self.f(n, "body")))
        if t == "for_statement":
            init = [c for c in n.children_by_field_name("init")]
            upd = [c for c in n.children_by_field_name("update")]
            self.scopes.append({})
            try:
                first = (self.stmt(init[0]) if init and init[0].type == "local_variable_declaration"
                         else ", ".join(self.effect(c) for c in init) + ";")
                c = self.f(n, "condition")
                head = self.head(n) if c is not None else ""
                return "for (%s %s; %s) %s" % (first, "" if c is None else "%s(%s)" % (head, self.cond(c)),
                                               ", ".join(self.effect(u) for u in upd), self.stmt(self.f(n, "body")))
            finally:
                self.scopes.pop()
        if t == "return_statement":
            if not n.named_children:
                return "return;"
            text, ty = self.expr(n.named_children[0])
            return "return %s;" % self.held(ty, text, self.ret)
        if t == "throw_statement" and re.fullmatch(r'throw\s+new\s+\w+\s*\(\s*("[^"]*")?\s*\)\s*;', n.text.decode()):
            return n.text.decode()
        if t in ("line_comment", "block_comment"):
            return ""
        raise Refused("the statement form %s" % t)

    def cond(self, n):
        text, ty = self.expr(n)
        if ty != "bool":
            raise Refused("a condition that is not a boolean")
        return text

    def effect(self, n):
        if n.type == "assignment_expression":
            left, opr = self.f(n, "left"), self.f(n, "operator").text.decode()
            name = left.text.decode()
            if left.type != "identifier" or name not in self.vars:
                raise Refused("an assignment to something that is not a local")
            k = self.vars[name]
            if java_array(k):
                raise Refused("an assignment to an array variable")
            text, ty = self.expr(self.f(n, "right"))
            if opr == "=":
                return "%s = %s" % (name, self.held(ty, text, k))
            if k == "bool" or ty == "bool" or opr[:-1] not in JAVA_ARITH:
                raise Refused("the assignment operator %s" % opr)
            return "%s = AP.cast(%d, AP.%s(%s, %s))" % (name, k, JAVA_ARITH[opr[:-1]], name, text)
        if n.type == "update_expression":
            name = n.named_children[0].text.decode()
            if self.vars.get(name) not in (32, 64):
                raise Refused("++ or -- on something that is not an int or long local")
            fn = "add" if "++" in n.text.decode() else "sub"
            return "%s = AP.cast(%d, AP.%s(%s, AP.lit(32, 1)))" % (name, self.vars[name], fn, name)
        if n.type == "method_invocation":
            return self.expr(n)[0]
        raise Refused("the expression statement %s" % n.type)

    def expr(self, n):
        t = n.type
        if t == "parenthesized_expression":
            text, ty = self.expr(n.named_children[0])
            return "(%s)" % text, ty
        if t == "identifier":
            name = n.text.decode()
            if name not in self.vars:
                raise Refused("the name %s, which is not a parameter or local" % name)
            return name, self.vars[name]
        if t == "decimal_integer_literal":
            text = n.text.decode().replace("_", "")
            return ("AP.lit(64, %s)" % text, 64) if text[-1] in "lL" else ("AP.lit(32, %s)" % text, 32)
        if t in ("true", "false"):
            return t, "bool"
        if t == "unary_expression":
            opr = self.f(n, "operator").text.decode()
            text, ty = self.expr(self.f(n, "operand"))
            if opr == "!" and ty == "bool":
                return "(!%s)" % text, "bool"
            if opr in "+-" and ty != "bool":
                return (text if opr == "+" else "AP.neg(%s)" % text), ty
            raise Refused("the operator %s" % opr)
        if t == "binary_expression":
            opr = self.f(n, "operator").text.decode()
            (a, ta), (b, tb) = self.expr(self.f(n, "left")), self.expr(self.f(n, "right"))
            if opr in ("&&", "||") and ta == tb == "bool":
                return "(%s %s %s)" % (a, opr, b), "bool"
            if opr in ("==", "!=") and ta == tb == "bool":
                return "(%s %s %s)" % (a, opr, b), "bool"
            if ta == "bool" or tb == "bool":
                raise Refused("the operator %s on a boolean" % opr)
            if java_array(ta) or java_array(tb):
                raise Refused("the operator %s on an array" % opr)
            if opr in JAVA_ARITH:
                return "AP.%s(%s, %s)" % (JAVA_ARITH[opr], a, b), max(ta, tb)
            if opr in JAVA_CMP:
                return "AP.%s(%s, %s)" % (JAVA_CMP[opr], a, b), "bool"
            raise Refused("the operator %s" % opr)
        if t == "ternary_expression":
            c = self.cond(self.f(n, "condition"))
            (a, ta), (b, tb) = self.expr(self.f(n, "consequence")), self.expr(self.f(n, "alternative"))
            if ta == tb == "bool":
                return "(%s ? %s : %s)" % (c, a, b), "bool"
            if ta == "bool" or tb == "bool" or java_array(ta) or java_array(tb):
                raise Refused("a conditional mixing a boolean, an array or a number")
            w = max(ta, tb)
            return "(%s ? AP.as(%d, %s) : AP.as(%d, %s))" % (c, w, a, w, b), w
        if t == "cast_expression":
            k = self.kind(self.f(n, "type"))
            text, ty = self.expr(self.f(n, "value"))
            if k == "bool" or ty == "bool" or java_array(k) or java_array(ty):
                raise Refused("a cast involving a boolean or an array")
            return "AP.cast(%d, %s)" % (k, text), k
        if t == "array_access":
            (a, ta), (i, ti) = self.expr(self.f(n, "array")), self.expr(self.f(n, "index"))
            if not java_array(ta) or ti != 32:
                raise Refused("an index that is not an int, or indexing something that is not an array")
            return "AP.get(%s, %s)" % (a, i), int(ta[3:])
        if t == "field_access":
            a, ta = self.expr(self.f(n, "object"))
            if not java_array(ta) or self.f(n, "field").text.decode() != "length":
                raise Refused("the field access %s" % n.text.decode()[:30])
            return "AP.length(%s)" % a, 32
        if t == "method_invocation":
            name = self.f(n, "name").text.decode()
            if self.f(n, "object") is not None or name not in self.methods:
                raise Refused("a call to %s, which is not a static method of this class" % n.text.decode()[:30])
            kinds, ret = self.methods[name]
            args = self.f(n, "arguments").named_children
            if len(args) != len(kinds) or ret is None:
                raise Refused("a call to %s with other arguments, or without a result" % name)
            self.called.add(name)
            parts = [self.held(*self.expr(a)[::-1], k) for a, k in zip(args, kinds)]
            return "%s(%s)" % (name, ", ".join(parts)), ret
        raise Refused("the expression form %s" % t)


class JavaTracer:
    trust = ("the Java tracer's table of operator meanings for int and long (ap/engine/sym/AP.java) and the "
             "rewriting of the method's expressions into calls on it (JavaRewriter in ap/engine/universal.py)")

    def __init__(self, text, fn, work):
        if not (shutil.which("javac") and shutil.which("java")):
            raise Refused("a JDK is not installed")
        from . import front_ts
        tree = front_ts.parser("java").parse(text.encode())
        nodes, stack = {}, [tree.root_node]
        classes = [c for c in tree.root_node.named_children if c.type == "class_declaration"]
        if len(classes) != 1:
            raise Refused("the file does not hold exactly one top-level class")
        cls = classes[0].child_by_field_name("name").text.decode()
        for m in classes[0].child_by_field_name("body").named_children:
            if m.type == "method_declaration":
                name = m.child_by_field_name("name").text.decode()
                nodes[name] = None if name in nodes else m       # an overloaded name cannot be picked
        target = nodes.get(fn["name"])
        if target is None:
            raise Refused("the method is overloaded or not directly in the top-level class")
        sigs = {}
        for name, m in nodes.items():
            mods = " ".join(c.text.decode() for c in m.children if c.type == "modifiers") if m is not None else ""
            if m is None or "static" not in mods.split() or "private" in mods.split():
                continue
            try:
                rw = JavaRewriter({})
                kinds = [rw.kind(p.child_by_field_name("type")) for p in m.child_by_field_name("parameters").named_children]
                rt = m.child_by_field_name("type").text.decode()
                sigs[name] = (kinds, None if rt == "void" else rw.kind(m.child_by_field_name("type")))
            except (Refused, AttributeError):
                pass
        if fn["name"] not in sigs or "bool" in sigs[fn["name"]][0]:
            raise Refused("the method is not a static, non-private method over int and long parameters")
        rw, done, todo, bodies = JavaRewriter(sigs), set(), [fn["name"]], []
        while todo:
            name = todo.pop()
            if name in done:
                continue
            done.add(name)
            rw.cut = name == fn["name"] and not reaches_itself(text, name, "java")    # only the method under check has its loops cut
            bodies.append(rw.method(nodes[name]))
            if name == fn["name"]:
                self.loops = set(rw.loops)
            todo += sorted(rw.called)
        kinds, ret = sigs[fn["name"]]
        args = ", ".join(("AP.inputArr(%d, %s, a[%d])" % (k, w[3:], k)) if java_array(w) else
                         ("AP.input(%d, %d, a[%d])" % (k, w, k)) for k, w in enumerate(kinds))
        if any(java_array(w) for w in kinds):
            self.trust = self.trust + "; array arguments are not null"
        call = "%s(%s)" % (fn["name"], args)
        end = "%s; AP.finish(\"{\\\"ret\\\":null}\");" % call if ret is None else "AP.ret(%s);" % call
        unit = ("final class APUnit {\n%s\npublic static void main(String[] a) { try { %s } catch (Throwable t) { "
                "AP.finish(\"{\\\"fail\\\":\\\"\" + t.getClass().getSimpleName() + \"\\\",\\\"line\\\":0}\"); } }\n}\n"
                % ("\n".join(bodies), end))
        pargs = ", ".join("%s(a[%d])" % ({32: "Integer.parseInt", 64: "Long.parseLong", "arr32": "AP.ints",
                                           "arr64": "AP.longs"}[w], k) for k, w in enumerate(kinds))
        self.kinds = kinds
        pcall = "%s.%s(%s)" % (cls, fn["name"], pargs)
        plain = ("final class APPlain { public static void main(String[] a) { %s } }\n"
                 % ("%s; System.out.println(\"null\");" % pcall if ret is None else "System.out.println(%s);" % pcall))
        top = re.search(r"\bpublic\s+(?:final\s+|abstract\s+)*class\s+(\w+)", text)
        files = {"APUnit.java": unit, "APPlain.java": plain,
                 ((top.group(1) if top else "Unit") + ".java"): re.sub(r"(?m)^\s*package\s+[\w.]+\s*;", "", text)}
        with open(os.path.join(HERE, "AP.java"), encoding="utf-8") as fh:
            files["AP.java"] = fh.read()
        for name, body in files.items():
            with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                fh.write(body)
        r = procs.call(["javac", "-nowarn", "-proc:none", "-d", work] + [os.path.join(work, n) for n in files],
                           capture_output=True, text=True, timeout=180)
        if r.returncode != 0:
            first = next((x for x in r.stderr.split("\n") if "error:" in x), "")
            raise Refused("the method does not compile for tracing: %s" % first.split("error:")[-1].strip()[:140])
        self.work = work

    def run(self, inputs, plain=False):
        cmd = ["java", "-XX:TieredStopAtLevel=1", "-Xss4m", "-cp", self.work, "APPlain" if plain else "APUnit"]
        env = dict(os.environ, AP_CUTS=",".join(str(c) for c in getattr(self, "cuts", []) if c in self.loops))
        try:
            argv = []
            for v, w in zip(inputs, self.kinds):
                if isinstance(v, list):
                    # an element the path never read may come back from the solver outside its type
                    half = 1 << (int(w[3:]) - 1)
                    argv.append("%d:%s" % (len(v), ",".join(str(x if -half <= x < half else 0) for x in v)))
                else:
                    argv.append(str(int(v)))
            r = procs.call(cmd + argv, capture_output=True, text=True, timeout=30, env=env)
        except subprocess.TimeoutExpired:
            if not plain:
                return {"events": [], "outcome": {"long": 1}}
            return {"events": [], "outcome": {"unsupported": "the run did not finish in 30 seconds"}}
        if plain:
            if r.returncode != 0:
                return {"outcome": {"fail": "exception", "detail": r.stderr.strip().split("\n")[0][-160:]}}
            out = r.stdout.strip().split("\n")[-1]
            return {"outcome": {"ret": None if out == "null" else {"true": 1, "false": 0}.get(out, None) if out in ("true", "false") else int(out)}}
        if r.returncode != 0 or not r.stdout.strip():
            return {"events": [], "outcome": {"unsupported": "the traced run crashed"}}
        return json.loads(r.stdout.strip().split("\n")[-1])


TRACERS = {"python": PythonTracer, "c": CTracer, "rust": RustTracer, "java": JavaTracer}


# ---------------------------------------------------------------- the check

def concrete(outcome, named=False):
    """The plain value of an outcome, for comparing a traced and an untraced run."""
    if "fail" in outcome:       # which error: a contract may allow one and not the other
        return ("fail", outcome["fail"] if named else None)
    if "skip" in outcome:
        return ("skip",)
    def norm(v):
        if v is None or isinstance(v, str):
            return v
        if isinstance(v, float):
            return "float " + repr(v)
        if isinstance(v, list):
            return tuple(norm(x) for x in v)
        if isinstance(v, dict):
            return tuple((k, norm(x)) for k, x in sorted(v.items()))
        return int(v)
    return ("ret", norm(outcome.get("value", outcome.get("ret"))), norm(outcome.get("changed") or {}))


def loop_invariants(text, fn, lang):
    """{line of a while loop: [invariant texts]} from `# invariant:` comments directly above it
    (`// invariant:` in C)."""
    if lang not in ("python", "c", "rust", "java"):
        return {}
    mark = r"\s*#\s*invariant\s*:" if lang == "python" else r"\s*//\s*invariant\s*:"
    lines, out = text.split("\n"), {}
    # an assertion at a cut point between statements
    point = r"\s*//\s*assert\s*:" if lang == "c" else r"\s*#\s*assert\s*:" if lang == "python" else None
    for n in range(fn["line"] - (0 if lang == "python" else 1), min(fn.get("end_line", len(lines)), len(lines))):
        if point and n > 0 and re.match(point, lines[n - 1]) and not re.match(point, lines[n]):
            k, found = n - 1, []
            while k >= 0 and re.match(point, lines[k]):
                found.insert(0, lines[k].split(":", 1)[1].strip())
                k -= 1
            out[n + 1] = found
            continue
        if re.match(r"\s*(while|for)\b", lines[n]):
            k, found = n - 1, []
            while k >= 0 and re.match(mark, lines[k]):
                found.insert(0, lines[k].split(":", 1)[1].strip())
                k -= 1
            if found:
                out[n + 1] = found
    return out


TYS = {"int": ir.Ty("int"), "bool": ir.Ty("bool"), "str": ir.STR}


def annotated(tree, name, param):
    n, _ = find_def(tree, name)
    return n is not None and any(a.arg == param and a.annotation is not None for a in n.args.posonlyargs + n.args.args)


def walkable(node):
    """The for loops the Python tracer rewrites into a loop with a head (the same test as there)."""
    it = node.iter
    if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range":
        return len(it.args) in (1, 2) and not it.keywords and not any(isinstance(a, ast.Starred) for a in it.args)
    return isinstance(it, (ast.Name, ast.Attribute, ast.Subscript))


def literal_constants(tree):
    """{name: value} for module-level names assigned exactly once, to a literal int, float, str or
    bool, and never declared global in a function."""
    counts, values = {}, {}
    for n in tree.body:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
            continue
        for x in ast.walk(n):
            if isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del)):
                counts[x.id] = counts.get(x.id, 0) + 1
        target = (n.targets[0] if isinstance(n, ast.Assign) and len(n.targets) == 1 else
                  n.target if isinstance(n, ast.AnnAssign) and n.value is not None else None)
        if isinstance(target, ast.Name):
            try:
                v = ast.literal_eval(n.value)
            except (ValueError, SyntaxError, TypeError, MemoryError, RecursionError):
                continue
            if type(v) in (int, float, str, bool):
                values[target.id] = v
    declared = {name for x in ast.walk(tree) if isinstance(x, ast.Global) for name in x.names}
    return {k: v for k, v in values.items() if counts.get(k) == 1 and k not in declared}


def ordered_consequences(text):
    """What follows, by induction on the distance between two positions, from a clause that
    orders each element of a list against the next one: the same order between any two
    positions. `all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))` gives
    `all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i + 1, len(xs)))`, and likewise
    for <, >= and >, which are transitive. The solver cannot do the induction, so the
    consequence is stated beside the clause wherever the clause is an assumption. Only this
    exact shape is recognised; anything else yields nothing."""
    try:
        tree = ast.parse(text.strip(), mode="eval").body
    except SyntaxError:
        return []
    out = []
    for n in (tree.values if isinstance(tree, ast.BoolOp) and isinstance(tree.op, ast.And) else [tree]):
        try:
            assert isinstance(n, ast.Call) and n.func.id == "all" and len(n.args) == 1 and not n.keywords
            g, = n.args[0].generators
            c = n.args[0].elt
            i = g.target.id
            assert not g.ifs and not g.is_async and isinstance(c, ast.Compare) and len(c.ops) == 1
            op = {ast.LtE: "<=", ast.Lt: "<", ast.GtE: ">=", ast.Gt: ">"}[type(c.ops[0])]
            xs = c.left.value.id
            assert xs != i
            assert ast.dump(c.left) == ast.dump(ast.parse("%s[%s]" % (xs, i), mode="eval").body)
            assert ast.dump(c.comparators[0]) == ast.dump(ast.parse("%s[%s + 1]" % (xs, i), mode="eval").body)
            assert ast.dump(g.iter) == ast.dump(ast.parse("range(len(%s) - 1)" % xs, mode="eval").body)
        except (AssertionError, AttributeError, KeyError, ValueError):
            continue
        j = i + "_later"
        out.append("all(%s[%s] %s %s[%s] for %s in range(len(%s)) for %s in range(%s + 1, len(%s)))"
                   % (xs, i, op, xs, j, i, xs, j, i, xs))
    return out


def simple_clause(text, params):
    """A clause the tracer can also evaluate on concrete arguments: names of the parameters,
    constants, arithmetic, comparisons, and/or/not and len, abs, min, max, implies."""
    try:
        node = ast.parse(text, mode="eval")
    except SyntaxError:
        return False
    bound = {g.target.id for n in ast.walk(node) if isinstance(n, ast.GeneratorExp)
             for g in n.generators if isinstance(g.target, ast.Name)}
    for n in ast.walk(node):
        if isinstance(n, ast.Name):
            if n.id not in params and n.id not in bound and n.id not in (
                    "len", "abs", "min", "max", "implies", "all", "any", "range", "ord", "sum", "tdiv", "rem"):
                return False
        elif isinstance(n, ast.Call):
            if not isinstance(n.func, ast.Name) or n.keywords:
                return False
        elif isinstance(n, ast.comprehension):
            if n.is_async or not isinstance(n.target, ast.Name):
                return False
        elif not isinstance(n, (ast.Expression, ast.Constant, ast.BoolOp, ast.UnaryOp, ast.BinOp, ast.Compare,
                                ast.boolop, ast.unaryop, ast.operator, ast.cmpop, ast.Load, ast.Store,
                                ast.GeneratorExp, ast.Subscript)):
            return False
    return True


def returns_new_list(tree, node, visiting=()):
    """Whether every return of the function gives a list made inside it: a display, a
    comprehension, a concatenation, a slice, list(...) or sorted(...), the result of a function
    of the file for which the same holds, or a local name that is only ever assigned such
    expressions."""
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if node.name in visiting:
        return False
    taken = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    taken |= {t.id for n in tree.body if isinstance(n, ast.Assign) for t in n.targets if isinstance(t, ast.Name)}
    if taken & {"list", "sorted"}:
        return False
    a = node.args
    params = {x.arg for x in a.posonlyargs + a.args}

    def new(e):
        return (isinstance(e, (ast.List, ast.ListComp))
                or (isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Mult)))
                or (isinstance(e, ast.Subscript) and isinstance(e.slice, ast.Slice))
                or (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in ("list", "sorted"))
                or (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in defs
                    and e.func.id not in rebound
                    and returns_new_list(tree, defs[e.func.id], visiting + (node.name,))))

    # a function name that the function rebinds, or takes as a parameter, is not that function
    rebound = params | {x.id for x in ast.walk(node) if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)}
    bound = {}      # local name -> whether every binding of it is a new list
    for n in ast.walk(node):
        if n is not node and isinstance(n, (ast.FunctionDef, ast.Lambda, ast.AsyncFunctionDef, ast.Global, ast.Nonlocal)):
            return False
        targets = []
        if isinstance(n, ast.Assign):
            targets = [(t, n.value) for t in n.targets]
        elif isinstance(n, ast.AnnAssign):
            targets = [(n.target, n.value)]
        elif isinstance(n, ast.NamedExpr):
            targets = [(n.target, n.value)]
        elif isinstance(n, (ast.For, ast.comprehension)):
            targets = [(n.target, None)]
        elif isinstance(n, ast.withitem) and n.optional_vars is not None:
            targets = [(n.optional_vars, None)]
        for t, v in targets:
            for name in ast.walk(t):
                if isinstance(name, ast.Name) and isinstance(name.ctx, ast.Store):
                    ok = isinstance(t, ast.Name) and v is not None and new(v)
                    bound[name.id] = bound.get(name.id, True) and ok
    returns = [n for n in ast.walk(node) if isinstance(n, ast.Return)]
    if not returns:
        return False
    for r in returns:
        e = r.value
        if e is None:
            return False
        if isinstance(e, ast.Name):
            if e.id in params or not bound.get(e.id, False):
                return False
        elif not new(e):
            return False
    return True


def callee_contracts(text, tree, target):
    """The functions of the file whose calls are cut by their contract instead of being explored
    inside each caller: top-level, typed with plain types, with at least one ensures clause, and
    either no raise statement or a raises clause for what they raise."""
    from . import project
    specs, out = project.source_specs(text, "python"), {}
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef) or node.name == target or node.decorator_list:
            continue
        spec = specs.get(node.name) or {}
        if not spec.get("ensures"):
            continue
        # A function that raises on purpose is taken by its contract only where the caller's
        # path excludes every stated raise condition; elsewhere its calls are followed.
        raises = list((spec.get("raises") or {}).values()) if isinstance(spec.get("raises") or {}, dict) else None
        if raises is None or (not raises and any(isinstance(n, ast.Raise) for n in ast.walk(node))):
            continue
        a = node.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.defaults:
            continue
        params = [x.arg for x in a.posonlyargs + a.args]
        kinds = [annotation_kind(x.annotation) for x in a.posonlyargs + a.args]
        ret = annotation_kind(node.returns) if node.returns is not None else None
        # A list of integers may be passed: the callee is run on a copy, and its own proof, on
        # which the caller's depends, fails if it changes an argument.
        lists = ("list:int", "list:str", "list:bool")
        if any(k not in SCALAR_KINDS and k not in lists for k in kinds):
            continue
        # A list result is taken by contract only when it is certainly a new list, never one of
        # the arguments: the caller may change it, and that must not reach anything else.
        if ret not in SCALAR_KINDS and not (ret in lists and returns_new_list(tree, node)):
            continue
        requires = spec.get("requires", [])
        if not all(simple_clause(t, params) for t in requires + raises):
            continue
        try:
            out[node.name] = {"params": params, "kinds": kinds, "ret": ret, "requires_text": requires,
                              "raises_text": raises, "raises": [PyClause(t) for t in raises],
                              "consts": {k: value(v) for k, v in literal_constants(tree).items()
                                         if k not in params},
                              "requires": [PyClause(t) for t in requires],
                              "ensures": [PyClause(t) for t in spec["ensures"]]}
        except Exception:
            continue
    return out


MODULAR = [True]    # whether calls are cut by contracts in the check now running
PROVING = []        # functions whose own proof is in progress (a callee is proved before it is relied on)


def callees_proved(report, text, lang, max_paths, timeout_ms):
    """A proof that used a callee's contract stands only if the callee is proved against it."""
    from . import project
    specs = project.source_specs(text, lang)
    for g in report.get("relies_on_contracts", []):
        if g in PROVING:
            why = "its proof and this one depend on each other"
        else:
            PROVING.append(g)
            try:
                sub = check(text, lang, g, specs.get(g), max_paths, timeout_ms)
            finally:
                PROVING.pop()
            if sub.get("status") == "paths_proved" and not sub.get("raises_explicitly"):
                # kept with the caller's result: the proof of a helper obtained here is a proof
                # of that helper, also where its own check ran out of time
                report.setdefault("callee_proofs", {})[g] = {k: v for k, v in sub.items() if k != "callee_proofs"}
                report["callee_proofs"].update(sub.get("callee_proofs") or {})
                if sub.get("loops_with_invariants") or sub.get("partial_callees"):      # proved for calls that return: no more can be said of the caller
                    report.setdefault("partial_callees", []).append(g)
                continue
            why = ("it can raise %s on purpose" % ", ".join(sub["raises_explicitly"]) if sub.get("raises_explicitly")
                   else "its own result is: %s" % sub.get("status"))
        report["status"] = "inconclusive"
        report["reason"] = ("every path holds provided %s meets its contract, but that is not proved: %s"
                            % (g, why))
        return report
    if report.get("relies_on_contracts"):
        report["reason"] += ". Calls to %s are covered by their contracts, each proved separately" % ", ".join(
            report["relies_on_contracts"])
    return report


def candidates(tree, name, params, kinds, local_kinds):
    """Clauses that might hold at a loop head, from fixed templates over the integer variables in
    scope. They are guesses: each is kept only if the checker proves it holds when the loop is
    first reached and is kept by the loop body, exactly as for an invariant somebody wrote."""
    node, _ = find_def(tree, name)
    consts = [0, 1]
    for n in ast.walk(node):
        if isinstance(n, ast.Constant) and type(n.value) is int and abs(n.value) <= 1000 and n.value not in consts:
            consts.append(n.value)
    consts = consts[:6]
    assigned = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    assigned |= {v for v in local_kinds if v.startswith("_ap_i")}      # the position in a for loop
    lens = ["len(%s)" % p for p, k in zip(params, kinds)
            if isinstance(k, str) and (k.startswith("list:") or k == "str") and p not in assigned]
    return candidate_clauses(consts, assigned, lens, local_kinds)


def candidate_clauses(consts, assigned, lens, local_kinds):
    ints = sorted(v for v, k in local_kinds.items() if k == "int" and v in assigned)
    terms = sorted(v for v, k in local_kinds.items() if k == "int" and v not in assigned)
    terms += lens
    out = []
    hidden = [t for t in terms if t.startswith("_ap_n")]       # a for loop's bound, fixed when it starts
    out += ["%s == %s" % (h, t) for h in hidden for t in terms if t != h]
    for v in ints:
        out += ["%s >= %d" % (v, c) for c in consts] + ["%s <= %d" % (v, c) for c in consts]
        out += ["%s <= %s" % (v, t) for t in terms] + ["%s >= %s" % (v, t) for t in terms]
    for v in ints:
        for w in ints:
            if v == w:
                continue
            out += ["%s <= %s" % (v, w)]
            out += ["%s == %d + %d * %s" % (v, a, b, w) for a in consts for b in consts + [-1] if b != 0]
            out += ["%s == %d + %s * %s" % (v, a, t, w) for a in consts for t in terms if "(" not in t]
            out += ["%s == %s * %s" % (v, w, w)]
            out += ["%s == %s - %s" % (v, w, t) for t in terms if "(" not in t]
            out += ["%s == %s + %s" % (v, w, t) for t in terms if "(" not in t]
    return out[:400]


def spec_clauses(spec):
    """(kind, key, text) for each clause of a contract."""
    out = [("requires", None, t) for t in spec.get("requires", [])]
    out += [("ensures", None, t) for t in spec.get("ensures", [])]
    out += [("raises", k, t) for k, t in (spec.get("raises") or {}).items()]
    return out


def unread_clauses(spec, res):
    """The clauses of the contract that a refusal names."""
    reason = res.get("reason", "")
    named = [c.get("clause", "") for c in res.get("clauses", [])]
    out = []
    for kind, key, t in spec_clauses(spec):
        label = "%s: %s" % (kind if key is None else "raises " + key.split(":", 1)[-1], t)
        if label in named or ("clause %s: " % t) in reason:
            out.append((kind, key, t))
    return out


PREFIX_SUM = []


def prefix_sum():
    """sum of the first n elements of an integer array: 0 for n <= 0, else the sum of the first
    n - 1 plus element n - 1. Defined once; the solver unfolds it as far as a proof needs."""
    if not PREFIX_SUM:
        arr = z3.ArraySort(z3.IntSort(), z3.IntSort())
        f = z3.RecFunction("prefix_sum", arr, z3.IntSort(), z3.IntSort())
        a, n = z3.Const("ps_a", arr), z3.Int("ps_n")
        z3.RecAddDefinition(f, [a, n], z3.If(n <= 0, z3.IntVal(0), f(a, n - 1) + z3.Select(a, n - 1)))
        PREFIX_SUM.append(f)
    return PREFIX_SUM[0]


CHAR_CLASSES = {"on": False, "seen": False}      # the regular-language form of "every character ..." clauses


C_CONSTANT = re.compile(r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)[ \t]+(-?\d+|\(-?\d+\)|'(?:\\.|[^'\\\n])')"
                        r"[ \t]*(?://[^\n]*|/\*[^\n]*\*/[ \t]*)?$", re.M)


def c_constants(text, spec):
    """A C file whose only macros name an integer or character constant, with each name replaced
    by its value, in the code and in the clauses; the lines keep their numbers. Any other use of
    the preprocessor (a macro with parameters or another body, #undef, #if) leaves the file as it
    is, and it is then refused as before."""
    if "#define" not in text or re.search(r"^[ \t]*#[ \t]*(undef|if|ifdef|ifndef|else|elif)\b", text, re.M):
        return text, spec
    found = dict(C_CONSTANT.findall(text))
    rest = C_CONSTANT.sub("", text)
    if "#define" in rest or len(found) != len(C_CONSTANT.findall(text)):
        return text, spec           # another kind of macro, or a name defined twice
    def put(t):
        for name, value in found.items():
            t = re.sub(r"(?<![\w'\"])%s(?![\w'\"])" % re.escape(name), "(%s)" % value.strip("()"), t)
        return t
    escapes = {"n": 10, "t": 9, "r": 13, "0": 0, "\\": 92, "'": 39, '"': 34}
    for name, value in list(found.items()):
        if value.startswith("'"):       # a character constant is its code, an int, as in C
            body = value[1:-1]
            if len(body) == 1 or (body[0] == "\\" and body[1:] in escapes):
                found[name] = str(ord(body) if len(body) == 1 else escapes[body[1:]])
            else:
                return text, spec
    rest = put(rest)
    if spec:
        spec = dict(spec)
        for key in ("requires", "ensures"):
            if spec.get(key):
                spec[key] = [put(c) for c in spec[key]]
        if spec.get("raises"):
            spec["raises"] = {k: put(v) for k, v in spec["raises"].items()}
    return rest, spec


def c_part(text):
    """Of a C++ file, the functions that are also C, each on its own lines, with the constant
    macros; everything else is left out. A function that calls one that was left out is then
    refused like any call to something outside the file."""
    lines = text.split("\n")
    out = [l if C_CONSTANT.match(l) else "" for l in lines]
    try:
        found = api.parse_source(text, "cpp")
    except Exception:
        return text
    for f in found:
        src = f.get("source") or ""
        try:
            alone = api.parse_source(src, "c")
        except Exception:
            continue
        if len(alone) != 1 or alone[0]["name"] != f["name"]:
            continue
        # with the comment lines directly above it: its contract
        first = f["line"] - 1
        while first > 0 and lines[first - 1].lstrip().startswith("//"):
            first -= 1
        body = src.split("\n")
        out[first:f["line"] - 1 + len(body)] = lines[first:f["line"] - 1] + body
    return "\n".join(out)


C_TRUST = [None]    # what names.c could not check about the file's headers
CPLUS = [False]     # the file being checked is C++: the real function is built with clang++


def check(text, lang, name, spec=None, max_paths=200, timeout_ms=4000, infer=True):
    """The verdict for one function. Clauses of the form "every character of s is ..." have two
    equivalent encodings, a quantifier and membership in a regular language, and the solver
    decides some obligations only in one of them: the quantifier form is tried first, and the
    other one only when that did not settle the function and such a clause was met."""
    # A C++ function written in the part of C++ that is also C (integers, bool, pointers with a
    # length) is checked as the C function it is; the real, untraced run is built as C++.
    CPLUS[0] = lang == "cpp"
    if lang in ("c", "cpp"):        # asked of the file as it is written, before anything is left out of it
        try:
            every = [f["name"] for f in api.parse_source(text, lang)]
        except Exception:
            every = [name]
        why, C_TRUST[0] = names_check.c(text, lang, SOURCE[0], every)
        if why:
            return {"function": name, "status": "unsupported", "reason": why}
    if lang in ("c", "cpp", "rust", "java"):
        why = state.reason(text, lang, name)
        if why:
            return {"function": name, "status": "unsupported", "reason": why}
    if lang == "cpp":
        lang = "c"
        text = c_part(text)
        if not any(f["name"] == name for f in api.parse_source(text, "c")):
            return {"function": name, "status": "unsupported",
                    "reason": "the function uses C++ beyond integers, bool and pointers with a length "
                              "(references, classes, templates, containers), which is outside this version"}
    if lang == "c":
        text, spec = c_constants(text, spec)
    if BUDGET["active"]:
        return check_budgeted(text, lang, name, spec, max_paths, timeout_ms, infer)
    CHAR_CLASSES.update(on=False, seen=False)
    BUDGET.update(first_attempt=True, stopped_early=False)
    try:
        first = check_budgeted(text, lang, name, spec, max_paths, timeout_ms, infer)
    finally:
        BUDGET["first_attempt"] = False
    if first.get("status") in ("paths_proved", "counterexample_confirmed", "unsupported",
                               "invalid_specification") or not CHAR_CLASSES["seen"]:
        return first
    CHAR_CLASSES["on"] = True
    try:
        second = check_budgeted(text, lang, name, spec, max_paths, timeout_ms, infer)
    finally:
        CHAR_CLASSES["on"] = False
    if second.get("status") in ("paths_proved", "counterexample_confirmed") or BUDGET["stopped_early"]:
        return second       # the first attempt was cut short: the second one had the full time
    return first


def check_budgeted(text, lang, name, spec=None, max_paths=200, timeout_ms=4000, infer=True):
    """The verdict for one function, when some clause of its contract is outside the clause
    language: the clause is set aside, the rest of the contract is checked, and the result
    names what was not checked. A function with an unread ensures or raises clause is never
    reported as proved: at most 'partly_proved'. An unread requires clause is only ever dropped,
    which asks for more, not less; a failure found without it might lie outside it, so then the
    refusal stands."""
    if BUDGET["active"] or not hasattr(signal, "SIGALRM") or threading.current_thread() is not threading.main_thread():
        return check_clauses(text, lang, name, spec, max_paths, timeout_ms, infer)
    seconds = int(os.environ.get("ANYPROOF_FUNCTION_SECONDS", "60"))
    depth, modular = len(PROVING), MODULAR[0]

    def stop(*_):
        # Raised wherever the program is. Inside a destructor Python swallows it, so the alarm
        # is set again first: it keeps firing until the exception arrives below.
        if BUDGET["caught"]:
            return
        if BUDGET["phase"] == 0 and time.monotonic() - began < seconds:      # later: the solver held the alarm back
            # A third of the time has passed. A first attempt that has a second encoding to
            # try stops here; anything else goes on to the end of its time.
            BUDGET["phase"] = 1
            if not (BUDGET["first_attempt"] and CHAR_CLASSES["seen"]):
                signal.alarm(max(1, seconds - third))
                return
            BUDGET["stopped_early"] = True
        BUDGET["raised"] = True
        signal.setitimer(signal.ITIMER_REAL, 0.5)
        raise OutOfTime()

    def quiet(unraisable):
        if not isinstance(unraisable.exc_value, OutOfTime):
            hook(unraisable)

    third, began = max(1, seconds // 3), time.monotonic()
    BUDGET.update(active=True, caught=False, phase=0, raised=False)
    before = signal.signal(signal.SIGALRM, stop)
    hook, sys.unraisablehook = sys.unraisablehook, quiet
    signal.alarm(third)
    def out_of_time():
        BUDGET["caught"] = True
        del PROVING[depth:]
        MODULAR[0] = modular
        return {"function": name, "status": "inconclusive",
                "reason": "not decided within %d seconds (ANYPROOF_FUNCTION_SECONDS). %s"
                          % (seconds, budget_advice(text, lang, name))}

    try:
        result = check_clauses(text, lang, name, spec, max_paths, timeout_ms, infer)
        # The alarm may have gone off inside foreign code, which turns it into another
        # exception that something on the way treated as an ordinary failure: whatever came
        # back after that is not a result.
        return out_of_time() if BUDGET["raised"] else result
    except OutOfTime:
        return out_of_time()
    except Exception:
        if BUDGET["raised"]:
            return out_of_time()
        raise
    finally:
        BUDGET["caught"] = True
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, before)
        sys.unraisablehook = hook
        BUDGET["active"] = False


def budget_advice(text, lang, name):
    """What to try when the time ran out, by what the function contains."""
    loop = True
    if lang == "python":
        try:
            node = find_def(ast.parse(text), name)[0]
            loop = any(isinstance(n, (ast.For, ast.While)) for n in ast.walk(node))
        except Exception:
            pass
    if loop:
        return ("A loop without an 'invariant:' comment usually needs one; with invariants, the solver did not "
                "decide them in time: simpler invariants, or a helper with its own contract for part of the "
                "loop body, may help")
    return ("The function has no loop: its paths or those of the functions it calls are too many, or the "
            "solver did not decide a clause in time (clauses about the contents of a str it builds are the "
            "usual case). Move "
            "parts into helpers with their own ensures clauses (a helper without a raise statement is then "
            "taken by its contract), or cut it with 'assert:' comments between its parts")


class Unreadable(Refused):
    """A solver model with a value that could not be written out as an input."""


class OutOfTime(BaseException):
    """The time allowed for one function ran out. Not an Exception: nothing on the way may swallow it."""


BUDGET = {"active": False, "caught": False, "phase": 0, "first_attempt": False, "stopped_early": False, "raised": False}


def conjuncts(text):
    """The parts of a clause joined by `and` at its top level, each a clause of its own; a clause
    is true exactly when all of them are. Anything that is not such an expression is left whole."""
    try:
        tree = ast.parse(text.strip(), mode="eval").body
    except SyntaxError:
        return [text]
    if isinstance(tree, ast.BoolOp) and isinstance(tree.op, ast.And):
        return [p for v in tree.values for p in conjuncts(ast.unparse(v))]
    return [text]


def check_clauses(text, lang, name, spec, max_paths, timeout_ms, infer):
    if spec and lang == "python" and "==>" not in "".join(spec.get("requires", []) + spec.get("ensures", [])):
        spec = dict(spec, requires=[p for t in spec.get("requires", []) for p in conjuncts(t)],
                    ensures=[p for t in spec.get("ensures", []) for p in conjuncts(t)])
    first = check_all(text, lang, name, spec, max_paths, timeout_ms, infer)
    res, left, dropped = first, spec, []
    while spec and res.get("status") in ("unsupported", "invalid_specification"):
        bad = unread_clauses(left, res)
        if not bad:
            break
        dropped += bad
        left = {"requires": [t for t in left.get("requires", []) if ("requires", None, t) not in bad],
                "ensures": [t for t in left.get("ensures", []) if ("ensures", None, t) not in bad],
                "raises": {k: t for k, t in (left.get("raises") or {}).items() if ("raises", k, t) not in bad},
                **{k: v for k, v in left.items() if k not in ("requires", "ensures", "raises")}}
        res = check_all(text, lang, name, left, max_paths, timeout_ms, infer)
    if not dropped:
        return first
    kinds = {k for k, _, _ in dropped}
    if res.get("status") in ("unsupported", "invalid_specification"):
        return first
    if res.get("status") == "counterexample_confirmed" and kinds & {"requires", "raises"}:
        return first
    res["unchecked_clauses"] = ["%s: %s" % (k if key is None else "raises " + key.split(":", 1)[-1], t)
                                for k, key, t in dropped]
    note = "Not checked, because the clause language of this version cannot state them: " + "; ".join(
        "'%s'" % c for c in res["unchecked_clauses"])
    if res.get("status") == "paths_proved" and kinds & {"ensures", "raises"}:
        res["status"] = "partly_proved"
        res.pop("cases", None)
        res["reason"] = "No failure is possible and the other clauses hold, for every input. " + note
    else:
        res["reason"] = (res.get("reason", "") + ". " + note).lstrip(". ")
    return res


def check_all(text, lang, name, spec=None, max_paths=200, timeout_ms=4000, infer=True):
    """The verdict for one function. Where a Python `while` loop stops the exploration from
    closing, invariants are searched for: candidates are proposed from templates and those the
    checker refutes are dropped until none is refuted (Houdini). The surviving set is then an
    ordinary set of invariants, checked by the same code as written ones; a proof is reported
    only if that check succeeds."""
    depth, modular = len(PROVING), MODULAR[0]
    try:
        base = check_inner(text, lang, name, spec, max_paths, timeout_ms, infer)
    except Refused as e:        # something a clause or the function uses is outside this version
        base = {"function": name, "status": "unsupported", "reason": str(e)}
        del PROVING[depth:]     # leave the callers' bookkeeping as it was on entry
        MODULAR[0] = modular
    return with_assumed(base, text, lang, name)


def with_assumed(report, text, lang, name):
    """A parameter typed only by its default: the result holds for arguments of that type, and says so."""
    if lang == "python":
        try:
            took = assumed_types(ast.parse(text), name)
        except SyntaxError:
            took = []
        if took and report.get("status") != "unsupported":
            report["assumed_types"] = [list(t) for t in took]
            report["reason"] = (report.get("reason", "") + ". Parameter types taken from defaults, not declared: "
                                + ", ".join("%s: %s" % t for t in took)).lstrip(". ")
    return report


def check_inner(text, lang, name, spec, max_paths, timeout_ms, infer):
    PROVING.append(name)
    try:
        got = check_search(text, lang, name, spec, max_paths, timeout_ms, infer)
    finally:
        PROVING.pop()
    if got.get("status") == "paths_proved" and got.get("relies_on_contracts"):
        PROVING.append(name)
        try:
            got = callees_proved(got, text, lang, max_paths, timeout_ms)
        finally:
            PROVING.pop()
    if got.get("relies_on_contracts") and got.get("status") not in ("paths_proved", "counterexample_confirmed"):
        # The contracts did not settle it. Following the calls instead needs no contract at all,
        # so whatever that decides stands on its own.
        MODULAR[0] = False
        PROVING.append(name)
        try:
            whole = check_search(text, lang, name, spec, max_paths, timeout_ms, infer)
        finally:
            PROVING.pop()
            MODULAR[0] = True
        if whole.get("status") in ("paths_proved", "counterexample_confirmed"):
            return whole
        if whole.get("status") == "bounded_no_violation" and got.get("status") == "inconclusive":
            # Real runs through the calls found nothing: that says more than an undecided contract.
            whole["reason"] = (whole.get("reason", "") + ". Taking calls to %s by their contracts did not "
                               "settle it either" % ", ".join(got["relies_on_contracts"]))
            return whole
        got["reason"] = (got.get("reason", "") + ". Calls to %s were taken by their contracts; a stronger ensures "
                         "clause there may settle this. Following the calls instead gave: %s"
                         % (", ".join(got["relies_on_contracts"]), whole.get("status")))
    return got


def check_search(text, lang, name, spec, max_paths, timeout_ms, infer):
    base = check_once(text, lang, name, spec, max_paths, timeout_ms)
    if base.get("status") == "invalid_specification" and spec and "clauses" in base:
        # The contract cannot be read. What the code does with no contract at all is still worth
        # knowing; it is reported beside the verdict and never replaces it.
        bare = check_once(text, lang, name, None, max_paths, timeout_ms)
        base["without_contract"] = {k: bare[k] for k in ("status", "reason", "failures") if k in bare}
        return base
    if not infer or lang not in ("python", "c", "rust", "java") or base.get("status") not in (
            "bounded_no_violation", "inconclusive"):
        return base
    if any("invariant" in f for f in base.get("feedback", [])):
        return base         # a written invariant is itself wrong: that is what has to be reported
    tree = None
    if lang == "python":
        tree = ast.parse(text)
        node, _ = find_def(tree, name)
        loops = sorted(n.lineno for n in ast.walk(node)
                       if isinstance(n, ast.While) or isinstance(n, ast.For) and walkable(n)) if node is not None else []
    else:
        try:
            if lang == "c":
                loops = sorted(c_loops(text, name))
            elif lang == "java":
                with tempfile.TemporaryDirectory() as scratch:
                    loops = sorted(JavaTracer(text, {f["name"]: f for f in api.parse_source(text, lang)}[name],
                                              scratch).loops)
            else:
                fn0 = {f["name"]: f for f in api.parse_source(text, lang)}[name]
                loops = sorted(rust_loops(fn0["source"], fn0["line"])[1])
        except Exception:
            loops = []
    # Where the paths are too many, the function is also cut between its statements: the same
    # search then looks for an assertion at each such point.
    points = []
    if lang in ("c", "python") and base.get("status") == "bounded_no_violation":
        try:
            points = sorted(c_loops(text, name, points=True) if lang == "c" else python_points(tree, name))[:24]
        except Exception:
            points = []
    if not loops and not points:
        return base
    for lines_ in ([loops] if loops else []) + ([sorted(loops + points)] if points else []):
        got = search_cuts(text, lang, name, spec, max_paths, timeout_ms, lines_, tree, set(points))
        if got is not None:
            return got
    if not loops:
        return base
    written = loop_invariants(text, {f["name"]: f for f in api.parse_source(text, lang)}[name], lang)
    if not all(line in written for line in loops):
        base["loops_needing_invariants"] = [line for line in loops if line not in written]
        base["reason"] = (base.get("reason", "") + ". No automatic invariant closed the loop at line %s; an "
                          "'invariant:' comment above it may" % ", ".join(str(x) for x in base["loops_needing_invariants"]))
    return base


def python_points(tree, name):
    """The lines of the statements of a Python function's body that follow an `if` or a loop:
    the places where the function can be cut. The Python tracer can cut at any line."""
    node, _ = find_def(tree, name)
    out, after_branch = [], False
    for st in node.body if node is not None else []:
        if after_branch and not isinstance(st, (ast.While, ast.For, ast.FunctionDef, ast.ClassDef)):
            out.append(st.lineno)
        after_branch = isinstance(st, (ast.If, ast.While, ast.For))
    return out


def search_cuts(text, lang, name, spec, max_paths, timeout_ms, loops, tree, points):
    """Houdini over the given cut lines: a proved result or a real failure, else None."""
    written = loop_invariants(text, {f["name"]: f for f in api.parse_source(text, lang)}[name], lang)
    extra = {line: ["0 == 0"] for line in loops}
    probe = check_once(text, lang, name, spec, min(max_paths, 12), timeout_ms, extra)
    scope = probe.get("loop_locals")
    if not scope or probe.get("status") in ("unsupported", "invalid_specification", "vacuous"):
        return None
    fn_ = {f["name"]: f for f in api.parse_source(text, lang)}[name]
    extra = {line: (candidates(tree, name, scope["params"], scope["kinds"], scope["locals"].get(str(line), {}))
                    if lang == "python" else
                    c_candidates(text, fn_, scope["params"], scope["kinds"], scope["locals"].get(str(line), {})))
             for line in loops}
    for line in loops:
        if line in points:
            # between statements the useful facts are small bounds on what has been counted so far
            ints = sorted(v for v, k in scope["locals"].get(str(line), {}).items() if k == "int")
            more = ["%s <= %d" % (v, c) for v in ints for c in range(2, 33)]
            extra[line] = extra[line] + [t for t in more if t not in extra[line]]
    for _ in range(12):
        got = check_once(text, lang, name, spec, max_paths, timeout_ms, extra)
        refuted = {(f["line"], f["invariant"]) for f in got.get("feedback", []) if "invariant" in f}
        refuted |= {tuple(x) for x in got.get("undecided_invariants", [])}
        mine = {(line, t) for line, t in refuted if t in extra.get(line, [])}
        if got.get("status") == "paths_proved":
            found = {line: ts for line, ts in extra.items() if ts}
            got["invariants_found"] = found
            got["reason"] += (". The invariants were found automatically (%d clauses over %d %s%s) and then "
                              "checked like written ones" % (sum(len(t) for t in found.values()), len(found),
                                                             "cut point" if points else "loop",
                                                             "" if len(found) == 1 else "s"))
            if points:
                got["cut_points"] = sorted(p for p in points if p in found)
                got["reason"] = got["reason"].replace("between loop heads", "between cut points").replace(
                    "each invariant holds on entry and is kept by the loop body",
                    "each assertion at a cut point holds whenever it is reached")
            return got
        if got.get("status") == "counterexample_confirmed" and got.get("failures"):
            # A failing run found while searching is a real run of the real function on an input
            # the contract allows: it stands whatever becomes of the candidate invariants.
            return got
        if not mine:
            break
        extra = {line: [t for t in ts if (line, t) not in mine] for line, ts in extra.items()}
    return None


# Inputs proposed from outside (an installed verifier's counterexample): {function: [{"tool": ..,
# "inputs": {param: value}}]}. A proposed input is only ever run: the real function decides
# what it shows. Each entry gets "replay": what happened when it was run.
SEEDS = {}


def check_once(text, lang, name, spec=None, max_paths=200, timeout_ms=4000, extra=None):
    funcs = {f["name"]: f for f in api.parse_source(text, lang)}
    if name not in funcs or lang not in TRACERS:
        return {"function": name, "status": "unsupported", "reason": "no tracer for this language or function"}
    fn = funcs[name]
    raw = spec or {}
    if raw.get("raises") and lang != "python":
        return {"function": name, "status": "unsupported", "reason": "raises clauses are outside this version"}
    python = lang == "python"
    tree = ast.parse(text) if python else None
    classes = class_table(tree) if python else {}
    kinds = (python_kinds(tree, name, classes) if python else None) or [kind_of(t) for _, t in fn["params"]]
    if len(kinds) != len(fn["params"]):
        return {"function": name, "status": "unsupported", "reason": "the parameter list has a form outside this version"}
    for k, ((pname, t), kind) in enumerate(zip(fn["params"], kinds)):
        if kind is None or (not python and kind not in ("int", "bool") + (("list:int",) if lang in ("c", "rust", "java") else ())):
            if python and k == 0 and "." in name:
                why = ("the class %s has bases, decorators or a constructor of a form outside this version"
                       % name.split(".")[0])
            elif t is None and not python or python and not annotated(tree, name, pname):
                why = "parameter %s has no declared type" % pname
            else:
                why = "parameter %s has a type outside this version" % pname
            return {"function": name, "status": "unsupported", "reason": why}
    params = [p for p, _ in fn["params"]]
    kinds_in = list(kinds)
    try:
        flat, shape, ranges = layout(params, kinds, classes)
    except Refused as e:
        return {"function": name, "status": "unsupported", "reason": str(e)}
    names, kinds = [p for p, _ in flat], [k for _, k in flat]
    made = [c for sh in shape for c in objects_in(sh)]
    sequences = [c for sh in shape for c in sequences_in(sh)]
    composite = any(not isinstance(sh, int) for sh in shape)
    # Two arguments can be one object only if they are of the same class or the same container type.
    holders = made + ["a %s of composite values" % c for c in sequences if c in ("list", "set", "dict")] + [
        k[4:] if k.startswith("opt:") else k for k in kinds
                      if k.split(":")[0] in ("list", "dict") or k.startswith(("opt:list", "opt:dict"))]
    may_alias = len(holders) != len(set(holders))
    # `requires: separate(a, b, out)`: the named lists or arrays are different objects that do not
    # overlap. Every input the checker builds is like that, so the clause states what a proof of a
    # function that writes one of them already depended on; it is the caller's obligation.
    apart, kept = [], []
    for t in raw.get("requires", []):
        m = re.match(r"^\s*separate\(\s*([A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)+)\s*\)\s*$", t)
        if not m:
            kept.append(t)
            continue
        group = [x.strip() for x in m.group(1).split(",")]
        if any(x not in params or not str(kinds_in[params.index(x)]).startswith("list") for x in group):
            return {"function": name, "status": "invalid_specification",
                    "reason": "'%s' names something that is not a list or array parameter" % t.strip()}
        apart.append(set(group))
    if apart:
        raw = dict(raw, requires=kept)
        same = {}
        for p_, k_ in zip(params, kinds_in):
            if str(k_).split(":")[0] in ("list", "dict") or str(k_).startswith(("opt:list", "opt:dict")):
                same.setdefault(str(k_)[4:] if str(k_).startswith("opt:") else str(k_), []).append(p_)
        covered = all(len(g) < 2 or any(set(g) <= a for a in apart) for g in same.values())
        if covered and not made and not [c for c in sequences if c in ("list", "set", "dict")]:
            may_alias = False
    if fn["ret"] is None:
        fn = dict(fn, ret=ir.Ty("int"))
    old_kinds = not composite and all(
        re.fullmatch(r"int|bool|str|list:(int|bool)|dict:(int|str):(int|str|bool)", k) for k in kinds)
    stub = ir.Function(name, lang, list(fn["params"]), fn["ret"], dict(fn["params"]), {}, "b0") if old_kinds else None

    def old_parser(scope, local):
        if scope is None:
            return lambda t: (_ for _ in ()).throw(spec_lang.SpecError("types outside the shared clause language"))
        return (lambda t: api.parse_clause(t, scope, local=True)) if local else (lambda t: api.parse_clause(t, scope))

    # Every clause is compiled, so that all the clauses that cannot be read are named at once.
    bad = []

    def compiled(kind, t):
        try:
            return Compiled(t, old_parser(stub, False), python)
        except Exception as e:
            bad.append({"clause": "%s: %s" % (kind, t), "problem": str(e)[:160]})
            return None

    requires = [(t, compiled("requires", t)) for t in raw.get("requires", [])]
    ensures = [(t, compiled("ensures", t)) for t in raw.get("ensures", [])]
    # `raises X: C` allows the function to end with X only on inputs where C holds. With no
    # raises clause at all, an exception raised by a raise statement of the source is its
    # stated behaviour: it is listed, not reported as a failure.
    raises = {k.split(":", 1)[-1]: (t, compiled("raises " + k.split(":", 1)[-1], t))
              for k, t in (raw.get("raises") or {}).items()}
    if bad:
        return {"function": name, "status": "invalid_specification", "clauses": bad, "reason": "; ".join(
            "'%s' %s" % (b["clause"], b["problem"]) for b in bad)[:400]}
    inputs = [symbol(k, kind) for k, kind in enumerate(kinds)]
    env = {p: build(sh, inputs, classes) for p, sh in zip(params, shape)}
    env["$old"] = dict(env)         # what old(...) in a clause refers to
    consts = {}
    if python:
        # A clause may name a module constant: a literal number, string or truth value that the
        # file assigns once and never changes.
        consts = {k: value(v) for k, v in literal_constants(tree).items() if k not in params}
        env.update(consts)
    keys, cuts, parsed = {}, loop_invariants(text, fn, lang), {}
    for line_, more in (extra or {}).items():
        cuts[line_] = cuts.get(line_, []) + [t for t in more if t not in cuts.get(line_, [])]
    loop_locals, undecided = {}, []
    contracts, relied = (callee_contracts(text, tree, name) if python and MODULAR[0] else {}), set()
    raise_lines = {n.lineno for n in ast.walk(tree) if isinstance(n, ast.Raise)} if python else set()
    raised = set()
    bare = [v[2] if isinstance(v, tuple) and v[0] == "opt" else v for v in inputs]
    try:
        base = [] if python else [z3.And(v >= t.lo, v <= t.hi) for v, (_, t) in zip(inputs, fn["params"])
                                  if t is not None and t.kind == "bv"]
        base += [v[2] >= 0 for v in bare if isinstance(v, tuple) and v[0] == "list"]
        if lang == "rust":      # the language guarantees that no slice is longer than isize::MAX
            base += [v[2] <= 2**63 - 1 for v in bare if isinstance(v, tuple) and v[0] == "list"]
        base += [z3.And(inputs[k] >= lo, inputs[k] <= hi) for k, lo, hi in ranges]
        for r_text, r in requires:
            try:
                base.append(r(env))
                has = r.defined(env)        # an input on which it has no value does not meet it
                if not z3.is_true(has):
                    base.append(has)
            except (Refused, z3.Z3Exception) as e:
                return {"function": name, "status": "unsupported",
                        "reason": "requires clause %s: %s" % (r_text, str(e)[:160])}
        if python:
            base += [PyClause(t)(env) for r, _ in requires for t in ordered_consequences(r)]
    except (Refused, z3.Z3Exception) as e:
        return {"function": name, "status": "unsupported", "reason": "a requires clause: %s" % str(e)[:160]}

    def plain(m, t):
        if is_fp(t):
            if z3.is_true(m.eval(z3.fpIsNaN(t), model_completion=True)):
                return float("nan")
            bits = m.eval(z3.fpToIEEEBV(t), model_completion=True).as_long()
            return struct.unpack("<d", struct.pack("<Q", bits))[0]
        v = m.eval(t, model_completion=True)
        if z3.is_string(v):
            # The solver may give a long string as an expression (a repeated part between two
            # others) and not as a literal. Its text is then not the string: it is written out
            # character by character, or not used at all.
            if not z3.is_string_value(v):
                v = z3.simplify(v)
            if not z3.is_string_value(v):
                n = z3.simplify(z3.Length(v))
                if not z3.is_int_value(n) or n.as_long() > 4096:
                    raise Unreadable("an input string the solver did not write out")
                chars = [z3.simplify(z3.SubString(v, i, 1)) for i in range(n.as_long())]
                if not all(z3.is_string_value(c) for c in chars):
                    raise Unreadable("an input string the solver did not write out")
                return "".join(decode(c.as_string()) for c in chars)
            return decode(v.as_string())
        return bool(v) if z3.is_bool(v) else v.as_long()

    def decide(extra, want_model=False):
        short = [v[2] <= 6 for v in bare if isinstance(v, tuple) and v[0] == "list"]
        if want_model:      # an input a person can read: small numbers, short strings
            short += [z3.And(v >= -64, v <= 64) for v in bare if z3.is_expr(v) and z3.is_int(v)]
            short += [z3.Length(v) <= 8 for v in bare if z3.is_expr(v) and z3.is_string(v)]
            short += [z3.Length(z3.Select(v[1], i)) <= 8 for v in bare if isinstance(v, tuple) and v[0] == "list"
                      and z3.is_string(z3.Select(v[1], 0)) for i in range(6)]
        # A product or quotient of floats is seldom decided bit by bit. Asked with real numbers and the rounding
        # error of IEEE 754, the solver may show that there is no solution, and then there is none (rounding.py).
        weak = rounding.weaker(list(base) + list(extra))
        if weak and weak[1]:
            numbers = [v for v in bare if z3.is_expr(v) and (z3.is_int(v) or z3.is_bool(v))]
            ruled_out = []
            for cap in ([short, []] if short and want_model else [[]]):
                for _ in range(10):
                    r, m = ask(weak[0] + ruled_out + cap, tries=3)
                    if r == z3.unsat and not cap:
                        return r, None
                    if r != z3.sat or not numbers:
                        break
                    # Only a guess: the exact formula is asked about these very numbers. When it has no solution with
                    # them, they are ruled out, and the weaker one is asked for others.
                    guess = [v == m.eval(v, True) for v in numbers]
                    r, m = ask(list(base) + list(extra) + guess)
                    if r == z3.sat:
                        return r, m
                    if r != z3.unsat:
                        break
                    ruled_out.append(z3.Not(z3.And(guess)))
        for cap in ([short, []] if short and want_model else [[]]):     # preferred; never required
            r, m = ask(list(base) + list(extra) + cap)
            if r == z3.sat:
                break
        if r == z3.unknown and weak and not weak[1] and ask(weak[0], tries=3)[0] == z3.unsat:
            return z3.unsat, None
        return r, m

    def ask(formulas, tries=0):
        """The solver's answer. Whether it finds one about products of reals often depends on where it starts, so
        `tries` short attempts from different places come before the long one."""
        for k in range(tries + 1):
            s = z3.Solver()
            s.set("timeout", timeout_ms if k == tries else min(700, timeout_ms))
            s.set("random_seed", k if k < tries else 0)
            s.add(*formulas)
            r = s.check()
            if r != z3.unknown:
                break
        return r, (s.model() if r == z3.sat else None)

    def solve(extra):
        try:
            return solve_inputs(extra)
        except Unreadable:      # a model that cannot be turned into an input is no answer
            return z3.unknown, None

    def solve_inputs(extra):
        r, m = decide(extra, True)
        if r != z3.sat:
            return r, None
        out = []
        for k, v in enumerate(inputs):
            if isinstance(v, tuple) and v[0] == "opt":
                if plain(m, v[1]):
                    out.append(None)
                    continue
                v = v[2]
            if not isinstance(v, tuple):
                out.append(plain(m, v))
            elif v[0] == "list":
                n = plain(m, v[2])
                if n > 2000:
                    return z3.unknown, None
                out.append([plain(m, z3.Select(v[1], i)) for i in range(n)])
            else:
                found = {}
                for kt in keys.get(k, []):
                    if plain(m, z3.Select(v[1], kt)):
                        found[plain(m, kt)] = plain(m, z3.Select(v[2], kt))
                out.append(sorted([a, b] for a, b in found.items()))
        return r, out

    def shown(v):
        if isinstance(v, float) and (v != v or v in (float("inf"), float("-inf"))):
            return repr(v)
        return [shown(x) for x in v] if isinstance(v, list) else v

    def rebuilt(sh, values):
        """An argument as a person would write it, from the flat inputs it was built from."""
        if isinstance(sh, int):
            return shown(values[sh])
        if sh[0] == "default":
            return "(left out)"
        if sh[0] == "tuple":
            return [rebuilt(x, values) for x in sh[1]]
        if sh[0] == "any":
            at = sh[1]
            b, i, t, f = [shown(v) for v in values[at + 1:at + 5]]
            return [None, b, i, t, f, [i], {t: i}][values[at]]
        if sh[0] == "seq":
            items = [rebuilt(x, values) for x in sh[3][:values[sh[2]]]]
            if sh[1] == "dict":
                return {str(k): v for k, v in items}
            return items
        if sh[0] == "make":
            return "%s(%s)" % (sh[1], ", ".join(json.dumps(rebuilt(x, values)) for _, x in sh[2]))
        return dict({f: rebuilt(x, values) for f, x in sh[2]}, **{f: "(left out)" for f in (
                classes[sh[1]].get("left", []) if sh[0] == "obj" else [])})

    def named(values):
        if composite:
            return {p: rebuilt(sh, values) for p, sh in zip(params, shape)}
        # inside, a dict is a list of pairs; an empty one is written as the dict it is
        return {p: {} if v == [] and k.startswith("dict") else shown(v) for p, k, v in zip(names, kinds, values)}

    def invariant(line, local_env):
        """The loop's invariant over a state: {local: (kind, term)} plus the arguments."""
        if line not in parsed:
            scope = None
            if old_kinds and all(k in TYS or v in dict(fn["params"]) for v, (k, _) in local_env.items()):
                vars_ = dict(fn["params"])
                vars_.update({v: TYS[k] for v, (k, _) in local_env.items() if v not in vars_})
                scope = ir.Function(name, lang, list(fn["params"]), fn["ret"], vars_, {}, "b0")
            parsed[line] = [(t, Compiled(t, old_parser(scope, True), python)) for t in cuts[line]]
        full = dict(env, **{v: t for v, (_, t) in local_env.items()})
        return [(t, e(full)) for t, e in parsed[line]]

    def assumed(line, local_env):
        """The invariant as what is known at a loop head, with what follows from it by induction."""
        out = [c for _, c in invariant(line, local_env)]
        if python:
            full = dict(env, **{v: t for v, (_, t) in local_env.items()})
            for t in cuts[line]:
                for more in ordered_consequences(t):
                    try:
                        out.append(PyClause(more)(full))
                    except (Refused, KeyError, TypeError, z3.Z3Exception):
                        pass
        return out

    def state(m, local_env):
        def one(t):
            if isinstance(t, tuple):        # a list being built: its first elements
                n = plain(m, t[2])
                return [plain(m, z3.Select(t[1], i)) for i in range(max(0, min(n, 12)))]
            return shown(plain(m, t))
        return {v: one(t) for v, (_, t) in sorted(local_env.items())}

    with tempfile.TemporaryDirectory() as work:
        try:
            tracer = TRACERS[lang](text, fn, work)
            tracer.cuts = sorted(cuts)
            if python:
                tracer.kinds, tracer.shape = kinds, (shape if composite else None)
                tracer.calls = {g: {"params": c["params"], "kinds": c["kinds"], "ret": c["ret"],
                                    "requires": c["requires_text"], "raises": c["raises_text"]}
                                for g, c in contracts.items()}
        except Refused as e:
            return {"function": name, "status": "unsupported", "reason": str(e)}
        r, first = solve([])
        if r == z3.unsat:
            return {"function": name, "status": "vacuous", "reason": "no input satisfies the requirements"}
        if r != z3.sat and SEEDS.get(name):
            r, first = z3.sat, None
        if r != z3.sat:
            return {"function": name, "status": "inconclusive", "reason": "the solver could not find a first input"}
        queue, seen, covered, asked, pinned, done = [(first, None, None)], set(), set(), {}, {}, set()
        paths, failures, open_reasons, feedback, pending, lines = 0, [], [], [], {}, set()
        wrote, traces = False, []
        examples = {}           # unexecuted branch outcome -> (what leads to it from a loop head, the names there)
        abandoned = set()       # lines where a concretely used value has alternatives that were never run
        for seed in SEEDS.get(name, []):
            given = seed.get("inputs") or {}
            if failures or seed.get("replay"):
                continue
            if composite or set(given) != set(params) or any(k not in ("int", "bool") for k in kinds):
                seed["replay"] = "not replayable"
                continue
            try:
                r_, vals = solve([inputs[k] == (bool(given[p]) if kinds[k] == "bool" else int(given[p]))
                                  for k, p in enumerate(params)])
            except (TypeError, ValueError, z3.Z3Exception):
                seed["replay"] = "not replayable"
                continue
            if r_ != z3.sat:
                seed["replay"] = "outside the requires clauses"
                continue
            out = tracer.run(vals, plain=True)["outcome"]
            if python and out.get("fail") == "MemoryError":
                seed["replay"] = "the run asked for more memory than there is"      # says little about the function; never a proof either
                continue
            if "fail" in out:
                seed["replay"] = "reproduced"
                failures.append({"inputs": named(vals), "outcome": out.get("detail") or out["fail"],
                                 "evidence": "input proposed by %s; the real function was run on it and failed"
                                             % seed.get("tool", "a tool")})
                continue
            seed["replay"] = "did not fail"
            got = out.get("ret")
            if "long" in out or isinstance(got, (list, dict)) or out.get("changed"):
                continue
            cenv = dict(consts, **{p: build(sh, [ground(kind, v) for kind, v in zip(kinds, vals)], classes)
                                   for p, sh in zip(params, shape)})
            cenv["$result"] = NONE if got is None else value(got)
            for text_, e in ensures:
                s2 = z3.Solver()
                s2.set("timeout", timeout_ms)
                try:
                    s2.add(e(cenv))
                    broken = s2.check() == z3.unsat
                except (Refused, z3.Z3Exception):
                    broken = False
                if broken:
                    seed["replay"] = "reproduced"
                    failures.append({"inputs": named(vals), "outcome": "returns %s" % json.dumps(got), "clause": text_,
                                     "evidence": "input proposed by %s; the real function was run on it"
                                                 % seed.get("tool", "a tool")})
                    break
        if getattr(tracer, "untraceable", None):
            if not failures:
                return {"function": name, "status": "unsupported", "reason": tracer.untraceable}
            queue = []
        while queue and paths < max_paths and not failures:
            values, expected, target = queue.pop(0)
            if json.dumps(values) in seen or (target is not None and target in covered):
                continue
            seen.add(json.dumps(values))
            trace = tracer.run(values)
            if len(traces) < 200:
                traces.append(trace)
            if "long" in trace["outcome"]:
                # Too long to record. The real function still runs on this input: a failure there
                # is a failure; otherwise this path stays unexplored and nothing is proved.
                real = tracer.run(values, plain=True)["outcome"]
                if "fail" in real:
                    failures.append({"inputs": named(values), "outcome": real.get("detail") or real["fail"],
                                     "evidence": "the real function was run on this input and failed"})
                    break
                open_reasons.append("a run was too long to trace")
                paths += 1
                continue
            if "unsupported" in trace["outcome"]:
                why = trace["outcome"]["unsupported"]
                return {"function": name, "status": "unsupported", "inputs": named(values),
                        "reason": why if why.startswith("the ") else "the function uses " + why}
            try:
                path = Path(trace, inputs, keys, contracts)
                relied.update(path.called)
            except (KeyError, z3.Z3Exception) as e:
                return {"function": name, "status": "unsupported", "reason": "a trace that cannot be replayed: %s" % e}
            wrote = wrote or bool(trace["outcome"].get("written"))
            if trace["outcome"].get("written") and ensures and "final" not in trace["outcome"]:
                return {"function": name, "status": "unsupported", "inputs": named(values),
                        "reason": "the function changes a list or dict argument; ensures clauses over "
                                  "changed arguments are outside this version"}
            sig = path.signature
            paths += 1
            lines.update(tag[1] for tag in sig if tag[0] == "br" and tag[1])
            if expected is not None and sig[:len(expected)] != expected and not path.called:
                # (with a call cut by contract the prediction is only as good as the contract; a
                # branch that is never reached stays open and is reported as such below)
                open_reasons.append("a run did not follow the path the solver predicted")
            real = tracer.run(values, plain=True)["outcome"]
            outside = str(trace["outcome"].get("fail", "")).startswith("call to ")
            if outside:
                failures.append({"inputs": named(values), "outcome": trace["outcome"]["fail"],
                                 "line": trace["outcome"].get("line") or None,
                                 "evidence": "the real function was run on this input and made that call"})
                break
            if concrete(real, python) != concrete(trace["outcome"], python):
                if "fail" in real and "fail" in trace["outcome"] and not raises and real.get("line") not in raise_lines:
                    # both fail, the tracer in another way: what counts is the real function
                    failures.append({"inputs": named(values), "outcome": real["fail"], "line": real.get("line") or None,
                                     "evidence": "the real function was run on this input and failed"})
                    break
                return {"function": name, "status": "inconclusive", "inputs": named(values),
                        "reason": "the traced and the untraced run disagree: the tracer does not describe this function"}
            if "fail" in trace["outcome"]:
                kind, at = trace["outcome"]["fail"], trace["outcome"].get("line") or None
                allowed = False
                was = kind              # `raises ValueError` also speaks of the classes that extend it, as `except` does
                kind = next((k for k in [kind] + trace["outcome"].get("extends", []) if k in raises), kind)
                if kind in raises:
                    text_, cond = raises[kind]
                    last = path.segments[-1]
                    try:
                        assume_ = [] if last.assume_env is None else assumed(last.start, last.assume_env)
                        r, _ = decide(assume_ + [st["local"] for st in last.steps] + [z3.Not(z3.And(cond(env), cond.defined(env)))])
                        if r == z3.unsat:
                            allowed = True
                        else:
                            r2, bad = solve([st["exact"] for st in path.steps] + [z3.Not(cond(env))])
                            out = tracer.run(bad, plain=True)["outcome"] if r2 == z3.sat else {}
                            if out.get("fail") == was:
                                grounded = [ground(k_, v) for k_, v in zip(kinds, bad)]
                                s2 = z3.Solver()
                                s2.set("timeout", timeout_ms)
                                s2.add(cond(dict(consts, **{p: build(sh, grounded, classes) for p, sh in zip(params, shape)})))
                                if s2.check() == z3.unsat:
                                    failures.append({"inputs": named(bad), "outcome": was, "line": at,
                                                     "clause": "raises %s: %s" % (kind, text_),
                                                     "evidence": "the real function was run on this input and "
                                                                 "raised although the condition does not hold"})
                                    break
                            open_reasons.append("could not decide whether %s is raised only when '%s'" % (kind, text_))
                            allowed = True
                    except (Refused, z3.Z3Exception) as err:
                        return {"function": name, "status": "unsupported", "reason": "raises clause %s: %s" % (text_, err)}
                elif not raises and at in raise_lines and real.get("line") in raise_lines:
                    allowed = True
                    raised.add(kind)
                if not allowed:
                    failures.append({"inputs": named(values), "outcome": was, "line": at,
                                     "evidence": "the real function was run on this input and failed"})
                    break
            all_steps = path.steps
            for seg in path.segments:
                ssig = seg.signature
                for i in range(len(ssig)):
                    covered.add((seg.key, ssig[:i + 1]))
                try:
                    assume = [] if seg.assume_env is None else assumed(seg.start, seg.assume_env)
                except Exception as e:
                    return {"function": name, "status": "invalid_specification",
                            "reason": "invariant at line %s: %s" % (seg.start, str(e)[:160])}
                local = [st["local"] for st in seg.steps]
                ident = (seg.key, ssig, seg.end[0], seg.end[1] if seg.end[0] == "cut" else None)
                if ident not in done:
                    done.add(ident)
                    if seg.end[0] == "cut":
                        here = {v: k for v, (k, _) in seg.end[2].items()}
                        was = loop_locals.get(str(seg.end[1]))
                        # only what is bound every time the head is reached (a for loop's own
                        # variable is not, the first time)
                        loop_locals[str(seg.end[1])] = here if was is None else {
                            v: k for v, k in was.items() if here.get(v) == k}
                        try:
                            goals = invariant(seg.end[1], seg.end[2])
                        except Exception as e:
                            return {"function": name, "status": "invalid_specification",
                                    "reason": "invariant at line %s: %s" % (seg.end[1], str(e)[:160])}
                        for t_, goal in goals:
                            r, m = decide(assume + local + [z3.Not(goal)])
                            if r == z3.sat:
                                feedback.append({"line": seg.end[1], "invariant": t_, "problem": (
                                    "does not hold when the loop is first reached" if seg.start == "entry" else
                                    "is not kept by one pass through the loop body"),
                                    "state_before": named(values) if seg.start == "entry" else state(m, seg.assume_env),
                                    "state_after": state(m, seg.end[2])})
                            elif r != z3.unsat:
                                open_reasons.append("the solver did not decide invariant '%s'" % t_)
                                undecided.append([seg.end[1], t_])
                    elif seg.end[0] == "ret":
                        if ensures and path.result == "opaque":
                            return {"function": name, "status": "unsupported", "inputs": named(values),
                                    "reason": "the result is a dict, a set, or a list or tuple of values that are not plain; ensures clauses over "
                                              "such a result are outside this version"}
                        for text_, e in ensures:
                            try:
                                res = (NONE, NONE) if path.result is None else path.result
                                after = [{params[k]: ("list", t[view], env[params[k]][2]) for k, t in path.final.items()}
                                         for view in (0, 1)]
                                goal_env = dict(env, **dict(after[1], **{"$result": res[1]}))
                                goal, has = e(goal_env), e.defined(goal_env)
                                exact_goal = e(dict(env, **dict(after[0], **{"$result": res[0]})))
                            except (Refused, KeyError, TypeError, z3.Z3Exception) as err:
                                return {"function": name, "status": "unsupported", "reason": "clause %s: %s" % (text_, err)}
                            r, m = decide(assume + local + [z3.Not(goal)])
                            if r == z3.unsat:
                                if z3.is_true(has):
                                    continue
                                r, m = decide(assume + local + [z3.Not(has)])
                                if r == z3.unsat:
                                    continue
                                exact_has = e.defined(dict(env, **dict(after[0], **{"$result": res[0]})))
                                r2, bad = (z3.unknown, None) if r != z3.sat else solve(
                                    [st["exact"] for st in all_steps] + [z3.Not(exact_has)])
                                if r2 == z3.sat:
                                    return {"function": name, "status": "invalid_specification", "inputs": named(bad),
                                            "reason": "the clause '%s' has no value on some accepted inputs, for example "
                                                      "%s: an index outside its list or string (a negative one too), a "
                                                      "missing key or a zero divisor. State when it applies, as in "
                                                      "'len(a) > 5 ==> ...', or require it"
                                                      % (text_, json.dumps(named(bad))[:200])}
                                open_reasons.append("the solver did not decide whether '%s' always has a value" % text_)
                                continue
                            if r != z3.sat:
                                open_reasons.append("the solver did not decide '%s' on one path" % text_)
                                continue
                            r2, bad = solve([st["exact"] for st in all_steps] + [z3.Not(exact_goal)])
                            broken = False
                            if r2 == z3.sat:
                                out = tracer.run(bad, plain=True)["outcome"]
                                broken = "fail" in out
                                if not broken:
                                    grounded = [ground(kind, v) for kind, v in zip(kinds, bad)]
                                    cenv = dict(consts, **{p: build(sh, grounded, classes) for p, sh in zip(params, shape)})
                                    cenv["$old"] = dict(cenv)
                                    for k_, now in (out.get("changed") or {}).items():
                                        cenv[params[int(k_)]] = build(shape[int(k_)], [
                                            ground(kinds[i], now if i == int(k_) else v) for i, v in enumerate(bad)], classes)
                                    got = out.get("ret")
                                    plain_items = isinstance(got, list) and all(
                                        type(x) in (bool, int, str, float) for x in got)
                                    if isinstance(got, (list, dict)) and not plain_items:
                                        return {"function": name, "status": "unsupported",
                                                "reason": "the result is a list, tuple, dict or set; ensures "
                                                          "clauses over such a result are outside this version"}
                                    cenv["$result"] = (NONE if got is None else
                                                       ("items", [value(x) for x in got]) if plain_items else value(got))
                                    s2 = z3.Solver()
                                    s2.set("timeout", timeout_ms)
                                    try:
                                        s2.add(e(cenv))
                                        broken = s2.check() == z3.unsat
                                    except (Refused, z3.Z3Exception):
                                        broken = False
                                if broken:
                                    failures.append({"inputs": named(bad), "outcome": "returns %s" % json.dumps(out.get("ret")),
                                                     "clause": text_, "evidence": "the real function was run on this input"})
                            if not broken:
                                if seg.assume_env is None:
                                    open_reasons.append("a predicted violation of '%s' did not happen when run" % text_)
                                else:
                                    done.discard(ident)     # a later, longer run may reach a real violation
                                    if not any(f.get("clause") == text_ and f["line"] == seg.start for f in feedback):
                                      feedback.append({"line": seg.start, "clause": text_, "problem": (
                                        "the invariant allows a loop exit state from which the ensures clause fails; "
                                        "no real input reaching it was found, so the invariant is too weak"),
                                        "state_before": state(m, seg.assume_env)})
                for i, st in enumerate(seg.steps):
                    tag = st["tag"]
                    if tag[0] == "assume":
                        continue            # what a callee's contract gives: not a decision of this function
                    if tag[0] == "pin":
                        vals = pinned.setdefault((seg.key, ssig[:i]), set())
                        vals.add(tag[2])
                        flipped = (seg.key, ssig[:i], frozenset(vals))
                        other_local = [st["pinned"][1] != value(v) for v in vals]
                        other_exact = [st["pinned"][0] != value(v) for v in vals]
                    else:
                        flipped = (seg.key, ssig[:i] + ((tag[0], tag[1], not tag[2]),))
                        other_local, other_exact = [z3.Not(st["local"])], [z3.Not(st["exact"])]
                        if flipped in covered:
                            pending.pop(flipped, None)
                            continue
                    if flipped not in asked:
                        asked[flipped] = [decide(assume + local[:i] + other_local)[0], 0]
                    if asked[flipped][0] == z3.unsat:
                        continue
                    if asked[flipped][1] >= 4:
                        # Asked four times and never reached. For a branch the request stays
                        # pending and the result says so. For a value the function used
                        # concretely there is no such record, so one is made here: other values
                        # are possible and were not run, which is never a proof.
                        if tag[0] == "pin":
                            abandoned.add(tag[1])
                        continue
                    asked[flipped][1] += 1
                    if tag[0] != "pin":
                        pending[flipped] = (tag, seg.start)
                        if seg.assume_env is not None:
                            examples[flipped] = (assume + local[:i] + other_local, seg.assume_env)
                    r, new = solve([s_["exact"] for s_ in all_steps[:st["at"]]] + other_exact)
                    if r == z3.sat:
                        whole = sig[:st["at"]] + ((tag[0], tag[1], not tag[2]),) if tag[0] != "pin" else None
                        queue.append((new, whole, None if tag[0] == "pin" else flipped))
                    elif r != z3.unsat:
                        open_reasons.append("the solver did not decide whether a branch can go the other way")
                    elif seg.assume_env is None and tag[0] != "pin":
                        pending.pop(flipped, None)      # no loop state involved: exactly infeasible
                    elif tag[0] != "pin":
                        # Not reachable the way this run reached the loop head (the same number
                        # of turns of every earlier loop). The arguments of a state the invariant
                        # allows are a good guess at an input that gets there another way: a real
                        # run like any other, which covers whatever it covers.
                        r, new = solve(assume + local[:i] + other_local)
                        if r == z3.sat:
                            queue.append((new, None, flipped))
        queue = [q for q in queue if q[2] is None or q[2] not in covered]
        pending = {k: v for k, v in pending.items() if k not in covered}
        report = {"function": name, "paths": paths, "branch_lines": sorted(lines), "trusted": [
            tracer.trust, "the symbolic replay (ap/engine/universal.py) and Z3",
            "the function's behaviour depends only on its arguments; module-level values it reads are not "
            "changed by code outside the file"]}
        if cuts:
            report["loops_with_invariants"] = sorted(cuts)
            report["loop_locals"] = {"params": list(params), "kinds": list(kinds_in), "locals": loop_locals}
            if undecided:
                report["undecided_invariants"] = undecided
        if raised:
            report["raises_explicitly"] = sorted(raised)
        if relied:
            report["relies_on_contracts"] = sorted(relied)
        if failures:
            report.update(status="counterexample_confirmed", failures=failures)
        elif traces and all("skip" in t["outcome"] for t in traces):
            report.update(status="inconclusive", reason=(
                "no object could be made: the constructor accepted none of the values that were tried, so nothing was run"))
        elif feedback:
            report.update(status="inconclusive", feedback=feedback,
                          reason="an invariant does not do its job; see feedback")
        elif queue and not cuts:
            report.update(status="bounded_no_violation",
                          reason="%d paths were explored and none failed; more paths remain, so this is not a proof" % paths)
        elif queue or pending:
            where = sorted({str(tag[1]) for tag, _ in pending.values() if tag[1]})
            shown_state = ""
            for key, (tag, start) in sorted(pending.items(), key=lambda kv: str(kv[1])):
                if key not in examples:
                    continue
                try:        # one such state, for the reader: it plays no part in the verdict
                    r, m = decide(examples[key][0], True)
                    if r == z3.sat:
                        shown_state = ("; for example the %s outcome of line %s from the state %s at the loop at "
                                       "line %s" % ("false" if tag[2] else "true", tag[1],
                                                    json.dumps(state(m, examples[key][1]), default=str)[:400], start))
                        break
                except (Refused, z3.Z3Exception):
                    pass
            report.update(status="inconclusive", reason=(
                "some branch outcomes%s are possible from a state the invariant allows but were never executed%s. "
                "If the loop can never be in that state, add what excludes it to the invariant; otherwise no "
                "input reaching it was found" % (" at line " + ", ".join(where) if where else "", shown_state)))
        elif open_reasons:
            report.update(status="inconclusive", reason="; ".join(sorted(set(open_reasons))))
        elif abandoned:
            report.update(status="bounded_no_violation", reason=(
                "%d paths were explored and none failed, but a value that the function uses concretely%s has "
                "other possible values that were not all run, so this is not a proof"
                % (paths, " at line " + ", ".join(str(a) for a in sorted(abandoned) if a) if any(abandoned) else "")))
        elif wrote and may_alias:
            report.update(status="inconclusive", reason=(
                "every explored path holds, but the function changes a list, dict or object it was given and "
                "has several of the same type; calls in which two of them are the same object were not explored. "
                "If they are never the same, say so: 'requires: separate(a, b)'"))
        elif ["default"] in kinds_in:
            report.update(status="inconclusive", reason=(
                "every explored path holds with %s left at the default or empty; other values were not considered, so this is "
                "not a proof" % ", ".join(p for p, k in zip(params, kinds_in) if k == ["default"])))
        elif sequences:
            report.update(status="bounded_no_violation", reason=(
                "every explored path holds, but a parameter that can hold any type was tried with a few kinds of "
                "value only, so this is not a proof" if "value of any type" in sequences else
                "every explored path holds, but a %s of composite values was only tried up to length %d, so "
                "this is not a proof" % (sequences[0], SEQ)))
        elif any(classes[c]["mode"] == "init" for c in made):
            report.update(status="inconclusive", reason=(
                "every path holds for objects as their constructor builds them (%s%s); other states such an "
                "object can reach were not considered, so this is not a proof for the method in general"
                % (", ".join(sorted({c for c in made if classes[c]["mode"] == "init"})), "".join(
                    ", with the default of %s" % ", ".join(classes[c]["left"]) for c in sorted(set(made)) if classes[c].get("left")))))
        else:
            holds = "and every ensures clause holds" if ensures else "(there is no ensures clause, so nothing is said about the result)"
            report.update(status="paths_proved", reason=(
                "all %d paths of the real function were executed and replayed; no failure is "
                "possible %s, for every input" % (paths, holds)) if not cuts else (
                "every path between loop heads was executed and replayed (%d runs); each invariant holds on entry "
                "and is kept by the loop body; no failure is possible %s, for every "
                "input. Termination of the loops is not claimed" % (paths, holds)))
            if "not null" in tracer.trust:
                report["reason"] += ", provided no array argument is null"
            if not cuts and not composite and not relied:
                # what the function does, one case per path: a description of the code, not a contract
                from . import cases as cases_
                found = cases_.collect(traces, params, python)
                if found:
                    report["cases"] = cases_.lines(found, python)
            if raised:
                report["reason"] += (". Exceptions the source raises on purpose are its stated behaviour, not "
                                     "failures: " + ", ".join(sorted(raised)))
            elif raises:
                report["reason"] += ". Each declared exception is raised only under its stated condition"
        return report


VERSION = "universal-28"
SETTLED = ("model_proved", "tool_proved", "counterexample_confirmed", "invalid_specification", "vacuous", "unchecked")


def assist(text, lang, report, max_paths=60):
    """Ask the traced-execution check about every function nothing else settled. A reproduced
    failure or a path proof replaces the verdict; the earlier one is kept beside it."""
    if lang not in TRACERS or report.get("error"):
        return report
    specs = report.get("specs") or {}
    for entry in report["functions"]:
        if entry["status"] in SETTLED or entry.get("engine_note"):
            continue
        try:
            res = check(text, lang, entry["name"], specs.get(entry["name"]), max_paths)
        except Exception as e:      # a fault here never touches a verdict
            res = {"status": "inconclusive", "reason": "internal error: %s: %s" % (type(e).__name__, str(e)[:120])}
        entry["universal"] = {k: v for k, v in res.items() if k != "function"}
        if res["status"] in ("counterexample_confirmed", "paths_proved"):
            entry.setdefault("engine_status", entry["status"])
            entry.setdefault("engine_reason", entry.get("reason"))
            entry["status"] = res["status"]
            entry["reason"] = res.get("reason", "")
    return report


def main(argv=None):
    import argparse
    from . import project
    ap = argparse.ArgumentParser(prog="anyproof universal")
    ap.add_argument("file")
    ap.add_argument("functions", nargs="*")
    ap.add_argument("--max-paths", type=int, default=200)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    lang = api.LANGS.get(os.path.splitext(a.file)[1].lower())
    with open(a.file, encoding="utf-8") as fh:
        text = fh.read()
    specs = project.source_specs(text, lang)
    names = a.functions or [f["name"] for f in api.parse_source(text, lang)]
    out = [check(text, lang, n, specs.get(n), a.max_paths) for n in names]
    if a.json:
        print(json.dumps(out, indent=2))
        return 0
    for r in out:
        print("%s: %s%s" % (r["function"], r["status"], " — " + r["reason"] if r.get("reason") else ""))
        for f in r.get("failures", []):
            print("    with %s -> %s%s (%s)" % (json.dumps(f["inputs"]), f["outcome"],
                                               " breaks '%s'" % f["clause"] if f.get("clause") else "", f["evidence"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
