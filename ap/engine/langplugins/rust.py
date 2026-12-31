"""Rust: testing for what traced execution leaves open, and re-running a tool's counterexample.

Traced execution proves free functions over the integer types, `bool` and slices of integers. A
function it cannot analyse (strings, nested collections, a loop it cannot close) is run here on
generated inputs, and a counterexample proposed by a tool is run here on the real function
(`given=`).

What is run: a free function of the file whose parameters are integers (i8 to i128, u8 to u128,
isize, usize), `bool`, `f64`, `&str`, `String`, `Vec<T>`, `&[T]`, `&mut [T]`, `&Vec<T>`, arrays
`[T; N]` (N a number up to 64) and references to these, nested; and `char`, `f32`, `Option`,
tuples, `HashMap`, `BTreeMap`, enums without data and structs of the file (`rich`). A struct is
written out field by field when all its fields are public or the file has no constructor for it;
otherwise it is made by one of its constructors, followed by up to five calls of its own methods
that change it. Methods in `impl T` are run too, with `self` made in the same way; clauses read its
fields (`self.items`). A constructor or a change that panics makes no input. Generic functions,
explicit lifetimes, `impl`/`dyn` types, methods of traits, `unsafe fn` and `async fn` are not run. What is left of the file is compiled unchanged, once, with the harness appended as a module of its own
(`rustc`, one file, no cargo, output in the temporary work folder only).

Values. Generated integers are clipped to the range of the declared type (a `u8` gets 0..255),
and a list for `[T; N]` is cut or repeated to exactly N elements; the input that is reported is
the one that was run. The same is done to a `given` input.

Clauses are evaluated over a view of the values: every integer is an `i128` and every operation
on it is checked, so a clause whose arithmetic leaves i128 is not evaluated (neither failed nor
held), like one that reads an index out of range or divides by zero. The length and the index of
a string count characters (`chars()`), not bytes. Sequences and tuples are lists.

What the result means:
- `Option<T>`: for `Some(v)`, `result` is `v`. For `None` every clause that reads `result` is
  not evaluated on that case; clauses about the arguments still are. `None` is never a failure
  by itself, so a function that wrongly answers `None` is not caught by a clause about `result`.
- `Result<T, E>`: for `Ok(v)`, `result` is `v`. `Err` is the function declining the input (the
  case counts neither as a failure nor as a pass) only if no clause of the contract reads
  `result`; if one does, `Err` breaks that clause and is reported as the failure. Inputs for
  which `Err` is intended belong in `requires`.

Panics. The harness is built with `-C overflow-checks=on -C debug-assertions=on`: arithmetic
overflow panics, as it does in a debug build, and is counted as a failure "as in a debug build"
(a release build would wrap silently). Every panic is caught per case and is a failure: index
out of bounds, overflow, division by zero, `unwrap` on `None`, `unreachable!`, a failed
`assert!`, an explicit `panic!`. The one exception, kept narrow because Rust has no exception
types to tell declining from failing: a panic raised at a line of the file itself whose message
starts with "invalid argument" or "precondition" (any letter case) is the function declining the
input, e.g. `assert!(n > 0, "precondition: n > 0")`.

A stack overflow stops the process and cannot be caught. The cases therefore run in a child
process that logs each case before the call; when the child dies inside a call, that case is
run again alone, and only if it dies again is it the failure. Every other failure is confirmed
the same way. An allocation the harness's memory limit (4 GB) refuses is not a failure.

The function is cut out with everything it can reach (`needed`). Not run: one that reaches `std::fs|io|net|process|env|time|thread|sync` (and the like),
`extern`, `unsafe`, `static mut` or a static with interior mutability, `rand`, a macro defined
in the file, `mod name;` (another file), compile-time file or environment reads, or its own
`fn main`. `HashMap` and `HashSet` are run although their iteration order differs from process
to process: a result that depends on it can differ between runs.
"""
import ast
import json
import os
import re

from ..langtest import Language, Unreadable, make as langtest_make

INTS = {"i8": (-2 ** 7, 2 ** 7 - 1), "i16": (-2 ** 15, 2 ** 15 - 1), "i32": (-2 ** 31, 2 ** 31 - 1),
        "i64": (-2 ** 63, 2 ** 63 - 1), "i128": (-2 ** 127, 2 ** 127 - 1), "isize": (-2 ** 63, 2 ** 63 - 1),
        "u8": (0, 2 ** 8 - 1), "u16": (0, 2 ** 16 - 1), "u32": (0, 2 ** 32 - 1), "u64": (0, 2 ** 64 - 1),
        "u128": (0, 2 ** 128 - 1), "usize": (0, 2 ** 64 - 1)}
CHUNK = 25
WANTED = 200
SECONDS = 30        # the harness stops its child, saying on which input, before the core's limit
STACK_MB = 16
MAX_ARRAY = 64
KEYWORDS = set("as break const continue crate else enum extern false fn for if impl in let loop match mod move mut pub ref "
               "return self Self static struct super trait true type unsafe use where while async await dyn abstract become "
               "box do final macro override priv typeof unsized virtual yield try gen union".split())
SHOWN_ERRORS = set(INTS) | {"String", "&str", "&'staticstr", "bool", "char", "()", "f64", "f32"}
RICH = ("char", "f32", "opt", "tup", "map", "enum", "rec", "made")
OUTSIDE = r"fs|io|net|process|env|time|thread|sync|os|ffi|alloc|arch|panic|task|future|intrinsics|ptr|hint|backtrace|simd"


def split_top(text):
    """The parts between commas that are not inside brackets."""
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in "([<":
            depth += 1
        elif ch in ")]>":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]


def declared(text):
    """{name: {...}} of the file's own types without type parameters: a struct with its fields and whether all are public, an
    enum with its variants, and for each the constructors and the methods that change it, from its own `impl` blocks."""
    from .. import front_ts
    F, tx = front_ts.F, front_ts.tx
    out = {}
    root = front_ts.parser("rust").parse(text.encode()).root_node
    for n in root.children:
        if n.type not in ("struct_item", "enum_item") or F(n, "type_parameters") is not None:
            continue
        body, name = F(n, "body"), tx(F(n, "name"))
        kids = [c for c in body.children if c.is_named and c.type not in COMMENTS + ("attribute_item",)] if body is not None else []
        d = {"name": name, "fields": None, "variants": None, "open": True, "make": [], "change": []}
        if n.type == "enum_item":
            if kids and all(c.type == "enum_variant" and F(c, "body") is None for c in kids):
                d["variants"] = [tx(F(c, "name")) for c in kids]
        elif body is None:
            d.update(fields=[], tuple=False, unit=True)
        elif body.type == "field_declaration_list":
            d.update(fields=[(tx(F(c, "name")), tx(F(c, "type"))) for c in kids if c.type == "field_declaration"], tuple=False,
                     open=all(any(x.type == "visibility_modifier" for x in c.children) for c in kids if c.type == "field_declaration"))
        else:
            seen, fields, shown = False, [], True
            for c in kids:
                if c.type == "visibility_modifier":
                    seen = True
                    continue
                fields.append((str(len(fields)), tx(c)))
                shown, seen = shown and seen, False
            d.update(fields=fields, tuple=True, open=shown)
        out[name] = d
    for n, owner, f in methods(root):
        d = out.get(owner)
        if d is None or f["why"]:
            continue
        ret = re.sub(r"\s+", "", re.sub(r"\bSelf\b", owner, f["ret"] or ""))
        if not f["self"] and re.fullmatch(r"(?:Option<%s>|(?:io::|std::io::|fmt::)?Result<%s(?:,.*)?>|%s)" % ((re.escape(owner),) * 3), ret):
            d["make"].append(dict(f, sure=ret == owner))
        elif f["self"] == "&mut self":
            d["change"].append(f)
    return out


def methods(root):
    """(node, type, {"name", "self", "params", "ret", "why"}) of the methods in `impl T { ... }` for a type without parameters."""
    from .. import front_ts
    F, tx = front_ts.F, front_ts.tx
    for n in root.children:
        if n.type != "impl_item" or F(n, "trait") is not None or F(n, "type_parameters") is not None or F(n, "type").type != "type_identifier":
            continue
        for m in F(n, "body").children if F(n, "body") is not None else []:
            if m.type != "function_item":
                continue
            me, params = None, []
            for p in front_ts.named(F(m, "parameters")):
                if p.type == "self_parameter":
                    me = " ".join(tx(p).replace("& ", "&").split())
                elif p.type == "parameter":
                    q = F(p, "pattern")
                    params.append((tx(q), tx(F(p, "type"))) if q is not None and q.type == "identifier" else (tx(p)[:30], None))
                elif p.type not in COMMENTS + ("attribute_item",):
                    params.append((tx(p)[:30], None))
            ret = F(m, "return_type")
            yield m, tx(F(n, "type")), {"name": tx(F(m, "name")), "self": me, "params": params, "ret": tx(ret) if ret is not None else None,
                                         "why": unusable(m)}


def unusable(n):
    from .. import front_ts
    mods = " ".join(front_ts.tx(c) for c in n.children if c.type == "function_modifiers").split()
    if front_ts.F(n, "type_parameters") is not None:
        return "a type or lifetime parameter"
    for word, why in (("unsafe", "an unsafe function"), ("async", "an async function"), ("extern", "a function with a foreign calling convention")):
        if word in mods:
            return why


def rich(text, types, depth=0):
    """Like `parse_type`, and besides: `char`, `f32`, options, tuples, maps and the file's own types. The base is then ("char",),
    ("f32",), ("opt", type), ("tup", types), ("map", name, key, value), ("enum", name, variants), ("rec", name, [(field, type)],
    tuple-like) or ("made", name, constructors, changes), where the last two are lists of (name, sure, types)."""
    t = " ".join((text or "").split())
    if not t or depth > 4:
        return None
    plain = parse_type(t, depth > 0)
    if plain:
        return plain
    again = lambda x: rich(x, types, depth + 1)
    m = re.match(r"^&\s*(?:'(?:static|_)\s*)?(mut\b\s*)?(.*)$", t)
    if m:
        if depth:
            return None
        mode, inner = "mut" if m.group(1) else "ref", m.group(2).strip()
        if re.match(r"^\[[^;]*\]$", inner):
            el = again(inner[1:-1])
            return (mode, ("slice", el)) if el else None
        got = rich(inner, types, depth)
        return (mode, got[1]) if got and got[0] == "own" else None
    own = lambda base: ("own", base)
    if t in ("char", "f32"):
        return own((t,))
    if t.startswith("(") and t.endswith(")") and t != "()":
        parts = [again(x) for x in split_top(t[1:-1])]
        return own(("tup", parts)) if 2 <= len(parts) <= 4 and all(parts) else None
    m = re.match(r"^\[(.*);\s*(\d+)(?:usize)?\s*\]$", t)
    if m and int(m.group(2)) <= MAX_ARRAY:
        el = again(m.group(1))
        return own(("array", el, int(m.group(2)))) if el else None
    m = re.match(r"^(?:std::\w+::)?(Vec|Option|HashMap|BTreeMap)\s*<(.*)>$", t)
    if m:
        parts = [again(x) for x in split_top(m.group(2))]
        if not all(parts) or len(parts) != (2 if m.group(1).endswith("Map") else 1):
            return None
        if len(parts) == 2:
            return own(("map", m.group(1), parts[0], parts[1])) if parts[0][1][0] in ("int", "bool", "str", "char") else None
        return own(("vec" if m.group(1) == "Vec" else "opt", parts[0]))
    d = types.get(t)
    if not d:
        return None
    if d["variants"]:
        return own(("enum", t, d["variants"]))
    if d["fields"] is not None and (d["open"] or not d["make"]):        # nothing in the file says that some values are not meant
        fields = [(f, rich(k, types, depth + 1)) for f, k in d["fields"]]
        return own(("rec", t, fields, d["tuple"])) if all(k for _, k in fields) else None
    made = lambda f: (f["name"], f.get("sure", True), [rich(re.sub(r"\bSelf\b", t, k or ""), types, 3) for _, k in f["params"]])
    ways = [x for x in map(made, sorted(d["make"], key=lambda f: f["name"] != "new")) if all(x[2])][:3]
    return own(("made", t, ways, [x for x in map(made, d["change"]) if all(x[2])][:6])) if ways else None


def has_rich(tree):
    return tree[1][0] in RICH or any(has_rich(x) for x in tree[1][1:] if isinstance(x, (tuple, list)) and len(x) == 2 and x[0] in ("own", "ref", "mut"))


def invent(tree, rng, pool):
    """A value for a tree; `shape` fits it to the declared type afterwards."""
    base = tree[1]
    k, again = base[0], lambda t: invent(t, rng, pool)
    if k in ("int", "bool", "str"):
        return langtest_make(k, rng, pool)
    if k in ("float", "f32"):
        return langtest_make("float", rng, pool)
    if k == "char":
        return rng.choice("ab0 9A-z.") if rng.random() < 0.9 else "\u00e9"
    if k in ("vec", "slice", "array"):
        return [again(base[1]) for _ in range(rng.choice((0, 1, 1, 2, 3, 4, 5)))]
    if k == "opt":
        return None if rng.random() < 0.25 else again(base[1])
    if k == "tup":
        return [again(t) for t in base[1]]
    if k == "map":
        out = []
        for _ in range(rng.choice((0, 1, 2, 3, 4))):
            key = again(base[2])
            if all(key != q for q, _ in out):
                out.append([key, again(base[3])])
        return out
    if k == "enum":
        return rng.choice(base[2])
    if k == "rec":
        return {f: again(t) for f, t in base[2]}
    name, sure, args = rng.choice(base[2][:1] * 2 + base[2])
    calls = [rng.choice(base[3]) for _ in range(rng.choice((0, 1, 2, 3, 5)))] if base[3] else []
    return {"%s::%s" % (base[1], name): [again(t) for t in args], "then": [[c[0]] + [again(t) for t in c[2]] for c in calls]}


def parse_type(text, element=False):
    """A parameter type as (mode, base): mode is "own", "ref" or "mut"; base is ("int", name),
    ("bool",), ("float",), ("str", "String" or "str"), ("vec", element), ("slice", element) or
    ("array", element, n). None for a type no value is made for."""
    t = (text or "").strip()
    m = re.match(r"^&\s*(?:'(?:static|_)\s*)?(mut\b\s*)?(.*)$", t, re.S)
    if m:
        mode, inner = ("mut" if m.group(1) else "ref"), m.group(2).strip()
        if inner == "str":
            return ("ref", ("str", "str")) if mode == "ref" else None
        if element:
            return None             # inside a collection only `&str` is a reference
        if re.match(r"^\[[^;]*\]$", inner, re.S):
            el = parse_type(inner[1:-1], True)
            return (mode, ("slice", el)) if el else None
        base = parse_base(inner)
        return (mode, base) if base else None
    base = parse_base(t)
    return ("own", base) if base else None


def parse_base(t):
    t = t.strip()
    if t in INTS:
        return ("int", t)
    if t == "bool":
        return ("bool",)
    if t == "f64":
        return ("float",)
    if t in ("String", "std::string::String"):
        return ("str", "String")
    m = re.match(r"^(?:std::vec::)?Vec\s*<(.*)>$", t, re.S)
    if m:
        el = parse_type(m.group(1), True)
        return ("vec", el) if el else None
    m = re.match(r"^\[(.*);\s*(\d+)(?:usize)?\s*\]$", t, re.S)
    if m and int(m.group(2)) <= MAX_ARRAY:
        el = parse_type(m.group(1), True)
        return ("array", el, int(m.group(2))) if el else None
    return None


def kind_of(tree):
    if tree is None:
        return None
    base = tree[1]
    if base[0] in ("vec", "slice", "array"):
        return "list:" + kind_of(base[1])
    return base[0]


def store(tree, top=True):
    """The type of the owned value the harness keeps for a parameter (or an element)."""
    mode, base = tree
    if base[0] == "int":
        return base[1]
    if base[0] == "bool":
        return "bool"
    if base[0] == "float":
        return "f64"
    if base[0] == "str":
        return "String" if top or base[1] == "String" else "&'static str"
    if base[0] in ("char", "f32"):
        return base[0]
    if base[0] == "opt":
        return "Option<%s>" % store(base[1], False)
    if base[0] == "tup":
        return "(%s)" % ", ".join(store(t, False) for t in base[1])
    if base[0] == "map":
        return "std::collections::%s<%s, %s>" % (base[1], store(base[2], False), store(base[3], False))
    if base[0] in ("enum", "rec", "made"):
        return "super::" + base[1]
    if base[0] == "array":
        return "[%s; %d]" % (store(base[1], False), base[2])
    return "Vec<%s>" % store(base[1], False)


def passed(tree, name, at=0):
    """How the owned value is handed to the function. One of a type that may have no `clone` is made a second time."""
    mode, base = tree
    if mode == "own" and has_rich(tree):
        return "ap_case(ap_i).%d" % at
    if mode == "own":
        return "%s.clone()" % name
    if base[0] == "str" and base[1] == "str":
        return "%s.as_str()" % name
    if base[0] == "slice":
        return "&%s%s[..]" % ("mut " if mode == "mut" else "", name)
    return "&%s%s" % ("mut " if mode == "mut" else "", name)


def blank(base):
    if base[0] in RICH:
        raise Unreadable("an array of a type without a plain first value")
    return {"int": 0, "bool": False, "float": 0.0, "str": ""}.get(base[0], [blank(base[1][1])] * base[2] if base[0] == "array" else [])


def shape(v, tree):
    """`v` as a value of the declared type: integers clipped to the type, an array made exactly N long."""
    base = tree[1]
    if base[0] == "int":
        if isinstance(v, bool) or not isinstance(v, int):
            raise Unreadable("a value that is not an integer where %s is declared" % base[1])
        lo, hi = INTS[base[1]]
        return max(lo, min(hi, v))
    if base[0] == "bool":
        if not isinstance(v, bool):
            raise Unreadable("a value that is not a boolean where bool is declared")
        return v
    if base[0] == "float":
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            raise Unreadable("a value that is not a number where f64 is declared")
        return float(v)
    if base[0] == "str":
        if not isinstance(v, str):
            raise Unreadable("a value that is not a string where a string is declared")
        return v
    if base[0] in RICH:
        return shape_rich(v, base)
    if not isinstance(v, (list, tuple)):
        raise Unreadable("a value that is not a list where a sequence is declared")
    items = [shape(x, base[1]) for x in v]
    if base[0] == "array":
        n = base[2]
        items = (items * (n // len(items) + 1))[:n] if items else [blank(base[1][1]) for _ in range(n)]
    return items


def shape_rich(v, base):
    k, wrong = base[0], Unreadable("a value of another form than %s" % base[0])
    if k == "f32":
        return shape(v, ("own", ("float",)))
    if k == "char":
        if not isinstance(v, str) or len(v) != 1:
            raise wrong
        return v
    if k == "opt":
        return None if v is None else shape(v, base[1])
    if k == "enum":
        if v not in base[2]:
            raise wrong
        return v
    if k == "rec":
        if not isinstance(v, dict) or set(v) != {f for f, _ in base[2]}:
            raise wrong
        return {f: shape(v[f], t) for f, t in base[2]}
    if k == "made":
        way = next(((n, a) for n, _, a in base[2] if isinstance(v, dict) and "%s::%s" % (base[1], n) in v), None)
        if way is None:
            raise wrong
        key, steps = "%s::%s" % (base[1], way[0]), {n: a for n, _, a in base[3]}
        if len(v[key]) != len(way[1]) or any(c[0] not in steps or len(c) - 1 != len(steps[c[0]]) for c in v.get("then", [])):
            raise wrong
        return {key: [shape(x, t) for x, t in zip(v[key], way[1])],
                "then": [[c[0]] + [shape(x, t) for x, t in zip(c[1:], steps[c[0]])] for c in v.get("then", [])]}
    if not isinstance(v, (list, tuple)):
        raise wrong
    if k == "tup":
        if len(v) != len(base[1]):
            raise wrong
        return [shape(x, t) for x, t in zip(v, base[1])]
    out = []
    for key, x in v:                # clipping can make two keys one: the last one counts, as in the map
        key = shape(key, base[2])
        out = [q for q in out if q[0] != key] + [[key, shape(x, base[3])]]
    return out


def value_rich(v, base):
    k, one = base[0], lambda x, t: value(x, t, False)
    if k == "f32":
        return "(%s as f32)" % float_literal(v)
    if k == "char":
        return "'%s'" % ("\\'" if v == "'" else '"' if v == '"' else string_literal(v)[1:-1])
    if k == "opt":
        return "None" if v is None else "Some(%s)" % one(v, base[1])
    if k == "tup":
        return "(%s)" % ", ".join(one(x, t) for x, t in zip(v, base[1]))
    if k == "map":
        return "std::collections::%s::from([%s])" % (base[1], ", ".join("(%s, %s)" % (one(a, base[2]), one(b, base[3])) for a, b in v))
    if k == "enum":
        return "super::%s::%s" % (base[1], v)
    if k == "rec":
        return "super::%s { %s }" % (base[1], ", ".join("%s: %s" % (f, one(v[f], t)) for f, t in base[2]))
    # by the type's own constructor, as another module would, and then some of its own changes
    given = lambda xs, ts: ", ".join(lent(one(x, t) if t[1][0] != "str" else value(x, t), t) for x, t in zip(xs, ts))
    name, sure, args = next(w for w in base[2] if "%s::%s" % (base[1], w[0]) in v)
    steps = {n: a for n, _, a in base[3]}
    return "{ let mut ap_x = super::%s::%s(%s)%s; %sap_x }" % (
        base[1], name, given(v["%s::%s" % (base[1], name)], args), "" if sure else ".into_iter().next().unwrap()",
        "".join("let _ = ap_x.%s(%s); " % (c[0], given(c[1:], steps[c[0]])) for c in v["then"]))


def lent(text, tree):
    """A freshly made value as an argument."""
    mode, base = tree
    if mode == "own":
        return text
    if base[0] == "str" and base[1] == "str":
        return "(%s).as_str()" % text
    return "&%s%s%s" % ("mut " if mode == "mut" else "", text, "[..]" if base[0] == "slice" else "")


def string_literal(v):
    out = []
    for ch in v:
        if ch in '\\"':
            out.append("\\" + ch)
        elif 0x20 <= ord(ch) <= 0x7e:
            out.append(ch)
        elif 0xd800 <= ord(ch) <= 0xdfff:
            raise Unreadable("a string with half of a surrogate pair, which no Rust string holds")
        else:
            out.append("\\u{%x}" % ord(ch))
    return '"%s"' % "".join(out)


def float_literal(v):
    if v != v:
        return "f64::NAN"
    if v in (float("inf"), float("-inf")):
        return "f64::INFINITY" if v > 0 else "f64::NEG_INFINITY"
    text = repr(float(v))
    return "%sf64" % text if not text.startswith("-") else "(%sf64)" % text


def value(v, tree, top=True):
    """The Rust expression of the owned value (already shaped)."""
    base = tree[1]
    if base[0] == "int":
        return "%d%s" % (v, base[1]) if v >= 0 else "(%d%s)" % (v, base[1])
    if base[0] == "bool":
        return "true" if v else "false"
    if base[0] == "float":
        return float_literal(v)
    if base[0] == "str":
        return "String::from(%s)" % string_literal(v) if top or base[1] == "String" else string_literal(v)
    if base[0] in RICH:
        return value_rich(v, base)
    items = ", ".join(value(x, base[1], False) for x in v)
    return "[%s]" % items if base[0] == "array" else "vec![%s]" % items


def views_of(types):
    """The clause view of the file's own types: a struct by its fields, anything else only by how it is shown."""
    out = ""
    for name, d in types.items():
        if d["fields"] is not None:
            rows = ", ".join('("%s", %s)' % (f, "self.%s.ap_view()" % f if viewable(k, types) else 'ApV::X(String::from("\\"..\\""))') for f, k in d["fields"])
            body = "ApV::M(vec![%s])" % rows
        elif d["variants"]:
            body = "ApV::X(String::from(match self { %s }))" % ", ".join('super::%s::%s => "\\"%s\\""' % (name, v, v) for v in d["variants"])
        else:
            body = 'ApV::X(String::from("\\"%s\\""))' % name
        out += "    impl ApView for super::%s { fn ap_view(&self) -> ApV { %s } }\n" % (name, body)
    return out


def viewable(t, types=()):
    """Whether a value of this (result) type has a clause view."""
    t = t.strip()
    if t in types:
        return True
    m = re.match(r"^&\s*(?:'\w+\s*)?(?:mut\b\s*)?(.*)$", t, re.S)
    if m:
        return viewable(m.group(1), types)
    if t in INTS or t in ("bool", "f64", "f32", "char", "str", "String"):
        return True
    m = re.match(r"^(?:Vec|Box)\s*<(.*)>$", t, re.S)
    if m:
        return viewable(m.group(1), types)
    m = re.match(r"^\[(.*?)(?:;[^;\]]*)?\]$", t, re.S)
    if m:
        return viewable(m.group(1), types)
    if t.startswith("(") and t.endswith(")") and t != "()":
        parts = split_top(t[1:-1])
        return 2 <= len(parts) <= 4 and all(viewable(p, types) for p in parts)
    return False


def result_tree(text, types=()):
    """("unit",), ("val",), ("opaque",), ("option", inner) or ("result", inner, error type text)."""
    t = (text or "()").strip()
    if t == "()":
        return ("unit",)
    m = re.match(r"^(?:std::option::)?Option\s*<(.*)>$", t, re.S)
    if m:
        return ("option", result_tree(m.group(1), types))
    m = re.match(r"^(?:std::result::)?Result\s*<(.*)>$", t, re.S)
    if m:
        parts = split_top(m.group(1))
        if len(parts) == 2:
            return ("result", result_tree(parts[0], types), re.sub(r"\s+", "", parts[1]))
        return ("opaque",)
    return ("val",) if viewable(t, types) else ("opaque",)


def readable(tree):
    return tree[0] == "val" or (tree[0] in ("option", "result") and readable(tree[1]))


def taken(var, tree, depth=0):
    """The Rust expression that turns the returned value `var` into an ApR."""
    if tree[0] == "unit":
        return "ApR::Unit"
    if tree[0] == "opaque":
        return "ApR::Opaque"
    if tree[0] == "val":
        return "ApR::Val(ap_view(&%s))" % var
    inner = "ap_v%d" % depth
    if tree[0] == "option":
        return "match &%s { Some(%s) => %s, None => ApR::Absent }" % (var, inner, taken(inner, tree[1], depth + 1))
    shown = 'format!("{:?}", ap_e%d)' % depth if tree[2] in SHOWN_ERRORS else 'String::from("..")'
    return "match &%s { Ok(%s) => %s, Err(ap_e%d) => ApR::Failed(%s) }" % (var, inner, taken(inner, tree[1], depth + 1), depth, shown)


HELPERS = r"""
    use std::cmp::Ordering;
    use std::io::Write;

    #[derive(Clone, Debug)]
    pub enum ApV { I(i128), B(bool), F(f64), S(String), L(Vec<ApV>), M(Vec<(&'static str, ApV)>), X(String), N }
    pub struct ApNo;
    pub enum ApR { Val(ApV), Unit, Opaque, Absent, Failed(String) }
    type ApT = Result<ApV, ApNo>;

    pub trait ApView { fn ap_view(&self) -> ApV; }
    macro_rules! ap_ints { ($($t:ty),*) => { $(impl ApView for $t {
        fn ap_view(&self) -> ApV { match i128::try_from(*self) { Ok(v) => ApV::I(v), Err(_) => ApV::N } } })* } }
    ap_ints!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
    impl ApView for bool { fn ap_view(&self) -> ApV { ApV::B(*self) } }
    impl ApView for f64 { fn ap_view(&self) -> ApV { ApV::F(*self) } }
    impl ApView for f32 { fn ap_view(&self) -> ApV { ApV::F(*self as f64) } }
    impl ApView for char { fn ap_view(&self) -> ApV { ApV::S(self.to_string()) } }
    impl ApView for str { fn ap_view(&self) -> ApV { ApV::S(self.to_string()) } }
    impl ApView for String { fn ap_view(&self) -> ApV { ApV::S(self.clone()) } }
    impl<T: ApView> ApView for [T] { fn ap_view(&self) -> ApV { ApV::L(self.iter().map(|x| x.ap_view()).collect()) } }
    impl<T: ApView> ApView for Vec<T> { fn ap_view(&self) -> ApV { ApV::L(self.iter().map(|x| x.ap_view()).collect()) } }
    impl<T: ApView, const N: usize> ApView for [T; N] { fn ap_view(&self) -> ApV { ApV::L(self.iter().map(|x| x.ap_view()).collect()) } }
    impl<T: ApView + ?Sized> ApView for &T { fn ap_view(&self) -> ApV { (**self).ap_view() } }
    impl<T: ApView + ?Sized> ApView for &mut T { fn ap_view(&self) -> ApV { (**self).ap_view() } }
    impl<T: ApView + ?Sized> ApView for Box<T> { fn ap_view(&self) -> ApV { (**self).ap_view() } }
    impl<A: ApView, B: ApView> ApView for (A, B) { fn ap_view(&self) -> ApV { ApV::L(vec![self.0.ap_view(), self.1.ap_view()]) } }
    impl<A: ApView, B: ApView, C: ApView> ApView for (A, B, C) {
        fn ap_view(&self) -> ApV { ApV::L(vec![self.0.ap_view(), self.1.ap_view(), self.2.ap_view()]) } }
    impl<A: ApView, B: ApView, C: ApView, D: ApView> ApView for (A, B, C, D) {
        fn ap_view(&self) -> ApV { ApV::L(vec![self.0.ap_view(), self.1.ap_view(), self.2.ap_view(), self.3.ap_view()]) } }
    impl<T: ApView> ApView for Option<T> { fn ap_view(&self) -> ApV { match self { Some(x) => x.ap_view(), None => ApV::X(String::from("null")) } } }
    impl<K: ApView, V: ApView> ApView for std::collections::HashMap<K, V> { fn ap_view(&self) -> ApV { ap_pairs(self.iter()) } }
    impl<K: ApView, V: ApView> ApView for std::collections::BTreeMap<K, V> { fn ap_view(&self) -> ApV { ap_pairs(self.iter()) } }
    fn ap_pairs<'a, K: ApView + 'a, V: ApView + 'a>(it: impl Iterator<Item = (&'a K, &'a V)>) -> ApV {
        ApV::X(ap_show(&ApV::L(it.map(|(k, v)| ApV::L(vec![k.ap_view(), v.ap_view()])).collect()))) }
    fn ap_field(v: &ApV, name: &str) -> ApT {
        match v { ApV::M(x) => x.iter().find(|(k, _)| *k == name).map(|(_, v)| v.clone()).ok_or(ApNo), _ => Err(ApNo) } }
    pub fn ap_view<T: ApView + ?Sized>(x: &T) -> ApV { x.ap_view() }

    fn ap_b(x: &ApV) -> Result<bool, ApNo> { match x { ApV::B(b) => Ok(*b), _ => Err(ApNo) } }
    fn ap_f(x: &ApV) -> Result<f64, ApNo> { match x { ApV::I(i) => Ok(*i as f64), ApV::F(f) => Ok(*f), _ => Err(ApNo) } }
    // the exact order of an integer and a float
    fn ap_cmp_if(i: i128, f: f64) -> Option<Ordering> {
        if f.is_nan() { return None; }
        if f >= 1.7014118346046923e38 { return Some(Ordering::Less); }
        if f < -1.7014118346046923e38 { return Some(Ordering::Greater); }
        let fl = f.floor();
        match i.cmp(&(fl as i128)) {
            Ordering::Equal => if f > fl { Some(Ordering::Less) } else { Some(Ordering::Equal) },
            o => Some(o),
        }
    }
    fn ap_cmp(a: &ApV, b: &ApV) -> Result<Option<Ordering>, ApNo> {
        match (a, b) {
            (ApV::I(x), ApV::I(y)) => Ok(Some(x.cmp(y))),
            (ApV::F(x), ApV::F(y)) => Ok(x.partial_cmp(y)),
            (ApV::I(x), ApV::F(y)) => Ok(ap_cmp_if(*x, *y)),
            (ApV::F(x), ApV::I(y)) => Ok(ap_cmp_if(*y, *x).map(|o| o.reverse())),
            (ApV::S(x), ApV::S(y)) => Ok(Some(x.cmp(y))),
            _ => Err(ApNo),
        }
    }
    fn ap_lt(a: &ApV, b: &ApV) -> Result<bool, ApNo> { Ok(ap_cmp(a, b)? == Some(Ordering::Less)) }
    fn ap_le(a: &ApV, b: &ApV) -> Result<bool, ApNo> { Ok(matches!(ap_cmp(a, b)?, Some(Ordering::Less) | Some(Ordering::Equal))) }
    fn ap_eq(a: &ApV, b: &ApV) -> Result<bool, ApNo> {
        match (a, b) {
            (ApV::N | ApV::X(_), _) | (_, ApV::N | ApV::X(_)) => Err(ApNo),
            (ApV::M(x), ApV::M(y)) => {
                if x.len() != y.len() { return Err(ApNo); }
                for k in 0..x.len() { if x[k].0 != y[k].0 { return Err(ApNo); } if !ap_eq(&x[k].1, &y[k].1)? { return Ok(false); } }
                Ok(true)
            }
            (ApV::M(_), _) | (_, ApV::M(_)) => Err(ApNo),
            (ApV::I(_) | ApV::F(_), ApV::I(_) | ApV::F(_)) => Ok(ap_cmp(a, b)? == Some(Ordering::Equal)),
            (ApV::B(x), ApV::B(y)) => Ok(x == y),
            (ApV::S(x), ApV::S(y)) => Ok(x == y),
            (ApV::L(x), ApV::L(y)) => {
                if x.len() != y.len() { return Ok(false); }
                for k in 0..x.len() { if !ap_eq(&x[k], &y[k])? { return Ok(false); } }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
    fn ap_add(a: &ApV, b: &ApV) -> ApT {
        match (a, b) {
            (ApV::I(x), ApV::I(y)) => x.checked_add(*y).map(ApV::I).ok_or(ApNo),
            (ApV::S(x), ApV::S(y)) => Ok(ApV::S(format!("{}{}", x, y))),
            (ApV::L(x), ApV::L(y)) => Ok(ApV::L(x.iter().chain(y.iter()).cloned().collect())),
            _ => Ok(ApV::F(ap_f(a)? + ap_f(b)?)),
        }
    }
    fn ap_sub(a: &ApV, b: &ApV) -> ApT {
        match (a, b) { (ApV::I(x), ApV::I(y)) => x.checked_sub(*y).map(ApV::I).ok_or(ApNo), _ => Ok(ApV::F(ap_f(a)? - ap_f(b)?)) }
    }
    fn ap_mul(a: &ApV, b: &ApV) -> ApT {
        match (a, b) { (ApV::I(x), ApV::I(y)) => x.checked_mul(*y).map(ApV::I).ok_or(ApNo), _ => Ok(ApV::F(ap_f(a)? * ap_f(b)?)) }
    }
    fn ap_neg(a: &ApV) -> ApT { match a { ApV::I(x) => x.checked_neg().map(ApV::I).ok_or(ApNo), _ => Ok(ApV::F(-ap_f(a)?)) } }
    fn ap_abs(a: &ApV) -> ApT { match a { ApV::I(x) => x.checked_abs().map(ApV::I).ok_or(ApNo), _ => Ok(ApV::F(ap_f(a)?.abs())) } }
    fn ap_i(a: &ApV) -> Result<i128, ApNo> { match a { ApV::I(x) => Ok(*x), _ => Err(ApNo) } }
    fn ap_tdiv(a: &ApV, b: &ApV) -> ApT { ap_i(a)?.checked_div(ap_i(b)?).map(ApV::I).ok_or(ApNo) }
    fn ap_rem(a: &ApV, b: &ApV) -> ApT { ap_i(a)?.checked_rem(ap_i(b)?).map(ApV::I).ok_or(ApNo) }
    fn ap_fdiv(a: &ApV, b: &ApV) -> ApT {
        match (a, b) {
            (ApV::I(x), ApV::I(y)) => {
                let q = x.checked_div(*y).ok_or(ApNo)?;
                let r = x.checked_rem(*y).ok_or(ApNo)?;
                Ok(ApV::I(if r != 0 && ((r < 0) != (*y < 0)) { q - 1 } else { q }))
            }
            _ => { let d = ap_f(b)?; if d == 0.0 { Err(ApNo) } else { Ok(ApV::F((ap_f(a)? / d).floor())) } }
        }
    }
    fn ap_fmod(a: &ApV, b: &ApV) -> ApT { ap_sub(a, &ap_mul(b, &ap_fdiv(a, b)?)?) }
    fn ap_len(x: &ApV) -> ApT {
        match x { ApV::S(s) => Ok(ApV::I(s.chars().count() as i128)), ApV::L(l) => Ok(ApV::I(l.len() as i128)), _ => Err(ApNo) }
    }
    fn ap_at(x: &ApV, i: &ApV) -> ApT {
        let k = ap_i(i)?;
        if k < 0 { return Err(ApNo); }
        match x {
            ApV::L(l) => l.get(k as usize).cloned().ok_or(ApNo),
            ApV::S(s) => s.chars().nth(k as usize).map(|c| ApV::S(c.to_string())).ok_or(ApNo),
            _ => Err(ApNo),
        }
    }
    fn ap_all(lo: &ApV, hi: &ApV, every: bool, f: &dyn Fn(&ApV) -> Result<bool, ApNo>) -> ApT {
        let (a, b) = (ap_i(lo)?, ap_i(hi)?);
        if b.checked_sub(a).ok_or(ApNo)? > 1000000 { return Err(ApNo); }       // too many to try
        let mut k = a;
        while k < b { if f(&ApV::I(k))? != every { return Ok(ApV::B(!every)); } k += 1; }
        Ok(ApV::B(every))
    }
    fn ap_each(xs: &ApV, every: bool, f: &dyn Fn(&ApV) -> Result<bool, ApNo>) -> ApT {
        let items: Vec<ApV> = match xs {
            ApV::L(l) => l.clone(),
            ApV::S(s) => s.chars().map(|c| ApV::S(c.to_string())).collect(),
            _ => return Err(ApNo),
        };
        for x in items.iter() { if f(x)? != every { return Ok(ApV::B(!every)); } }
        Ok(ApV::B(every))
    }
    fn ap_in(a: &ApV, xs: &ApV) -> Result<bool, ApNo> {
        match (a, xs) {
            (ApV::S(x), ApV::S(s)) => Ok(s.contains(x.as_str())),
            (_, ApV::L(l)) => { for x in l.iter() { if ap_eq(a, x)? { return Ok(true); } } Ok(false) }
            _ => Err(ApNo),
        }
    }
    fn ap_pick(least: bool, xs: &[ApV]) -> ApT {
        let all: &[ApV] = match xs { [ApV::L(l)] => &l[..], _ => xs };
        let mut best = all.first().ok_or(ApNo)?;
        for x in all.iter() {
            let o = ap_cmp(x, best)?.ok_or(ApNo)?;
            if (least && o == Ordering::Less) || (!least && o == Ordering::Greater) { best = x; }
        }
        Ok(best.clone())
    }
    fn ap_t(f: &dyn Fn() -> ApT) -> bool { matches!(f(), Ok(ApV::B(true))) }
    fn ap_e(f: &dyn Fn() -> ApT) -> Option<bool> { match f() { Ok(ApV::B(b)) => Some(b), _ => None } }

    fn ap_json(s0: &str) -> String {
        let mut out = String::from("\"");
        for (n, c) in s0.chars().enumerate() {
            if n >= 300 { out.push_str("..."); break; }
            if c == '"' || c == '\\' { out.push('\\'); out.push(c); }
            else if c >= ' ' && c <= '~' { out.push(c); }
            else { let mut u = [0u16; 2]; for w in c.encode_utf16(&mut u).iter() { out.push_str(&format!("\\u{:04x}", w)); } }
        }
        out.push('"');
        out
    }
    fn ap_show(v: &ApV) -> String {
        match v {
            ApV::I(x) => x.to_string(),
            ApV::B(x) => x.to_string(),
            ApV::F(x) => format!("{:?}", x),
            ApV::S(x) => ap_json(x),
            ApV::L(x) => format!("[{}]", x.iter().map(ap_show).collect::<Vec<String>>().join(", ")),
            ApV::M(x) => format!("{{{}}}", x.iter().map(|(k, v)| format!("\"{}\": {}", k, ap_show(v))).collect::<Vec<String>>().join(", ")),
            ApV::X(x) => x.clone(),
            ApV::N => String::from("a value the clauses cannot read"),
        }
    }

    thread_local! { static AP_PANIC: std::cell::RefCell<Option<(String, String, u32)>> = std::cell::RefCell::new(None); }

    // the child: runs cases in order and logs each one, so that the parent knows where it died
    fn ap_child(start: usize, left: usize, only: bool, path: String) {
        let mut log = match std::fs::OpenOptions::new().create(true).append(true).open(&path) { Ok(f) => f, Err(_) => return };
        std::panic::set_hook(Box::new(|info| {
            let msg = if let Some(s) = info.payload().downcast_ref::<&str>() { s.to_string() }
                else if let Some(s) = info.payload().downcast_ref::<String>() { s.clone() }
                else { String::from("with a value that is not text") };
            let (file, line) = match info.location() { Some(l) => (l.file().to_string(), l.line()), None => (String::new(), 0) };
            AP_PANIC.with(|p| { let mut p = p.borrow_mut(); if p.is_none() { *p = Some((msg, file, line)); } });
        }));
        let mut passed = 0usize;
        let mut i = start;
        while i < AP_TOTAL && passed < left {
            let code = ap_one(i, &mut |s: &str| { let _ = log.write_all(s.as_bytes()); });
            if code == 1 { passed += 1; }
            if code == 3 || only { break; }
            i += 1;
        }
        let _ = log.write_all(b"END\n");
    }

    fn ap_stop(text: &str) -> ! {
        eprintln!("not tested: {}", text);
        std::process::exit(1)
    }

    // (the log as records (case, shown input, lines), whether the child finished, what it wrote to stderr)
    fn ap_spawn(mode: &str, at: usize, left: usize, round: usize, begun: std::time::Instant)
            -> (Vec<(usize, String, Vec<String>)>, bool, String) {
        let exe = match std::env::current_exe() { Ok(e) => e, Err(_) => ap_stop("the test program could not find itself") };
        let dir = exe.parent().map(|p| p.to_path_buf()).unwrap_or_default();
        let log = dir.join(format!("ap_log_{}.txt", round));
        let err = dir.join(format!("ap_err_{}.txt", round));
        let errs = match std::fs::File::create(&err) { Ok(f) => f, Err(_) => ap_stop("the test program could not write its log") };
        let child = std::process::Command::new(&exe)
            .arg(mode).arg(at.to_string()).arg(left.to_string()).arg(&log)
            .stdin(std::process::Stdio::null()).stdout(std::process::Stdio::null()).stderr(errs).spawn();
        let mut child = match child { Ok(c) => c, Err(_) => ap_stop("the test program could not start its child process") };
        let read = |p: &std::path::PathBuf| String::from_utf8_lossy(&std::fs::read(p).unwrap_or_default()).to_string();
        let records = |text: &str| {
            let mut out: Vec<(usize, String, Vec<String>)> = Vec::new();
            for row in text.lines() {
                if let Some(rest) = row.strip_prefix('#') {
                    let (n, shown) = rest.split_once(' ').unwrap_or((rest, ""));
                    if let Ok(i) = n.parse::<usize>() { out.push((i, shown.to_string(), Vec::new())); }
                } else if let Some(last) = out.last_mut() { last.2.push(row.to_string()); }
            }
            out
        };
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {
                    if begun.elapsed().as_secs() >= AP_SECONDS {
                        let _ = child.kill();
                        let _ = child.wait();
                        let got = records(&read(&log));
                        let on = got.last().map(|r| format!("; it was running on {}", r.1)).unwrap_or_default();
                        ap_stop(&format!("the function did not return within {} seconds{}", AP_SECONDS, on));
                    }
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }
                Err(_) => break,
            }
        }
        let text = read(&log);
        let done = text.lines().any(|r| r == "END");
        (records(&text), done, read(&err))
    }

    fn ap_report(ran: usize, case: usize, clause: i64, outcome: &str) -> ! {
        println!("{{\"ran\": {}, \"failure\": {{\"case\": {}, \"clause\": {}, \"outcome\": {}}}}}", ran, case, clause, outcome);
        std::process::exit(0)
    }

    pub fn ap_main() {
        let args: Vec<String> = std::env::args().collect();
        if args.len() == 5 && (args[1] == "run" || args[1] == "one") {
            let (start, left, only, path) = (args[2].parse().unwrap_or(0), args[3].parse().unwrap_or(0), args[1] == "one", args[4].clone());
            // a thread with a stack of a known size: how deep a call may nest does not depend on the machine's limit
            let t = std::thread::Builder::new().stack_size(AP_STACK).spawn(move || ap_child(start, left, only, path));
            if let Ok(t) = t { let _ = t.join(); }
            return;
        }
        let begun = std::time::Instant::now();
        let (mut start, mut ran, mut declined, mut round) = (0usize, 0usize, 0usize, 0usize);
        let mut held = vec![0usize; AP_CLAUSES];
        let mut lost = 0usize;
        while start < AP_TOTAL && ran < AP_WANTED {
            round += 1;
            if round > 400 { ap_stop("the test program stopped too often to go on"); }
            let (got, done, _) = ap_spawn("run", start, AP_WANTED - ran, round, begun);
            let mut next = start + 1;
            let mut again = !done;
            for (i, _, lines) in got.iter() {
                next = i + 1;
                if lines.first().map(|l| l.as_str()) != Some("F") { continue; }        // not run: requires
                if let Some(r) = lines.iter().find(|l| l.starts_with("R")) {
                    ran += 1;
                    for (j, w) in r.split_whitespace().skip(1).enumerate() { if j < held.len() && w == "1" { held[j] += 1; } }
                    continue;
                }
                if lines.iter().any(|l| l == "D") { declined += 1; continue; }
                if let Some(p) = lines.iter().find(|l| l.starts_with("P ")) {
                    // a failure counts only if the case fails the same way again, alone in a new process
                    let mut parts = p.splitn(3, ' ');
                    let (clause, outcome) = (parts.nth(1).unwrap_or("-1").to_string(), parts.next().unwrap_or("\"\"").to_string());
                    round += 1;
                    let (alone, _, _) = ap_spawn("one", *i, 1, round, begun);
                    let same = alone.iter().any(|r| r.2.iter().any(|l| l.starts_with(&format!("P {} ", clause))));
                    if same { ap_report(ran + 1, *i, clause.parse().unwrap_or(-1), &outcome); }
                    again = true;
                    break;
                }
                if !lines.iter().any(|l| l == "C") {
                    // the child died inside the call
                    round += 1;
                    let (alone, _, said) = ap_spawn("one", *i, 1, round, begun);
                    let died = alone.iter().any(|r| r.2.len() == 1 && r.2[0] == "F");
                    if died && !said.contains("memory allocation of") {
                        let why = if said.contains("overflowed its stack") {
                            "overflows the stack (the calls nest too deeply); the process is stopped"
                        } else { "stops the whole process (an abort, or a panic while panicking)" };
                        ap_report(ran + 1, *i, -1, &ap_json(why));
                    }
                    if died {
                        declined += 1;
                        lost += 1;
                        if lost >= 8 { ap_stop("the function asked for more memory than the test program may use (4 GB) on several generated inputs"); }
                    }
                    again = true;
                    break;
                }
                // it died while a clause was evaluated: nothing is concluded from this case
            }
            if !again { break; }
            start = next;
        }
        if ran == 0 && declined > 0 {
            println!("{{\"skipped\": \"the function declined every generated input that satisfies the requires clauses ({})\"}}", declined);
        } else {
            println!("{{\"ran\": {}, \"failure\": null, \"held\": [{}]}}", ran,
                     held.iter().map(|h| h.to_string()).collect::<Vec<String>>().join(", "));
        }
    }
"""


NAMED = ("function_item", "struct_item", "enum_item", "union_item", "type_item", "const_item", "static_item", "trait_item", "mod_item", "macro_definition")
PLAIN = r"(?:no_std|doc\s*=\s*.*|(?:doc|allow|warn|deny|forbid)\s*\([^\]]*\))"
INNER = re.compile(r"#!\[\s*(?:%s|cfg_attr\s*\(.*,\s*%s\s*\))\s*\]\s*$" % (PLAIN, PLAIN), re.S)
COMMENTS = ("line_comment", "block_comment")


def needed(text, name):
    """The file with the function, everything it can reach by name and the imports; the rest is blanked out, every line kept.
    A name in a kept item keeps every item of that name. An `impl` stays when it is about a kept type or trait, or when
    a kept item mentions one of its methods. What is left out and was needed after all makes the compiler refuse the rest:
    nothing in Rust runs before the function is called, and no item changes what another one means."""
    from .. import front_ts
    F, tx = front_ts.F, front_ts.tx
    raw = text.encode()
    root = front_ts.parser("rust").parse(raw).root_node
    if root.has_error:
        raise Unreadable("the file could not be read")
    parts, begin = [], None         # [start, end, type, names, words]
    for n in root.children:
        if n.type == "attribute_item":
            begin = n.start_byte if begin is None else begin
            continue
        if n.type in COMMENTS:
            continue
        start, begin = n.start_byte if begin is None else begin, None
        words, heads = set(), set()
        todo = [n]
        while todo:
            x = todo.pop()
            if x.type in ("identifier", "type_identifier", "field_identifier", "shorthand_field_identifier"):
                words.add(tx(x))
            elif x.type == "token_tree" or x.type == "string_literal":      # a macro's arguments, and names inside a format string
                words.update(re.findall(r"[A-Za-z_]\w*", tx(x)))
            todo += x.children
        words.update(w for a in raw[start:n.start_byte].decode().split("\n") for w in re.findall(r"[A-Za-z_]\w*", a))
        if n.type == "impl_item":
            for f in ("type", "trait"):
                heads.update(re.findall(r"[A-Za-z_]\w*", tx(F(n, f))) if F(n, f) is not None else [])
            body = F(n, "body")
            names = {tx(F(m, "name")) for m in (body.children if body is not None else []) if F(m, "name") is not None}
        elif n.type == "use_declaration":       # the names it gives: the last ones of its paths
            names = set(re.findall(r"[A-Za-z_]\w*(?!\w|\s*::)", tx(n))) | set(re.findall(r"(\w+)\s*::\s*\{\s*self\b", tx(n))) - {"use", "pub", "self", "as", "crate", "super"}
        else:
            names = {tx(F(n, "name"))} if n.type in NAMED and F(n, "name") is not None else set()
        parts.append((start, n.end_byte, n.type, names, words, heads))
    own = {x for p in parts if p[2] in NAMED for x in p[3]}
    keep, seen, more = set(), set(re.split(r"\.|::", name)), True
    while more:
        more = False
        for i, (_, _, kind, names, words, heads) in enumerate(parts):
            if i in keep or kind not in NAMED + ("impl_item", "use_declaration") or not (names & seen or heads & own & seen):
                continue
            keep.add(i)
            seen |= words
            more = True
    out = bytearray(re.sub(rb"[^\n]", b" ", raw))
    for i, (a, b, kind, names, words, _) in enumerate(parts):
        # lints, documentation and `no_std` change no result; what else is written there is kept, and judged by `refuse`
        stays = i in keep or kind == "inner_attribute_item" and not INNER.match(raw[a:b].decode())
        if kind == "use_declaration" and not stays:     # a trait of the standard library is used without its name
            said = raw[a:b].decode()
            stays = "*" in said or bool(re.match(r"(?:#\[[^\]]*\]\s*)*use\s+(?:std|core|alloc)\b", said)) and not any(re.search(r, said) for r in Rust.refuse)
        if stays:
            out[a:b] = raw[a:b]
    return out.decode()


def spelled(name):
    return "ap_me" if name == "self" else name


class Rust(Language):
    name = "rust"
    proof_elsewhere = True
    suffixes = (".rs",)
    needs = ("rustc",)
    file = "unit.rs"
    int_range = (-(2 ** 31), 2 ** 31 - 1)      # narrower and unsigned types are clipped again by `shape`
    refuse = (
        r"\b(?:std|core)\s*::\s*(?:%s)\b" % OUTSIDE,
        r"\buse\s+(?:std|core)\s*::\s*\{[^;]*?\b(?:%s)\b" % OUTSIDE,
        r"\bextern\b", r"\bunsafe\b", r"\bstatic\s+mut\b",
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?static\s+\w+\s*:[^=;]*\b(?:\w*Cell|Mutex|RwLock|Atomic\w+|Once\w*|Lazy\w*)\b",
        r"\brand\s*::", r"\buse\s+rand\b", r"\bRandomState\b", r"\bInstant\b", r"\bSystemTime\b",
        r"\bmacro_rules\s*!", r"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*;",
        r"\b(?:include|include_str|include_bytes|env|option_env|asm|global_asm|thread_local|lazy_static)\s*!",
        r"#!?\[\s*(?:path|link|no_mangle|feature|global_allocator|panic_handler|no_std|no_main|export_name|proc_macro\w*|cfg_attr)\b",
        r"\bfn\s+main\s*\(",
        r"\b(?:fn|mod|struct|enum|trait|type|const|static|union|use)\s+(?:ap_\w*|Ap[A-Z]\w*)\b",
    )

    cuts, refuse_part = True, refuse

    def alone(self, text, name, strict=True):
        return needed(text, name)

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        from .. import front_ts
        F, tx = front_ts.F, front_ts.tx
        root = front_ts.parser("rust").parse(text.encode()).root_node
        out = []
        for n in front_ts.named(root):          # the same functions as the reader that traced execution uses
            if n.type != "function_item":
                continue
            mods = " ".join(tx(c) for c in n.children if c.type == "function_modifiers").split()
            why = None
            if F(n, "type_parameters") is not None:
                why = "a type or lifetime parameter"
            elif "unsafe" in mods:
                why = "an unsafe function"
            elif "async" in mods:
                why = "an async function"
            elif "extern" in mods:
                why = "a function with a foreign calling convention"
            params = []
            for p in front_ts.named(F(n, "parameters")):
                if p.type != "parameter" or F(p, "pattern") is None or F(p, "pattern").type != "identifier":
                    params.append((re.sub(r"\s+", " ", tx(p))[:30], None))      # a pattern, `self`, a variadic
                    continue
                pname, ptype = tx(F(p, "pattern")), tx(F(p, "type"))
                if pname == "result" or pname.startswith("old_") or pname.startswith("ap_") or pname.startswith("r#"):
                    ptype = None            # the harness could not tell it from its own names
                params.append((pname, ptype))
            ret = F(n, "return_type")
            f = {"name": tx(F(n, "name")), "line": front_ts.line(n), "params": params,
                 "ret": tx(ret) if ret is not None else None}
            if why:                             # refused by the core: no values can be made for it
                f["params"] = [(why, None)] + [(p, None) for p, _ in params]
            out.append(f)
        types = declared(text)
        for n, owner, m in methods(root):
            me = {"self": owner, "mut self": owner, "&self": "&" + owner, "&mut self": "&mut " + owner}
            params = [("self", me.get(m["self"]))] if m["self"] else []
            params += [(p, None if t is None or p == "result" or re.match(r"old_|ap_|r#", p) else re.sub(r"\bSelf\b", owner, t)) for p, t in m["params"]]
            f = {"line": front_ts.line(n), "params": [(m["why"], None)] + [(p, None) for p, _ in params] if m["why"] else params,
                 "ret": re.sub(r"\bSelf\b", owner, m["ret"]) if m["ret"] else None, "call": "%s::%s" % (owner, m["name"])}
            out += [dict(f, name=owner + sep + m["name"]) for sep in (".", "::")]      # as the two readers of the report name it
        for f in out:
            trees = [None if t is None or parse_type(t) else rich(t, types) for _, t in f["params"]]
            f["kinds"] = ["rs:" + json.dumps(t) if t else None for t in trees]
        return out

    def make(self, kind, rng, pool):
        return invent(json.loads(kind[3:]), rng, pool) if kind.startswith("rs:") else langtest_make(kind, rng, pool)

    def kind(self, type_text_):
        return kind_of(parse_type(type_text_))

    # --- printing clauses: every value is an ApV, every operation is checked when it runs ----
    def literal(self, v, kind):
        if kind == "bool":
            return "ApV::B(%s)" % ("true" if v else "false")
        if kind == "int":
            if not -(2 ** 127) <= v < 2 ** 127:
                raise Unreadable("a constant outside i128")
            return "ApV::I(%di128)" % v
        if kind == "float":
            if v != v or v in (float("inf"), float("-inf")):
                raise Unreadable("a number that is not finite")
            return "ApV::F(%s)" % float_literal(v)
        if kind == "str":
            return "ApV::S(String::from(%s))" % string_literal(v)
        raise Unreadable("a constant of another kind")

    def obj(self, n, params, bound, old):
        go = lambda x: self.obj(x, params, bound, old)
        cond = lambda x: "ap_b(&%s)?" % go(x)
        if isinstance(n, ast.Constant):
            if type(n.value) in (bool, int, str, float):
                return self.literal(n.value, {bool: "bool", int: "int", str: "str", float: "float"}[type(n.value)])
            raise Unreadable("a constant of another kind")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return "%s.clone()" % n.id
            if n.id == "result":
                return "result.clone()"
            if n.id in params:
                return "%s.clone()" % (self.old_name(spelled(n.id)) if old else spelled(n.id))
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "ApV::B(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(cond(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "ApV::B(!%s)" % cond(n.operand)
            if isinstance(n.op, ast.USub):
                return "ap_neg(&%s)?" % go(n.operand)
            if isinstance(n.op, ast.UAdd):
                return go(n.operand)
        if isinstance(n, ast.BinOp):
            op = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}.get(type(n.op))
            if op:
                return "ap_%s(&%s, &%s)?" % (op, go(n.left), go(n.right))
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                form = {ast.Eq: "ap_eq(&%s, &%s)?", ast.NotEq: "!ap_eq(&%s, &%s)?", ast.Lt: "ap_lt(&%s, &%s)?",
                        ast.LtE: "ap_le(&%s, &%s)?", ast.In: "ap_in(&%s, &%s)?", ast.NotIn: "!ap_in(&%s, &%s)?"}.get(type(op))
                if form:
                    parts.append(form % (a, b))
                elif isinstance(op, ast.Gt):
                    parts.append("ap_lt(&%s, &%s)?" % (b, a))
                elif isinstance(op, ast.GtE):
                    parts.append("ap_le(&%s, &%s)?" % (b, a))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "ApV::B(%s)" % " && ".join(parts)
        if isinstance(n, ast.Attribute):
            return 'ap_field(&%s, "%s")?' % (go(n.value), n.attr)
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            return "ap_at(&%s, &%s)?" % (go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return "(if %s { %s } else { %s })" % (cond(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            closure = lambda var, body: "&|%s: &ApV| -> Result<bool, ApNo> { Ok(ap_b(&%s)?) }" % (var, body)
            if f == "len" and len(a) == 1:
                return "ap_len(&%s)?" % go(a[0])
            if f == "old" and len(a) == 1:
                return self.obj(a[0], params, bound, True)
            if f == "implies" and len(a) == 2:
                return "ApV::B(!%s || %s)" % (cond(a[0]), cond(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                var = self.variable(a[0].id)
                body = self.obj(a[3], params, bound + (var,), old)
                return "ap_all(&%s, &%s, %s, %s)?" % (go(a[1]), go(a[2]), "true" if f == "forall" else "false", closure(var, body))
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                var = self.variable(g.target.id)
                body = self.obj(a[0].elt, params, bound + (var,), old)
                every = "true" if f == "all" else "false"
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return "ap_all(&%s, &%s, %s, %s)?" % (lo, go(g.iter.args[-1]), every, closure(var, body))
                return "ap_each(&%s, %s, %s)?" % (go(g.iter), every, closure(var, body))
            if f == "abs" and len(a) == 1:
                return "ap_abs(&%s)?" % go(a[0])
            if f in ("min", "max") and a:
                return "ap_pick(%s, &[%s])?" % ("true" if f == "min" else "false", ", ".join(go(x) for x in a))
            if f in ("tdiv", "rem", "fdiv", "fmod") and len(a) == 2:
                return "ap_%s(&%s, &%s)?" % (f, go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    @staticmethod
    def variable(name):
        if (not re.match(r"^[A-Za-z_]\w*$", name) or name in KEYWORDS or name == "_" or name == "result"
                or name.startswith("ap_") or name.startswith("old_")):
            raise Unreadable("the bound name %s" % name)
        return name

    def expr(self, n, params, bound=(), old=False):
        # true only when the clause has a value and it is true; `harness` asks the same closure
        # for "no value" where that must be told apart from false
        return "ap_t(&|| -> Result<ApV, ApNo> { Ok(%s) })" % self.obj(n, params, tuple(bound), old)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        names = [p for p, _ in fn["params"]]
        types = declared(source)
        trees = [parse_type(t) or rich(t, types) for _, t in fn["params"]]
        if not all(trees):          # only from a type that was cut away
            raise Unreadable("the type of a parameter is not in the part of the file that is run")
        ret = result_tree(fn.get("ret"), types)
        bare = lambda c: re.sub(r'"(?:[^"\\]|\\.)*"', '""', c)
        about = [j for j, c in enumerate(ensures) if re.search(r"\bresult\.clone\(\)", bare(c))]
        if about and not readable(ret):
            raise Unreadable("the result type %s is not one the clauses can read" % (fn.get("ret") or "()"))
        for i, case in enumerate(cases):        # in place: the input that is reported is the one that was run
            if len(case) != len(trees):
                raise Unreadable("a case with another number of values than the function has parameters")
            cases[i] = [shape(v, t) for v, t in zip(case, trees)]
        args = ["ap_a%d" % i for i in range(len(names))]
        tuple_type = "(%s)" % "".join("%s, " % store(t) for t in trees)
        views = lambda prefix, pad: "".join("%slet %s%s = ap_view(&%s);\n" % (pad, prefix, spelled(p), a) for p, a in zip(names, args))
        checks = "".join(
            "        match ap_e%s { Some(true) => ap_held[%d] = 1, Some(false) => if ap_bad < 0 { ap_bad = %d }, None => {} }\n"
            % (c[len("ap_t"):], j, j) for j, c in enumerate(ensures))
        n = len(ensures)
        one = (
            "    // one case: 0 the requires clauses do not hold, 1 the function returned and no clause failed,\n"
            "    // 2 the function declined the input, 3 it failed. Every step is logged before the next one.\n"
            "    fn ap_one(ap_i: usize, ap_say: &mut dyn FnMut(&str)) -> u8 {\n"
            "        let (" + "".join("mut %s, " % a for a in args) + "): " + tuple_type + " = " + (
                "match std::panic::catch_unwind(|| ap_case(ap_i)) { Ok(ap_x) => ap_x, Err(_) => {\n"
                "            ap_say(&format!(\"#{} []\\nS\\n\", ap_i)); return 0; } }" if '"made"' in str(kinds) else "ap_case(ap_i)") + ";\n"
            "        ap_say(&format!(\"#{} {}\\n\", ap_i, ap_show(&ApV::L(vec![" + ", ".join("ap_view(&%s)" % a for a in args) + "]))));\n"
            "        {\n" + views("", "            ") +
            "            if !(" + (" && ".join(requires) or "true") + ") { ap_say(\"S\\n\"); return 0; }\n"
            "        }\n"
            # the entry values, read before the call
            + views("old_", "        ") +
            "        AP_PANIC.with(|ap_p| *ap_p.borrow_mut() = None);\n"
            "        ap_say(\"F\\n\");\n"
            "        let ap_got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {\n"
            "            let ap_r = super::" + fn.get("call", fn["name"]) + "(" + ", ".join(passed(t, a, i) for i, (t, a) in enumerate(zip(trees, args))) + ");\n"
            "            " + taken("ap_r", ret) + "\n"
            "        }));\n"
            "        let ap_r = match ap_got {\n"
            "            Ok(ap_r) => ap_r,\n"
            "            Err(_) => {\n"
            "                let (ap_msg, ap_file, ap_line) = AP_PANIC.with(|ap_p| ap_p.borrow_mut().take()).unwrap_or_default();\n"
            "                let ap_own = ap_file.ends_with(\"unit.rs\") && ap_line >= 1 && ap_line <= AP_LINES;\n"
            "                let ap_low = ap_msg.trim_start().to_ascii_lowercase();\n"
            # the function's own word for an input it does not accept
            "                if ap_own && (ap_low.starts_with(\"invalid argument\") || ap_low.starts_with(\"precondition\")) {\n"
            "                    ap_say(\"D\\n\"); return 2;\n"
            "                }\n"
            "                let mut ap_text = format!(\"panics: {}\", ap_msg);\n"
            "                if ap_own { ap_text.push_str(&format!(\" (line {})\", ap_line)); }\n"
            "                if ap_msg.starts_with(\"attempt to \") && ap_msg.ends_with(\"with overflow\")\n"
            "                        && !ap_msg.contains(\"divide\") && !ap_msg.contains(\"remainder\") {\n"
            "                    ap_text.push_str(\" [arithmetic overflow, counted as a failure as in a debug build; a release build would wrap silently]\");\n"
            "                }\n"
            "                ap_say(&format!(\"P -1 {}\\n\", ap_json(&ap_text))); return 3;\n"
            "            }\n"
            "        };\n"
            "        ap_say(\"C\\n\");\n"
            + views("", "        ") +
            "        let (result, ap_shown) = match ap_r {\n"
            "            ApR::Val(ap_v) => { let ap_s = ap_show(&ap_v); (ap_v, ap_s) }\n"
            "            ApR::Failed(ap_e) => {\n"
            + ("                ap_say(&format!(\"P %d {}\\n\", ap_json(&format!(\"Err({})\", ap_e)))); return 3;\n" % about[0] if about else
               "                let _ = ap_e; ap_say(\"D\\n\"); return 2;\n") +
            "            }\n"
            "            ApR::Absent => (ApV::N, String::from(\"None\")),\n"
            "            ApR::Unit => (ApV::N, String::from(\"nothing\")),\n"
            "            ApR::Opaque => (ApV::N, String::from(\"a value the clauses cannot read\")),\n"
            "        };\n"
            "        let mut ap_held = [0u8; %d];\n"
            "        let mut ap_bad: i64 = -1;\n" % max(n, 1) + checks +
            "        if ap_bad >= 0 { ap_say(&format!(\"P {} {}\\n\", ap_bad, ap_json(&ap_shown))); return 3; }\n"
            "        ap_say(&format!(\"R{}\\n\", ap_held.iter().take(%d).map(|h| format!(\" {}\", h)).collect::<String>()));\n"
            "        1\n"
            "    }\n" % n)
        chunks, picks = [], []
        for start in range(0, len(cases), CHUNK):
            rows = "".join("            %d => (%s),\n" % (i, "".join("%s, " % value(v, t) for v, t in zip(cases[i], trees)))
                           for i in range(start, min(start + CHUNK, len(cases))))
            chunks.append("    fn ap_cases_%d(ap_i: usize) -> %s {\n        match ap_i {\n%s            _ => unreachable!(),\n"
                          "        }\n    }\n" % (len(chunks), tuple_type, rows))
            picks.append("            %d => ap_cases_%d(ap_i),\n" % (len(chunks) - 1, len(chunks) - 1))
        pick = ("    fn ap_case(ap_i: usize) -> %s {\n        match ap_i / %d {\n%s            _ => unreachable!(),\n        }\n    }\n"
                % (tuple_type, CHUNK, "".join(picks)))
        consts = ("    const AP_TOTAL: usize = %d;\n    const AP_WANTED: usize = %d;\n    const AP_CLAUSES: usize = %d;\n"
                  "    const AP_LINES: u32 = %d;\n    const AP_SECONDS: u64 = %d;\n    const AP_STACK: usize = %d;\n"
                  % (len(cases), WANTED, n, source.count("\n") + 1, fn.get("seconds", SECONDS), STACK_MB << 20))
        return ("%s\n\n#[allow(warnings)]\nmod ap_harness {\n%s%s%s%s%s}\n\nfn main() { ap_harness::ap_main() }\n"
                % (source, consts, HELPERS + views_of(types), one, pick, "".join(chunks)))

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        exe = os.path.join(real, "unit")
        # one file, no cargo; everything rustc writes goes to the work folder
        build = [find_tool("rustc"), "--edition", "2021", "--crate-name", "unit", "-C", "opt-level=1",
                 "-C", "overflow-checks=on", "-C", "debug-assertions=on", "-C", "debuginfo=0",
                 "--cap-lints", "allow", "-A", "warnings", "-o", exe, os.path.join(real, os.path.basename(path))]
        # no more than 4 GB of memory for the harness and the cases it runs, and no core files
        return [(build, 240), (["sh", "-c", 'ulimit -c 0 2>/dev/null; ulimit -v 4194304 2>/dev/null; exec "$0"', exe], SECONDS + 20)]

    def environment(self, work):
        env = dict(os.environ)
        env.pop("RUSTFLAGS", None)
        env.pop("RUST_BACKTRACE", None)
        env["TMPDIR"] = work            # rustc's intermediate files
        return env


LANGUAGE = Rust()
