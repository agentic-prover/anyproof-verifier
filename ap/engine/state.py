"""Does a function read something that keeps its value from one call to the next, or that other code can change?

A run of a function from a fresh start, and a prover that starts from the initial values of the file, see the
first call only: `static int k = 0; int f(void) { k = k + 1; return k; }` returns 1 there and 2 the next time.
No proof about such a function is accepted. The question is answered by names: every function, macro and constructor
whose name occurs in a reached body is reached as well, so more can be refused than necessary, not less.
"""
import re

from . import front_ts, unfixed

WORD = re.compile(r"[A-Za-z_]\w*")
RUST_PLAIN = {"i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "bool", "char", "f32",
              "f64", "str", "static"}
JAVA_PLAIN = re.compile(r"(?:byte|short|int|long|char|boolean|float|double|String|Byte|Short|Integer|Long|Character|Boolean|"
                        r"Float|Double|BigInteger|BigDecimal|(?:\w+\.)*(?:BigInteger|BigDecimal|String))$")
JAVA_FIXED = re.compile(r"(?:List|Set|Map|Pattern|java\.util\.\w+)\s*\.\s*(?:of|copyOf|ofEntries|compile)\s*\(")


def _text(n):
    return n.text.decode("utf-8", "replace")


def _walk(n):
    todo = [n]
    while todo:
        x = todo.pop()
        yield x
        todo += reversed(x.children)


def _words(n):
    """The words of a piece of code outside comments and texts."""
    out = set()
    for x in _walk(n):
        if not x.children and "comment" not in x.type and "string" not in x.type and x.type != "character":
            out.update(WORD.findall(_text(x)))
    return out


def _written(name, code):
    """Is this name assigned, counted up or down, or is its address taken, anywhere in the text?"""
    n = r"(?<![\w.])(?:\w+\s*(?:\.|->|::)\s*)?%s\b" % re.escape(name)
    rest = r"\s*(?:\[[^\]]*\]\s*)*"
    return bool(re.search(n + rest + r"(?:=(?!=)|[-+*/%&|^]=|<<=|>>=|>>>=|\+\+|--)", code) or
                re.search(r"(?:\+\+|--|(?<!&)&(?!&))\s*\(?\s*" + n, code))


def _bare(n):
    while n is not None and n.type in ("init_declarator", "array_declarator", "pointer_declarator", "parenthesized_declarator",
                                       "attributed_declarator", "reference_declarator"):
        n = n.child_by_field_name("declarator") or (n.named_children[0] if n.named_children else None)
    return n


def _c_declared(decl, code, where):
    """{name: why} for the variables of a C or C++ declaration that can hold another value at the next call."""
    marks = [_text(c) for c in decl.children if c.type in ("storage_class_specifier", "type_qualifier")]
    out = {}
    local = where == "local"
    if local and "static" not in marks and "thread_local" not in marks:
        return out
    if "typedef" in marks:
        return out
    for d in decl.children_by_field_name("declarator"):
        kinds, x = [], d
        while x is not None and x.type != "identifier" and x.type != "field_identifier" and x.type != "qualified_identifier":
            kinds.append(x.type)
            x = x.child_by_field_name("declarator") or (x.named_children[0] if x.named_children else None)
        if x is None or "function_declarator" in kinds:
            continue
        name = WORD.findall(_text(x))[-1] if WORD.findall(_text(x)) else None
        if not name:
            continue
        pointer = "pointer_declarator" in kinds or "reference_declarator" in kinds
        fixed = ("const" in marks or "constexpr" in marks) and "volatile" not in marks and (
            not pointer or re.search(r"\*\s*const\b", _text(d)))
        if fixed and "extern" in marks and "init_declarator" not in kinds:
            out[name] = "whose value is given in another file"
        elif not fixed:
            single = "static" in marks and not pointer and "array_declarator" not in kinds and "volatile" not in marks and \
                decl.child_by_field_name("type") is not None and decl.child_by_field_name("type").type in (
                    "primitive_type", "sized_type_specifier", "type_identifier")
            if not (single and "init_declarator" in kinds and len(re.findall(r"\b%s\b" % name, code)) and
                    not _written(name, _without(code, decl))):
                out[name] = "a variable that keeps its value between calls" if local or "static" in marks else \
                    "a variable that other code can change"
    return out


def _without(code, node):
    """`code` with the declaration itself blanked, so that its initializer does not count as a write."""
    raw = code.encode()
    return (raw[:node.start_byte] + b" " * (node.end_byte - node.start_byte) + raw[node.end_byte:]).decode("utf-8", "replace")


def _c(root, code):
    state, bodies = {}, {}
    todo = [(root, "file")]
    while todo:
        n, where = todo.pop()
        if n.type == "function_definition":
            d = n.child_by_field_name("declarator")
            while d is not None and d.type != "function_declarator":
                d = d.child_by_field_name("declarator") or (d.named_children[0] if d.named_children else None)
            names = WORD.findall(_text(d.child_by_field_name("declarator"))) if d is not None else []
            if names:
                bodies.setdefault(names[-1], []).append((n, {}))
            for x in _walk(n):
                if x.type == "declaration":
                    held = _c_declared(x, code, "local")
                    if names and held:
                        bodies[names[-1]][-1][1].update(held)
            continue
        if n.type in ("preproc_def", "preproc_function_def") and n.child_by_field_name("name") is not None:
            bodies.setdefault(_text(n.child_by_field_name("name")), []).append((n, {}))
            continue
        if n.type == "declaration":
            state.update(_c_declared(n, code, "file"))
            continue
        if n.type == "field_declaration" and any(_text(c) == "static" for c in n.children):
            state.update(_c_declared(n, code, "file"))
        todo += [(c, where) for c in n.children]
    return state, bodies


def _rust(root, code):
    state, bodies = {}, {}
    for n in _walk(root):
        if n.type == "static_item":
            kind = n.child_by_field_name("type")
            mutable = any(c.type == "mutable_specifier" for c in n.children)
            words = set(WORD.findall(_text(kind))) if kind is not None else {"?"}
            if mutable or not words <= RUST_PLAIN or "*" in _text(kind):
                state[_text(n.child_by_field_name("name"))] = "a static that can hold another value at the next call"
        elif n.type == "macro_invocation" and _text(n.child_by_field_name("macro")).split("::")[-1] in ("thread_local", "lazy_static"):
            for name in re.findall(r"\bstatic\s+(?:ref\s+|mut\s+)?(\w+)", _text(n)):
                state[name] = "a static that can hold another value at the next call"
        elif n.type in ("function_item", "macro_definition", "const_item"):
            bodies.setdefault(_text(n.child_by_field_name("name")), []).append((n, {}))
    return state, bodies


def _java(root, code):
    state, bodies = {}, {}
    for n in _walk(root):
        if n.type == "field_declaration":
            marks = next((_text(c).split() for c in n.children if c.type == "modifiers"), [])
            if "static" not in marks:
                continue
            kind = _text(n.child_by_field_name("type"))
            for d in n.children_by_field_name("declarator"):
                name, value = _text(d.child_by_field_name("name")), d.child_by_field_name("value")
                plain = "final" in marks and value is not None and d.child_by_field_name("dimensions") is None
                table = "final" in marks and value is not None and (kind.endswith("]") or d.child_by_field_name("dimensions") is not None)
                if plain and (JAVA_PLAIN.match(kind) or JAVA_FIXED.match(_text(value))):
                    continue
                rest = _without(code, n)
                if table and not _written(name, rest) and not re.search(
                        r"\b%s\b(?!\s*(?:\[[^\]]*\]|\.\s*length\b))" % re.escape(name), rest):
                    continue        # a table that this file only reads, element by element
                if "final" not in marks and "private" in marks and value is not None and JAVA_PLAIN.match(kind) \
                        and not _written(name, rest):
                    continue
                state[name] = "a static field that can hold another value at the next call"
            for x in n.children_by_field_name("declarator"):
                bodies.setdefault(_text(x.child_by_field_name("name")), []).append((x, {}))
        elif n.type in ("method_declaration", "constructor_declaration", "compact_constructor_declaration"):
            bodies.setdefault(_text(n.child_by_field_name("name")), []).append((n, {}))
    return state, bodies


# methods and functions that change nothing, and make no code run that could
STILL = set("""len is_empty is_some is_none is_ok is_err contains contains_key get first last abs signum min max iter all any count sum
is_power_of_two count_ones leading_zeros trailing_zeros starts_with ends_with as_ref as_str as_bytes as_slice is_finite is_nan is_sorted
windows is_ascii is_digit is_alphabetic is_alphanumeric is_ascii_digit is_char_boundary wrapping_add wrapping_sub wrapping_mul checked_add
checked_sub checked_mul saturating_add saturating_sub pow rem_euclid div_euclid unwrap_or matches size_of align_of Some Ok Err""".split())


def _changes(macro):
    """Whether what a debug_assert! looks at may also change something: an assignment, `&mut`, or a call that is not known to."""
    text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', re.sub(r"//[^\n]*|/\*.*?\*/", " ", _text(macro).split("!", 1)[-1], flags=re.S), flags=re.S)
    return bool(re.search(r"(?<![=!<>.])=(?![=>])|<<=|>>=|\bmut\b|\bunsafe\b|\b(?:loop|while|return|break|continue)\b", text)) or any(
        w not in STILL for w in re.findall(r"\b([A-Za-z_]\w*)\s*(?:::\s*<[^()]*>\s*)?!?\s*[(\[{]", re.sub(r"\b(?:if|match|in|as|else)\b", ";", text))
        if re.search(r"\b%s\s*(?:::\s*<[^()]*>\s*)?(?:!|\()" % w, text))


def _build(node):
    """Rust code that is another one in another build: with debug assertions off, or with another environment."""
    marks, before = _text(node), node.prev_sibling
    while before is not None and before.type in ("attribute_item", "line_comment", "block_comment"):
        if before.type == "attribute_item":
            marks += "\n" + _text(before)
        before = before.prev_sibling
    marks = re.sub(r"//[^\n]*", "", marks)
    for x in _walk(node):
        if x.type == "macro_invocation" and re.match(r"(?:\w+\s*::\s*)*debug_assert", _text(x)) and _changes(x):
            return "has a debug_assert! that may change something, and a build without debug assertions leaves it out"
    m = re.search(r"\bcfg\s*!|#\s*!?\[\s*cfg(?:_attr)?\b|\b(?:option_env|env)\s*!|\bfile\s*!", marks)
    return "depends on how it is built (%s), so a proof would speak about one build only" % "".join(m.group(0).split()) if m else None


def reason(text, lang, func, ask=unfixed.reason, kept=True):
    """Why a proof about `func` would speak about its first call only, or None. Without `kept`, variables that outlive a call
    are no reason: for a run that gives them every value."""
    how = {"c": _c, "cpp": _c, "rust": _rust, "java": _java}.get(lang)
    if how is None:
        return None
    root = front_ts.parser(lang).parse(text.encode()).root_node
    code = text.encode()
    bare = bytearray(code)
    for n in _walk(root):
        if "comment" in n.type or n.type in ("string_literal", "char_literal", "character_literal"):
            for i in range(n.start_byte, n.end_byte):
                if bare[i] != 10:
                    bare[i] = 32
    state, bodies = how(root, bytes(bare).decode("utf-8", "replace"))
    start = re.split(r"\.|::", func)[-1]
    todo, seen, reached = [start], set(), []
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        for node, held in bodies.get(f, []):
            reached.append(node)
            if lang == "rust":
                why = _build(node)
                if why:
                    return "%s %s" % (f, why)
            for name, why in held.items() if kept else ():
                return "%s keeps %s, %s, so a proof would speak about its first call only" % (f, name, why)
            words = _words(node) if node.type not in ("preproc_def", "preproc_function_def") else set(WORD.findall(_text(node)))
            for w in sorted(words):
                if kept and w in state and w != f:
                    return "%s uses %s, %s, so a proof would speak about one situation only" % (f, w, state[w])
                if w in bodies:
                    todo.append(w)
    if lang in ("c", "cpp"):
        whole = {k: [n for n, _ in v if n.type == "function_definition"] for k, v in bodies.items()}
        macros = {k: _text(n.child_by_field_name("value")) if n.child_by_field_name("value") is not None else ""
                  for k, v in bodies.items() for n, _ in v if n.type != "function_definition"}
        return ask([n for n in reached if n.type == "function_definition"], {k: v for k, v in whole.items() if v}, macros)
    return None


def unset(text, lang, func):
    """Why `func` or a function it calls may read a C variable that has no value yet, or None. AnyProof's own method sees
    such a read when it happens; most provers pick some value and go on, so that `x - x` is 0."""
    if lang not in ("c", "cpp"):
        return None
    return reason(text, lang, func, lambda nodes, bodies, macros: unfixed.unset(nodes, macros), False)
