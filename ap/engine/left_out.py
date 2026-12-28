"""The functions of a file that no signature reader lists: a result must name every function, also those nothing is known about.

A reader lists what some method can take up. A C function that returns a pointer, a constructor or a method of a TypeScript class is
not of that kind; without this list a person reads "3 functions, no failure" about a file of five.
"""
KINDS = {"c": ("function_definition",), "cpp": ("function_definition",), "rust": ("function_item",),
         "java": ("method_declaration", "constructor_declaration", "compact_constructor_declaration")}


def functions(text, lang):
    """[(name, first line, last line of the signature, what it is)] of every function with a body, or [] when not readable."""
    if lang in ("typescript", "javascript"):
        return of_javascript(text)
    if lang not in KINDS:
        return []
    from . import front_ts
    out, stack = [], [(front_ts.parser(lang).parse(text.encode()).root_node, "")]
    while stack:
        n, within = stack.pop()
        body = n.child_by_field_name("body")
        if lang == "rust" and for_tests(n):
            continue
        if n.type in KINDS[lang] and body is not None:
            name, pointer = named(n)
            if name and not ("constructor" in n.type and not body.named_children):       # an empty one has nothing to check
                what = ("a constructor" if "constructor" in n.type else "a method of %s" % within if within else
                        "a function that returns a pointer" if pointer else "a template" if n.parent and n.parent.type == "template_declaration"
                        else "a function inside a module" if lang == "rust" else "this kind")
                out.append((name, n.start_point[0] + 1, body.start_point[0] + 1, what))
            continue                # a function inside a function is part of it
        inner = within
        if n.type in ("class_specifier", "struct_specifier", "class_declaration", "record_declaration", "interface_declaration",
                      "enum_declaration", "impl_item", "trait_item"):
            of = n.child_by_field_name("type") if n.type == "impl_item" else n.child_by_field_name("name")
            inner = of.text.decode() if of is not None else "a class without a name"
        stack += [(c, inner) for c in reversed(n.children)]
    return out


def for_tests(n):
    """An item under #[test] or #[cfg(test)]: it checks the code and is not checked itself."""
    p = n.prev_named_sibling if n.type in ("function_item", "mod_item") else None
    while p is not None and p.type in ("attribute_item", "line_comment", "block_comment"):
        if p.type == "attribute_item" and p.text.decode().replace(" ", "") in ("#[test]", "#[cfg(test)]"):
            return True
        p = p.prev_named_sibling
    return False


def named(n):
    """(name, does the function return a pointer) of a definition."""
    own = n.child_by_field_name("name")
    if own is not None:
        return own.text.decode(), False
    d, pointer = n.child_by_field_name("declarator"), False
    while d is not None and d.type not in ("identifier", "field_identifier", "qualified_identifier", "destructor_name", "operator_name"):
        pointer = pointer or d.type == "pointer_declarator"
        d = d.child_by_field_name("declarator") or next((c for c in d.named_children if c.type.endswith(("declarator", "identifier"))), None)
    return (d.text.decode() if d is not None else None), pointer


def of_javascript(text):
    from . import js_source as js
    try:
        parts = js.File(text).parts
    except js.Unclear:
        return []
    out = []
    for p in parts:
        t = p["toks"]
        holds = p["kind"] == "class" or p["kind"] == "variable" and any(x[1] == "{" for x in t)
        at = next((k for k, x in enumerate(t) if x[1] == "{"), None)
        if p["kind"] == "function" and not p.get("fn") and p["names"]:
            out.append((p["names"][0], text.count("\n", 0, t[0][2]) + 1, text.count("\n", 0, t[0][2]) + 1, "this kind"))
        if not holds or at is None:
            continue
        depth = 0
        for k in range(at, len(t)):
            if t[k][0] != "punct":
                if depth == 1 and t[k][0] == "name" and k + 1 < len(t) and t[k + 1][1] in ("(", "<") and t[k - 1][1] not in (".", "=", "new", ":"):
                    start = js.angle(t, k + 1)
                    end = js.matching(t, start) if start < len(t) and t[start][1] == "(" else None
                    if end and end + 1 < len(t) and (t[end + 1][1] == "{" or p["kind"] == "class" and t[end + 1][1] == ":"):
                        what = "a constructor" if t[k][1] == "constructor" else "a method of %s" % (p["names"] or ["a class"])[0]
                        line = text.count("\n", 0, t[k][2]) + 1
                        out.append((t[k][1], line, line, what))
                continue
            depth += (t[k][1] in js.OPEN) - (t[k][1] in js.CLOSE)
            if depth == 0:
                break
    return out


def missing(text, lang, entries):
    """The functions of the file that no entry is about, as [{"name", "line", "why"}]."""
    try:
        found = functions(text, lang)
    except Exception:           # the list is an addition: what is listed already stays as it is
        return []
    have = [(str(e["name"]).replace("::", ".").split(".")[-1], e.get("line")) for e in entries]
    out, taken = [], {str(e["name"]) for e in entries}
    for name, first, last, what in found:
        short = name.replace("::", ".").split(".")[-1]
        at = [l for n, l in have if n == short]
        if not any(l is None or first <= l <= last for l in at):
            if what.startswith("a method of "):
                name = "%s.%s" % (what[len("a method of "):], short)
            if name in taken:       # results are kept by name: two functions must never share one
                name = "%s (line %d)" % (name, first)
            taken.add(name)
            out.append({"name": name, "line": first, "why": "no method here reads the signature of %s" % what})
    return out
