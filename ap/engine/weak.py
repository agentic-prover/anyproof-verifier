"""Contracts that say too little to notice a wrong result.

The function's body is replaced by `return 0` (or false, true, an empty text, an empty list) and the new function is put to the
same check. If it is proved, the contract cannot tell the real function from one that always gives that answer. This is a note
beside the verdict and never changes it: a proof of a weak contract is still a proof, and `result >= 0` may be all that is meant.
"""
import ast
import os
import re

INTEGERS = {"c": r"(?:unsigned |signed )*(?:char|short|int|long|long long)(?: int)?|u?int(?:8|16|32|64|ptr|max)_t|s?size_t|ptrdiff_t",
            "java": r"byte|short|int|long|char", "rust": r"[iu](?:8|16|32|64|128|size)"}
GOOD = ("paths_proved", "tool_proved", "partly_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation", "inconclusive")


def constants(lang, declared):
    """[(the words for it, the body)] for a declared result type, or nothing for a type without a plain constant."""
    t = " ".join((declared or "").split())
    if lang == "python":
        kind = {"int": ("0",), "bool": ("False", "True"), "str": ('""',), "float": ("0.0",)}.get(t) or (("[]",) if re.match(r"(?:list|List)\b", t) else ())
        return [("an empty text" if c == '""' else "an empty list" if c == "[]" else c, "return " + c) for c in kind]
    if t in ("bool", "_Bool", "boolean"):
        return [(c, "%s" % c if lang == "rust" else "return %s;" % (c if lang != "c" else {"false": "0", "true": "1"}[c])) for c in ("false", "true")]
    if re.fullmatch(INTEGERS.get(lang, r"(?!)"), re.sub(r"\b(?:static|inline|const|extern)\b ?", "", t).strip()):
        return [("0", "0" if lang == "rust" else "return 0;")]
    return []


def stubs(text, lang, name, line):
    """[(words, the file with the function's body replaced)]; every line above the body keeps its number."""
    if lang == "python":
        found = [n for n in ast.walk(ast.parse(text)) if isinstance(n, ast.FunctionDef) and n.name == name.split(".")[-1] and (not line or n.lineno == line)]
        if len(found) != 1 or found[0].returns is None or found[0].body[0].lineno == found[0].lineno:
            return []
        n, rows = found[0], text.split("\n")
        body = n.body
        if len(body) == 1 and isinstance(body[0], ast.Return) and isinstance(body[0].value, ast.Constant):
            return []
        first, pad = body[0], " " * body[0].col_offset
        return [(w, "\n".join(rows[:first.lineno - 1] + [pad + b] + rows[n.end_lineno:])) for w, b in constants(lang, ast.unparse(n.returns))]
    from . import front_ts
    F, tx = front_ts.F, front_ts.tx
    raw, found = text.encode(), []
    todo = [front_ts.parser(lang).parse(raw).root_node]
    while todo:
        n = todo.pop()
        if n.type in ("function_definition", "method_declaration", "function_item") and F(n, "body") is not None:
            head = raw[n.start_byte:F(n, "body").start_byte].decode()
            if re.search(r"\b%s\s*\(" % re.escape(re.split(r"\.|::", name)[-1]), head):
                found.append((n, head))
        todo += n.children
    if len(found) != 1:
        return []
    n, head = found[0]
    if lang == "c" and F(n, "declarator").type != "function_declarator":        # it returns a pointer
        return []
    t, body = F(n, {"c": "type", "java": "type", "rust": "return_type"}[lang]), F(n, "body")
    out = []
    for words, new in constants(lang, tx(t) if t is not None else ""):
        if re.sub(r"\s+", "", tx(body)) != "{%s}" % new.replace(" ", ""):
            out.append((words, (raw[:body.start_byte] + ("{ %s }" % new).encode() + raw[body.end_byte:]).decode()))
    return out


def note(ask, a, res):
    """The words for a contract that a constant function meets as well, or None. `ask` is the check of one function."""
    text, lang, name, spec = a[:4]
    if not (spec or {}).get("ensures") or res.get("status") not in GOOD or lang not in ("python", "c", "java", "rust") or os.environ.get("ANYPROOF_TESTED_ONLY"):
        return None
    line, path = (tuple(a[7:9]) + (None, None))[:2]
    for cut in (False, True):
        whole = text
        if cut:                 # the real function is cut out first, and its body replaced in what was cut out
            from . import slices
            if not (path and line and lang in slices.MODULES):
                return None
            try:
                made = slices.cut(text, lang, name, line, path)
            except Exception:
                return None
            if made.get("names"):       # the contract would have to be rewritten too
                return None
            whole, a = made["text"], tuple(a[:6]) + (None,) + tuple(a[7:])
        for words, other in stubs(whole, lang, name, None if cut else line):
            got = ask((other,) + tuple(a[1:])).get("status")
            if got == "paths_proved":
                return "the contract says little: a function that always returns %s meets it too" % words
            if got == "unsupported":
                break           # perhaps because of something else in the file
            if got == "inconclusive":
                return None     # no answer in time: the next constant would not get one either
        else:
            return None
    return None
