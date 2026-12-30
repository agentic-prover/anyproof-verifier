"""Contract lines that nobody read.

A contract is read from the comment lines directly above a function and, in Python, from its docstring. A promise written
anywhere else (inside the body, above a blank line, behind the function, without the colon) is not part of what was
checked. Saying "proved" next to it would mislead, so every such line is found here and named in the result.
"""
import ast
import io
import re
import tokenize

MARK = r"(?:#+'?|//+!?|--+|;+|%+|\(\*+|\*|/\*+)"
# looks like a condition, not like a sentence
CONDITION = re.compile(r"[<>=!]=|(?<![-=<>])[<>](?![<>])|\b(?:all|any|forall|exists)\s*\(")
LOOSE = re.compile(r"^\s*%s\s*(?:anyproof\s*:?\s*)?@?(requires|ensures)\s*:\s*(.+?)\s*(?:\*/|\*+\))?\s*$" % MARK, re.I)
# in a docstring the comment sign may be missing
INSIDE = re.compile(r"^\s*(#+)?\s*@?(requires|ensures)\s*:\s*(.+?)\s*$", re.I)
INSIDE_RAISES = re.compile(r"^\s*#+\s*raises\s+([A-Za-z_][\w.]*)\s*:\s*(.+?)\s*$", re.I)
ANY = re.compile(r"^\s*%s?\s*@?\s*(requires?|ensures?|pre|post|preconditions?|postconditions?|raises\s+[A-Za-z_][\w:.]*)"
                 r"(\s*:\s*|\s+)(.+?)\s*(?:\*/|\*+\))?\s*$" % MARK, re.I)
EXACT = re.compile(r"^(requires|ensures|raises\s+\S+)$")
PROVED = ("model_proved", "paths_proved", "tool_proved", "bounded_proof", "conditional")


START = r"(?:anyproof\s*:?\s*)?@?(?:requires|ensures|raises\s+[A-Za-z_][\w:.-]*)\s*:(?!:)"
FIRST = re.compile(r"^\s*%s?\s*%s" % (MARK, START), re.I)
NEXT = re.compile(r"(?:#+|//+!?|--+|;+|%%+|\(\*+|/\*+)\s*%s" % START, re.I)


def pieces(line):
    """The contract lines written on one line: `# requires: n > 0 # ensures: result > 0` is two. A second one inside a text in
    quotes, or behind a sentence, is not one."""
    if not FIRST.match(line):
        return [line]
    out, at, quote, i = [], 0, None, FIRST.match(line).end()
    words = False               # behind a `#` that starts no clause: an explanation, where ' is an apostrophe
    while i < len(line):
        c = line[i]
        if quote:
            if c == "\\":
                i += 1
            elif c == quote:
                quote = None
        elif c in "\"'" and not words and line.find(c, i + 1) >= 0:
            quote = c
        else:
            m = NEXT.match(line, i)
            if m:
                out.append(line[at:i].rstrip())
                at, i, words = i, m.end(), False
                continue
            words = words or c == "#"
        i += 1
    return out + [line[at:]]


def loose(line):
    """(kind, clause) of a comment line that is a contract in a slightly different spelling: `Ensures:`, `@ensures:`."""
    m = LOOSE.match(line)
    return (m.group(1).lower(), m.group(2)) if m and CONDITION.search(m.group(2)) else None


def docstrings(text):
    """{line of a Python function: [(line number, line of its docstring)]}"""
    out, lines = {}, text.split("\n")
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return out
    for n in ast.walk(tree):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.body and isinstance(n.body[0], ast.Expr) \
                and isinstance(n.body[0].value, ast.Constant) and isinstance(n.body[0].value.value, str):
            d = n.body[0]
            rows = []
            for i in range(d.lineno, d.end_lineno + 1):
                x = lines[i - 1]
                if i == d.lineno:
                    x = re.sub(r"^\s*[rRuU]?(\"\"\"|'''|\"|')", "", x)
                if i == d.end_lineno:
                    x = re.sub(r"(\"\"\"|'''|\"|')\s*(#.*)?$", "", x)
                rows.append((i, x))
            for at in {n.lineno} | {x.lineno for x in n.decorator_list}:
                out[at] = rows
    return out


def in_docstring(rows):
    """[(line number, kind, clause)] of a docstring. Without a comment sign only what looks like a condition is a
    clause: "Requires: numpy" is a sentence."""
    out = []
    for i, x in [(i, part) for i, x in rows for part in pieces(x)]:
        m = INSIDE.match(x)
        if m and (m.group(1) and m.group(2).islower() or CONDITION.search(m.group(3))):
            out.append((i, m.group(2).lower(), m.group(3)))
            continue
        m = INSIDE_RAISES.match(x)
        if m:
            out.append((i, "raises " + m.group(1), m.group(2)))
    return out


def comments(text, lang):
    """[(line number, text)] of what is a comment; in Python also the docstrings of functions."""
    lines = text.split("\n")
    if lang != "python":
        sign = re.compile(r"^\s*%s" % MARK)
        return [(i, x) for i, x in enumerate(lines, 1) if sign.match(x)]
    out = {}
    try:
        for t in tokenize.generate_tokens(io.StringIO(text).readline):
            if t.type == tokenize.COMMENT:
                out[t.start[0]] = t.string
    except (tokenize.TokenError, SyntaxError, IndentationError):
        pass
    for rows in docstrings(text).values():
        out.update(rows)
    return sorted(out.items())


def lines_left(text, lang, read):
    """[(line number, text)] of the lines that look like a contract and are not in `read`."""
    out = []
    for i, x in comments(text, lang):
        m = ANY.match(x)
        if i in read or not m:
            continue
        colon = ":" in m.group(2)
        if colon and EXACT.match(m.group(1)) and re.match(r"^\s*%s" % MARK, x) or CONDITION.search(m.group(3)):
            out.append((i, " ".join(re.sub(r"^\s*%s\s*|\s*\*/\s*$" % MARK, "", x).split())))
    return out


def owners(line, lines, starts, lead):
    """The functions a line can be meant for: the one it stands above, else the one it stands in or behind."""
    after = [s for s in starts if s > line]
    before = [s for s in starts if s <= line]
    above = bool(after) and all(not x.strip() or lead.match(x) for x in lines[line:after[0] - 1])
    out = [after[0]] if above else []
    behind = lines[line - 2] if line > 1 else ""
    if before and (not above or behind.strip() and not lead.match(behind)):
        out.append(before[-1])
    return out


def mark(report, text, lang, read, lead):
    """Says in the result of each function which contract lines were not read. Nothing stays "proved" next to a promise
    that was not looked at."""
    # a tool that adds a function (a method in a crate, say) has read that function's contract itself
    read = set(read).union(*[f.pop("contract_lines", ()) for f in report.get("functions", [])])
    left = lines_left(text, lang, read)
    if not left:
        return
    lines = text.split("\n")
    byline = {}
    for f in report.get("functions", []):
        if f.get("line"):
            byline.setdefault(f["line"], []).append(f)
    lost = []
    for i, x in left:
        found = [f for s in owners(i, lines, sorted(byline), lead) for f in byline[s]]
        if not found:
            lost.append((i, x))
        for f in found:
            # a verifier with its own contract language reads its own comments (ACSL, JML)
            if f["status"] == "tool_proved" and re.match(r"^\s*(?://|/\*|\*)?\s*@", lines[i - 1]):
                continue
            f.setdefault("unread_contract", []).append({"line": i, "text": x})
    for f in report.get("functions", []):
        rows = f.get("unread_contract")
        if not rows:
            continue
        note = "%s not read: %s. Write each contract line directly above the function, as in '%s ensures: result >= 0'" % (
            "this contract line was" if len(rows) == 1 else "these contract lines were",
            "; ".join("line %d '%s'" % (r["line"], r["text"][:80]) for r in rows[:4]), "#" if lang in ("python", "ruby", "r", "elixir", "julia") else "//")
        promise = any(not re.match(r"@?\s*(requires?|pre)", r["text"], re.I) for r in rows)
        if promise and f["status"] in PROVED:
            f["status_without_it"], f["status"] = f["status"], "partly_proved"
            f["reason"] = "what was read is proved, but a promise in the source was not read. " + (f.get("reason") or "")
            f["unchecked_clauses"] = list(f.get("unchecked_clauses") or []) + ["line %d: %s" % (r["line"], r["text"]) for r in rows]
        f["contract_note"] = note
    if lost:
        report["contract_note"] = "not read, because no function stands below: %s" % "; ".join("line %d '%s'" % (i, x[:80]) for i, x in lost[:4])
