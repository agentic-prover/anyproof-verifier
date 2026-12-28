"""Conservative source inventory for Lean. No elaboration, imports or proof claims."""
import re

from .core import digest

IDENT = r"[^\W\d][\w'!?]*"
NAME = IDENT + r"(?:\." + IDENT + r")*"
BLOCK = re.compile(rf"(namespace|section|end)(?:\s+({NAME}))?\s*$")
DECL = re.compile(
    rf"(?:@\[[^\[\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local)\s+)*"
    rf"(def|theorem|lemma|abbrev|opaque|axiom|structure|inductive|class)\s+({NAME})(?=\s|:|\(|\[|\{{|$)"
)
RAW = re.compile(r'r(#{0,32})"')
CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.))'")


def masked(text):
    """Keep line breaks and offsets while hiding nested comments and literals."""
    output = list(text)
    i, n = 0, len(text)
    while i < n:
        start = i
        if text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                i = n
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                return None
        elif text[i] == "r" and (raw := RAW.match(text, i)):
            close = '"' + raw[1]
            end = text.find(close, raw.end())
            if end < 0:
                return None
            i = end + len(close)
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= n:
                return None
            i += 1
        elif text[i] == "'" and (lit := CHAR.match(text, i)):
            i = lit.end()
        elif text[i] in "`«»":
            # Syntax quotations and escaped identifiers require a richer reader.
            return None
        else:
            i += 1
            continue
        for j in range(start, i):
            if output[j] != "\n":
                output[j] = " "
        if text[start] in ("r", '"', "'"):
            output[start] = output[i-1] = '"'
    return "".join(output)


def declarations(text, limit):
    """Return qualified commands, or leave the entire file for review if ambiguous."""
    clean = masked(text)
    if clean is None:
        return []
    scopes, found, seen = [], [], set()
    lines = text.split("\n")
    pending = None
    end = 0

    def finish():
        if found and "key" not in found[-1]:
            unit = found[-1]
            unit["lines"][1] = max(unit["lines"][0], end)
            unit["key"] = "\n".join(lines[unit["lines"][0]-1:unit["lines"][1]])

    for number, line in enumerate(clean.split("\n"), 1):
        command = line.strip()
        if not command:
            continue
        if command.startswith(("@[", "set_option ")) and command.endswith(("]", " in")):
            pending = pending or number
            continue
        block = BLOCK.fullmatch(command)
        decl = DECL.match(command)
        if block or decl:
            finish()
        if block:
            kind, label = block.groups()
            if kind == "end":
                if not scopes or (label and scopes[-1][1] != label):
                    return []
                scopes.pop()
            else:
                if len(scopes) >= 64 or (kind == "namespace" and not label):
                    return []
                scopes.append((kind, label))
        elif decl:
            kind, name = decl.groups()
            if name.startswith("_root_."):
                name = name[7:]
            else:
                name = ".".join([s for k, s in scopes if k == "namespace"] + [name])
            if name in seen or len(found) >= limit or len(name) > 300:
                return []
            seen.add(name)
            found.append(dict(name=name, kind=kind, signature=command.split(":=", 1)[0].strip()[:400],
                              lines=[pending or number, number], derived=[], doc=""))
        elif re.match(r"(?:namespace|section|end|mutual|macro|macro_rules|elab|syntax|notation|def|theorem|lemma|structure|inductive|class|axiom|opaque|abbrev)\b", command):
            return []
        pending = None
        end = number
    finish()
    return [] if scopes else found


def extract(text, raw, limit, face):
    """Bind every fingerprint to the full module, including notation and local options."""
    sha = digest(raw)
    found = declarations(text, limit) if text is not None else []
    if not found:
        found = [dict(name="<file>", kind="file", signature="whole file",
                      lines=[1, raw.count(b"\n")+1], derived=[], doc="", key=None)]
    for unit in found:
        key = unit.pop("key")
        body = sha if key is None else digest(key.encode())
        unit.update(body_sha256=body, fingerprint=digest((sha+"\0"+unit["name"]+"\0"+body).encode()),
                    interface=face(unit["name"], [], "any"), calls=[], depends=[])
    return "lean", found
