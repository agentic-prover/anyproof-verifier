"""Reading JavaScript and TypeScript without a parser of theirs: tokens, statements at the top of the file, functions with their
declared types, and the part of a file that one function needs.

Used for testing only. A function is run together with what it uses and nothing else of its file, so that a timer, an import or a
server started elsewhere in the file does not stand in the way. What cannot be split with certainty is refused (`Unclear`), and a
statement that could change something the function uses is kept.
"""
import ast
import json
import re


class Unclear(Exception):
    pass


WORDS_BEFORE_REGEX = {"return", "typeof", "case", "in", "of", "new", "delete", "void", "throw", "do", "else", "yield", "await", "instanceof"}
PUNCT = re.compile(r">>>=|\.\.\.|===|!==|\*\*=|<<=|>>=|&&=|\|\|=|\?\?=|=>|==|!=|<=|>=|&&|\|\||\?\?|\?\.(?!\d)|\+\+|--|\+=|-=|\*=|/=|%=|&=|\|=|\^=|\*\*|[{}()\[\];,<>+\-*/%&|^!~?:=.@#]")
NAME = re.compile(r"[A-Za-z_$\u00a1-\uffff][\w$\u00a1-\uffff]*")
NUMBER = re.compile(r"(?:0[xX][\da-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|(?:\d[\d_]*\.?[\d_]*|\.\d[\d_]*)(?:[eE][+-]?\d+)?)n?")
ASSIGN = re.compile(r"(?:[+\-*/%&|^]|\*\*|<<|>>|>>>|&&|\|\||\?\?)?=")
OPEN, CLOSE = {"(": ")", "[": "]", "{": "}"}, {")", "]", "}"}


def tokens(text):
    """[(kind, text, start, end, does it begin a line)] without comments; kinds: name, number, string, template, regex, punct."""
    return scan(text, 0, False)[0]


def scan(text, i, inside):
    """(tokens from i on, the end). `inside` a template it ends at the bracket that closes ${."""
    out, n, stack = [], len(text), []
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("//", i) or i == 0 and text.startswith("#!"):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            if j < 0:
                raise Unclear("a comment without an end")
            i = j + 2
        elif c in "\"'":
            j = i + 1
            while j < n and text[j] != c:
                if text[j] == "\n":
                    raise Unclear("a string without an end")
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise Unclear("a string without an end")
            out.append(("string", text[i:j + 1], i, j + 1))
            i = j + 1
        elif c == "`":
            j = template(text, i)
            out.append(("template", text[i:j], i, j))
            i = j
        elif NAME.match(text, i):
            m = NAME.match(text, i)
            out.append(("name", m.group(), i, m.end()))
            i = m.end()
        elif c.isdigit() or c == "." and i + 1 < n and text[i + 1].isdigit():
            m = NUMBER.match(text, i)
            out.append(("number", m.group(), i, m.end()))
            i = m.end()
        elif c == "/" and (not out or out[-1][0] == "punct" and out[-1][1] not in (")", "]", "}", "++", "--")
                           or out[-1][0] == "name" and out[-1][1] in WORDS_BEFORE_REGEX):
            j, among = i + 1, False
            while j < n and (among or text[j] != "/"):
                if text[j] == "\n":
                    raise Unclear("a regular expression without an end")
                if text[j] == "\\":
                    j += 1
                elif text[j] in "[]":
                    among = text[j] == "["
                j += 1
            m = re.compile(r"[a-z]*").match(text, j + 1)
            out.append(("regex", text[i:m.end()], i, m.end()))
            i = m.end()
        else:
            m = PUNCT.match(text, i)
            if not m:
                raise Unclear("the character %r" % c)
            p = m.group()
            if p == "}" and inside and not stack:
                return out, i + 1
            if p in OPEN:
                stack.append(OPEN[p])
            elif p in CLOSE and (not stack or stack.pop() != p):
                raise Unclear("brackets that do not match")
            out.append(("punct", p, i, m.end()))
            i = m.end()
    if stack or inside:
        raise Unclear("brackets that do not match")
    return [t + (k > 0 and "\n" in text[out[k - 1][3]:t[2]],) for k, t in enumerate(out)], n


def template(text, i):
    """The end of the template literal that starts at i; ${...} may hold any expression."""
    j, n = i + 1, len(text)
    while j < n and text[j] != "`":
        if text[j] == "\\":
            j += 2
        elif text.startswith("${", j):
            j = scan(text, j + 2, True)[1]
        else:
            j += 1
    if j >= n:
        raise Unclear("a template without an end")
    return j + 1


STARTS = {"export", "function", "async", "const", "let", "var", "class", "abstract", "interface", "type", "enum", "declare", "import",
          "namespace", "module", "if", "for", "while", "do", "switch", "try", "throw", "return"}


def ends_expression(t):
    return t[0] != "punct" and not (t[0] == "name" and t[1] in WORDS_BEFORE_REGEX) or t[1] in (")", "]", "}", "++", "--")


def statements(text, toks):
    """[(first token, one after the last token)] of the statements at the top of the file."""
    out, i, n = [], 0, len(toks)
    while i < n:
        if toks[i][1] == ";":
            i += 1
            continue
        first, head = i, [t[1] for t in toks[i:i + 6] if t[0] == "name"]
        words = [w for w in head if w not in ("export", "default", "declare", "abstract")]
        block = bool(words) and (words[0] in ("function", "class", "interface", "enum", "namespace") or words[:2] in (
            ["async", "function"], ["const", "enum"]))
        depth = 0
        while i < n:
            t = toks[i]
            if t[1] in OPEN and t[0] == "punct":
                depth += 1
            elif t[1] in CLOSE and t[0] == "punct":
                depth -= 1
                if depth == 0 and t[1] == "}" and block and not (i + 1 < n and toks[i + 1][1] in ("{", "[", "|", "&", ">", ",")):
                    i += 1                      # (a type such as `: { a: number } {` stands before the body)
                    break
            elif t[1] == ";" and depth == 0:
                i += 1
                break
            i += 1
            if depth == 0 and i < n and toks[i][4] and ends_expression(toks[i - 1]):
                nxt = toks[i]
                if nxt[0] in ("name", "string", "number") and nxt[1] not in ("instanceof", "in", "of", "as", "extends", "implements",
                                                                             "satisfies", "else", "catch", "finally") and not (
                        block and nxt[1] not in STARTS):
                    break
        out.append((first, i))
    return out


def split(toks, sep=","):
    """The tokens between separators outside all brackets, `<` and `>` of types included."""
    out, now, depth = [], [], 0
    for k, t in enumerate(toks):
        if t[0] == "punct":
            if t[1] in OPEN or t[1] == "<":
                depth += 1
            elif t[1] in CLOSE or t[1] == ">":
                depth -= 1
            elif t[1] == sep and depth == 0:
                out.append(now)
                now = []
                continue
        now.append(t)
    return out + [now] if now else out          # a comma at the end adds nothing


def declared_names(toks):
    """The names in `a = 1, b: Map<string, number> = f(), {c, d: e} = g()`."""
    out, depth, start, angles, value = [], 0, 0, 0, False
    for k, t in enumerate(toks + [("punct", ",", 0, 0, False)]):
        if t[0] != "punct":
            continue
        if t[1] == "," and depth == 0 and (angles == 0 or k == len(toks)):
            d = toks[start:k]
            if d and d[0][0] == "name" and (len(d) == 1 or d[1][1] in ("=", ":", "!", ";")):
                out.append(d[0][1])
            elif d and d[0][1] in ("{", "["):
                end = matching(d, 0)
                if end + 1 < len(d) and d[end + 1][1] in ("=", ":"):
                    out += [x[1] for x in d[:end] if x[0] == "name"]       # every name in the pattern
            start, angles, value = k + 1, 0, False
            continue
        value = value or t[1] == "=" and depth == 0
        if not value:
            angles = max(0, angles + (t[1] == "<") - (t[1] == ">"))
        depth += (t[1] in OPEN) - (t[1] in CLOSE)
    return out


def matching(toks, i):
    """The index of the bracket that closes the one at i."""
    depth = 0
    for k in range(i, len(toks)):
        if toks[k][0] == "punct":
            depth += (toks[k][1] in OPEN) - (toks[k][1] in CLOSE)
            if depth == 0:
                return k
    raise Unclear("brackets that do not match")


def angle(toks, i):
    """The index after the type parameters that start at i, if any do."""
    if i < len(toks) and toks[i][1] == "<":
        depth = 0
        for k in range(i, len(toks)):
            depth += {"<": 1, ">": -1}.get(toks[k][1], 0) if toks[k][0] == "punct" else 0
            if depth == 0:
                return k + 1
    return i


def written(text, toks):
    return text[toks[0][2]:toks[-1][3]] if toks else ""


WORLD = {"globalThis", "window", "self", "global"}
OBJECTS = WORLD | set("""Math JSON Reflect Atomics Object Function Array String Number Boolean Symbol BigInt Date RegExp Map Set WeakMap WeakSet Promise
    Proxy Intl Error TypeError RangeError SyntaxError ReferenceError EvalError URIError ArrayBuffer DataView Int8Array Uint8Array Uint8ClampedArray
    Int16Array Uint16Array Int32Array Uint32Array Float32Array Float64Array""".split())
BUILTIN = {"number", "string", "boolean", "bigint", "any", "unknown", "never", "void", "undefined", "Array", "ReadonlyArray", "Readonly", "Record", "Partial",
           "Map", "Set", "Math", "JSON", "Object", "String", "Number", "Boolean"}

class File:
    def __init__(self, text):
        self.text, self.toks = text, tokens(text)
        self.parts = []             # {"names", "span", "kind", ...}
        for a, b in statements(text, self.toks):
            self.parts.append(self.part(a, b))
        self.by_name = {}
        for k, p in enumerate(self.parts):
            for name in p["names"]:
                self.by_name.setdefault(name, []).append(k)

    def part(self, a, b):
        t = self.toks[a:b]
        i, exported = 0, False
        while i < len(t) and t[i][1] in ("export", "default", "declare", "abstract"):
            exported = exported or t[i][1] == "export"
            i += 1
        p = {"span": (t[0][2], t[-1][3]), "toks": t, "names": [], "kind": "other", "exported": exported, "core": i,
             "used": {x[1] for k, x in enumerate(t) if x[0] == "name" and (k == 0 or t[k - 1][1] not in (".", "?."))}
             | {w for x in t if x[0] == "template" for w in NAME.findall(x[1])}}
        if i >= len(t):
            return p
        w, more = t[i][1], [x[1] for x in t[i:i + 3]]
        if w == "import" and not (len(t) > i + 1 and t[i + 1][1] in ("(", ".")):
            p["kind"] = "import"
            p["types_only"] = len(more) > 1 and more[1] == "type" and (len(more) < 3 or more[2] not in ("from", ","))
            p["names"] = self.imported(t[i + 1:])
        elif w == "function" or more[:2] == ["async", "function"]:
            k = i + (2 if w == "async" else 1)
            star = k < len(t) and t[k][1] == "*"
            k += star
            if k < len(t) and t[k][0] == "name":
                p.update(kind="function", names=[t[k][1]], fn=self.signature(t, k + 1, w == "async", star))
                if p["fn"] and not p["fn"]["body"]:     # `function f(a: string): string;` only declares
                    p.update(kind="type", names=[], fn=None)
        elif w in ("const", "let", "var") and not (more[1:2] == ["enum"]):
            p["kind"] = "variable"
            p["names"] = declared_names(t[i + 1:])
            fn = self.arrow(t[i + 1:]) if w == "const" and len(p["names"]) == 1 else None
            if fn:
                p.update(kind="function", fn=fn)
        elif w in ("class", "interface", "enum", "type", "namespace", "module") and len(t) > i + 1 and t[i + 1][0] == "name":
            p.update(kind=w, names=[t[i + 1][1]])
        elif more[:2] == ["const", "enum"] and len(t) > i + 2:
            p.update(kind="enum", names=[t[i + 2][1]])
            p["core"] = i + 1
        elif w in ("module", "exports") and len(t) > i + 1 and t[i + 1][1] == "." or exported:
            p["kind"] = "export"        # module.exports = {...}; export {...}: nothing the function needs
        return p

    @staticmethod
    def imported(t):
        out, k = [], 0
        t = t[:next((j for j, x in enumerate(t) if x[1] == "from"), 0)]
        for k, x in enumerate(t):
            if x[0] == "name" and x[1] not in ("type", "as", "default") and not (k + 1 < len(t) and t[k + 1][1] == "as"):
                out.append(x[1])
        return out

    def arrow(self, t):
        """The function in `name = (a: number): number => ...` or `name = function (...) {...}`, else None."""
        k = 1
        if k < len(t) and t[k][1] != "=":
            return None                 # a declared function type: the parameters have their types there
        k += 1
        is_async = k < len(t) and t[k][1] == "async"
        k += is_async
        if k < len(t) and t[k][1] == "function":
            star = k + 1 < len(t) and t[k + 1][1] == "*"
            k += 1 + star
            k += k < len(t) and t[k][0] == "name"
            return self.signature(t, k, is_async, star)
        if k + 1 < len(t) and t[k][0] == "name" and t[k + 1][1] == "=>":
            return {"params": [(t[k][1], None, False)], "ret": None, "cannot": "an async function" if is_async else None, "generic": {}}
        at = angle(t, k)
        if at < len(t) and t[at][1] == "(":
            end = matching(t, at)
            if end + 1 < len(t) and t[end + 1][1] in ("=>", ":"):
                fn = self.signature(t, k, is_async, False, arrow=True)
                return fn if fn else None
        return None

    def signature(self, t, k, is_async, star, arrow=False):
        generic, at = {}, angle(t, k)
        for g in split(t[k + 1:at - 1]) if at > k else []:
            limit = next((j for j, x in enumerate(g) if x[1] == "extends"), None)
            generic[g[0][1]] = written(self.text, g[limit + 1:]) if limit else ""
        if at >= len(t) or t[at][1] != "(":
            return None
        end = matching(t, at)
        params, cannot = [], "an async function" if is_async else "a generator" if star else None
        if not arrow and any(x[0] == "name" and x[1] == "this" and t[j - 1][1] not in (".", "?.") for j, x in enumerate(t[end:], end)):
            cannot = cannot or "a function that uses `this`"
        for n, p in enumerate(split(t[at + 1:end])):
            if not p:
                continue
            if p[0][1] == "...":
                cannot = cannot or "a function with a rest parameter"
                p = p[1:]
            if p[0][1] == "this":
                cannot = cannot or "a function with a declared `this`"
            j = 1 if p[0][0] == "name" else matching(p, 0) + 1
            name = p[0][1] if p[0][0] == "name" else "arg%d" % (n + 1)
            optional = j < len(p) and p[j][1] == "?"
            j += optional
            eq = top(p, "=")
            ty = written(self.text, p[j + 1:eq]) if j < len(p) and p[j][1] == ":" else None
            if eq is not None:
                optional = True
                if ty is None:
                    v = p[eq + 1:]
                    ty = {"number": "number", "string": "string"}.get(v[0][0]) if len(v) == 1 else None
                    ty = "boolean" if len(v) == 1 and v[0][1] in ("true", "false") else ty
            params.append((name, ty, optional))
        ret, j = None, end + 1
        if j < len(t) and t[j][1] == ":":
            stop, depth = j + 1, 0
            while stop < len(t):
                x = t[stop]
                if x[0] == "punct" and depth == 0 and (x[1] == "=>" and arrow or x[1] == "{" and stop > j + 1 and t[stop - 1][1] not in (
                        "|", "&", "=>", ":", "<", ",")):
                    break
                depth += (x[1] in OPEN or x[1] == "<") - (x[1] in CLOSE or x[1] == ">") if x[0] == "punct" else 0
                stop += 1
            ret = written(self.text, t[j + 1:stop])
            j = stop
        return {"params": params, "ret": ret, "cannot": cannot, "generic": generic, "body": j < len(t)}

    def line(self, p):
        return self.text.count("\n", 0, p["span"][0]) + 1

    # --- the part of the file one function needs -----------------------------------------
    def needed(self, name, strict=False):
        """The text with everything but the function and what it uses blanked out (line numbers are kept), or Unclear.
        `strict`: also where an imported name may be a value or a type; the harness of langtest sees at run time which it is."""
        self.absent, keep, todo = set(), set(), list(self.by_name.get(name, []))
        if len(todo) != 1:
            raise Unclear("the name %s is declared more than once" % name)
        own = sorted(n for n in BUILTIN & set(self.by_name) if n[0].isupper() or any(
            self.parts[j]["kind"] not in ("function", "variable") for j in self.by_name[n]))       # a function may be called never
        if own:
            raise Unclear("the file gives %s a meaning of its own" % own[0])
        acting = {k: self.changes(p) for k, p in enumerate(self.parts) if p["kind"] in ("other", "variable", "class")}
        while todo:
            k = todo.pop()
            if k in keep:
                continue
            p = self.parts[k]
            if p["kind"] == "import":
                continue
            keep.add(k)
            for w in p["used"]:
                todo += [j for j in self.by_name.get(w, []) if j not in keep]
            # what runs when the file is loaded and may change something that is kept
            state = {n for q in keep if self.parts[q]["kind"] in ("variable", "class") for n in self.parts[q]["names"]}
            names = {n for q in keep for n in self.parts[q]["names"]}
            todo += [j for j, (reached, targets, foreign) in acting.items()
                     if j not in keep and (foreign or reached & state or targets & names)]
        for p in self.parts:
            if p["kind"] == "import" and not p["types_only"]:
                self.used_as_value(p, keep, strict)
        return self.assemble(keep)

    def changes(self, p):
        """What the statement can change when the file is loaded: (the names of the file it reaches, through the functions it
        mentions too; the names it assigns to; whether it changes something that is not of the file)."""
        t = p["toks"]
        targets, foreign, local = set(), False, set()
        for k, x in enumerate(t):
            if x[0] == "name" and k and t[k - 1][1] in ("const", "let", "var"):
                local.add(x[1])
        for k, x in enumerate(t):
            if x[0] == "punct" and (ASSIGN.fullmatch(x[1]) or x[1] in ("++", "--")):
                j = k - 1 if ASSIGN.fullmatch(x[1]) or k and ends_expression(t[k - 1]) else k + 1
                while j > 0 and (t[j][1] == "]" or t[j - 1][1] in (".", "?.")):
                    if t[j][1] == "]":
                        depth = 0
                        while j >= 0:
                            depth += (t[j][1] == "]") - (t[j][1] == "[")
                            if not depth:
                                break
                            j -= 1
                        j -= 1
                    else:
                        j -= 2
                root = t[j][1] if 0 <= j < len(t) and t[j][0] == "name" else ""
                if root in self.by_name:
                    targets.add(root)
                elif root not in local and root not in ("module", "exports") and p["kind"] == "other":
                    foreign = True
        if {"defineProperty", "defineProperties", "setPrototypeOf", "assign"} & {x[1] for x in t} and p["kind"] == "other":
            targets |= p["used"] & set(self.by_name)
            foreign = foreign or not targets
        acts = p["kind"] == "other" or any(x[1] in ("(", "++", "--") or ASSIGN.fullmatch(x[1]) and x[1] != "=" for x in t) or any(
            x[0] == "template" for x in t)
        reached, todo = set(), list(p["used"]) if acts else []
        while todo:
            w = todo.pop()
            if w in self.by_name and w not in reached:
                reached.add(w)
                for j in self.by_name[w]:
                    todo += self.parts[j]["used"]
        # one of the language's own objects, changed here or under another name: everything in the file may see that
        foreign = foreign or acts and (self.touches(p) or any(self.touches(self.parts[j]) for w in reached for j in self.by_name[w]))
        return reached - set(p["names"]), targets - set(p["names"]), foreign

    def touches(self, p):
        """Does the code hand on or assign to one of the language's own objects (Math, JSON, a prototype)? Calling its methods is not that."""
        if "touches" not in p:
            t, p["touches"] = p["toks"], False
            for i, x in enumerate(t):
                before, after = t[i - 1][1] if i else "", t[i + 1][1] if i + 1 < len(t) else ""
                if x[0] == "name" and x[1] in ("prototype", "__proto__", "getPrototypeOf", "setPrototypeOf") or x[1].strip("'\"`") in ("prototype", "__proto__") or (
                        x[1] == "constructor" and before in (".", "?.")):
                    p["touches"] = True
                if x[0] == "template" and set(NAME.findall(x[1])) & OBJECTS:
                    p["touches"] = True
                if x[0] != "name" or x[1] not in OBJECTS or before in (".", "?.", "new", "instanceof", "typeof", "extends"):
                    continue
                if after in (":", "?") and before in ("{", ",", ";"):
                    continue            # a key
                if after in (".", "?."):        # Math.max(1, 2) is a use, Math.max = f a change
                    k = i + 2
                    while k + 1 < len(t) and t[k + 1][1] in (".", "?."):
                        k += 2
                    done = t[k + 1][1] if k + 1 < len(t) else ""
                    if ASSIGN.fullmatch(done) or done in ("[", "++", "--") or before in ("delete", "++", "--") or x[1] in WORLD:
                        p["touches"] = True
                elif after not in ("(", "<") and not (before in (":", "<", "|", "&", "as") and x[1] not in ("Math", "JSON", "Reflect", "Atomics") and x[1] not in WORLD):
                    p["touches"] = True
        return p["touches"]

    def used_as_value(self, p, keep, strict):
        """Refuses when an imported name is used as a value: the other file is not run here. A name that stands only where a
        type stands is taken out with the types."""
        for k in keep:
            t = self.parts[k]["toks"]
            if self.parts[k]["kind"] in ("interface", "type"):
                continue
            for i, x in enumerate(t):
                if x[0] == "template" and set(NAME.findall(x[1])) & set(p["names"]):
                    raise Unclear("it uses %s, which is imported" % sorted(set(NAME.findall(x[1])) & set(p["names"]))[0])
                if x[0] != "name" or x[1] not in p["names"] or i and t[i - 1][1] in (".", "?."):
                    continue
                self.absent.add(x[1])
                before, after = t[i - 1][1] if i else "", t[i + 1][1] if i + 1 < len(t) else ""
                if after == ":" and before in ("{", ","):
                    continue            # a key
                if before not in (":", "<", "|", "&", "as", "keyof", "is", "extends", "implements") or after in ("(", ".", "?.") or strict and before in (":", "<", "|", "&"):
                    raise Unclear("it uses %s, which is imported" % x[1])

    def assemble(self, keep):
        out = [c if c == "\n" else " " for c in self.text]
        for k in keep:
            p = self.parts[k]
            a, b = p["span"]
            if p["kind"] in ("interface", "type"):
                continue
            if p["kind"] in ("namespace", "module"):
                raise Unclear("it uses the namespace %s" % p["names"][0])
            body = self.text[a:b]
            if p["kind"] == "enum":
                body = self.enumeration(p) + "\n" * body.count("\n")
                if body.count("\n") != self.text[a:b].count("\n"):
                    raise Unclear("an enum that could not be written out")
                out[a:b] = [body] + [""] * (b - a - 1)
                continue
            # without `export default`, which is no declaration for an unnamed value, and without comments, which may hold anything
            first = p["toks"][p["core"]][2] if p["exported"] else a
            for t in p["toks"]:
                if t[2] >= first:
                    out[t[2]:t[3]] = list(t[1])
        return "".join(out)

    def enumeration(self, p):
        """An enum as the object it is at run time. Only members with plain values."""
        members = self.members(p)
        rows = []
        for name, v in members:
            rows.append("%s: %s" % (json.dumps(name), json.dumps(v)))
            if not isinstance(v, str):
                rows.append("%s: %s" % (json.dumps(str(v)), json.dumps(name)))
        return "const %s = {%s};" % (p["names"][0], ", ".join(rows))

    def members(self, p):
        t = p["toks"]
        at = next(k for k, x in enumerate(t) if x[1] == "{")
        out, following = [], 0
        for m in split(t[at + 1:matching(t, at)]):
            if not m:
                continue
            name = m[0][1] if m[0][0] == "name" else plain_string(m[0][1])
            if len(m) == 1:
                if following is None:
                    raise Unclear("an enum member without a value after a text")
                v = following
            elif m[1][1] == "=" and len(m) == 3 and m[2][0] in ("string", "number"):
                v = plain_string(m[2][1]) if m[2][0] == "string" else number(m[2][1])
            elif m[1][1] == "=" and len(m) == 4 and m[2][1] == "-" and m[3][0] == "number":
                v = -number(m[3][1])
            else:
                raise Unclear("an enum with computed values")
            following = v + 1 if not isinstance(v, str) else None
            out.append((name, v))
        return out

    # --- types ---------------------------------------------------------------------------
    def tree(self, type_text, generic=None, depth=0):
        """A declared type as a tree from which values can be made, or None: "int", "bool", "str", "null", "undef", ["lit", v],
        ["list", t], ["tuple", ts], ["record", t], ["map", k, v], ["set", t], ["union", ts], ["obj", [[name, t, optional]]]."""
        try:
            return self.read(tokens(type_text), dict(generic or {}), depth)
        except (Unclear, IndexError, ValueError, StopIteration):
            return None

    def read(self, t, generic, depth):
        if not t or depth > 6:
            return None
        go = lambda x, d=1: self.read(x, generic, depth + d)
        if t[0][1] in ("|", "&"):
            t = t[1:]
        parts = split(t, "|")
        if len(parts) > 1:
            found = [go(p, 0) for p in parts]
            return ["union", found] if all(x is not None for x in found) else None
        parts = split(t, "&")
        if len(parts) > 1:
            found = [go(p) for p in parts]
            if all(x and x[0] == "obj" for x in found):
                return ["obj", [f for x in found for f in x[1]]]
            return None
        if t[0][1] == "readonly":
            return go(t[1:], 0)
        if len(t) > 2 and t[-1][1] == "]" and t[-2][1] == "[":
            inner = go(t[:-2])
            return ["list", inner] if inner is not None else None
        if t[0][1] == "(" and matching(t, 0) == len(t) - 1:
            return go(t[1:-1], 0)
        if t[0][1] == "[" and matching(t, 0) == len(t) - 1:
            items = [go(x[2:] if len(x) > 2 and x[1][1] == ":" else x) for x in split(t[1:-1])]
            return ["tuple", items] if all(x is not None for x in items) else None
        if t[0][1] == "{" and matching(t, 0) == len(t) - 1:
            return self.fields(t[1:-1], generic, depth)
        if len(t) == 1:
            w = t[0][1]
            if t[0][0] == "string":
                return ["lit", plain_string(w)]
            if t[0][0] == "number":
                return ["lit", number(w)]
            if w in ("true", "false"):
                return ["lit", w == "true"]
            if w in ("number", "boolean", "string", "null", "undefined", "void"):
                return {"number": "int", "boolean": "bool", "string": "str", "null": "null"}.get(w, "undef")
            if w in generic:
                return go(tokens(generic[w])) if generic[w] else "int"
            return self.declared(w, depth)
        if len(t) == 2 and t[0][1] == "-" and t[1][0] == "number":
            return ["lit", -number(t[1][1])]
        if t[0][0] == "name" and t[1][1] == "<" and angle(t, 1) == len(t):
            w, args = t[0][1], split(t[2:-1])
            if w in ("Array", "ReadonlyArray", "Set", "ReadonlySet") and len(args) == 1:
                inner = go(args[0])
                return None if inner is None else ["set" if "Set" in w else "list", inner]
            if w in ("Readonly", "Required", "Partial", "NonNullable") and len(args) == 1:
                inner = go(args[0], 0)
                if w in ("Required", "Partial") and inner and inner[0] == "obj":
                    return ["obj", [[n, x, w == "Partial"] for n, x, _ in inner[1]]]
                return inner if w == "Readonly" else None
            if w in ("Record", "Map", "ReadonlyMap") and len(args) == 2:
                k, v = go(args[0]), go(args[1])
                if v is None or k is None:
                    return None
                if w != "Record":
                    return ["map", k, v]
                if k in ("str", "int"):
                    return ["record", v]
                keys = [x[1] for x in (k[1] if k[0] == "union" else [k]) if x[0] == "lit"]
                return ["obj", [[str(x), v, False] for x in keys]] if keys else None
        return None

    def declared(self, name, depth):
        at = self.by_name.get(name, [])
        if len(at) != 1:
            return None
        p = self.parts[at[0]]
        t = p["toks"][p["core"]:]
        if p["kind"] == "enum":
            return ["union", [["lit", v] for _, v in self.members(p)]]
        if p["kind"] == "type" and len(t) > 3 and t[2][1] == "=":
            return self.read([x for x in t[3:] if x[1] != ";" or x is not t[-1]], {}, depth + 1)
        if p["kind"] == "interface":
            at = next(k for k, x in enumerate(t) if x[1] == "{")
            own = self.fields(t[at + 1:matching(t, at)], {}, depth + 1)
            if own is None or at == 2:
                return own
            if t[2][1] != "extends":
                return None
            found = [self.read(x, {}, depth + 1) for x in split(t[3:at])]
            if not all(x and x[0] == "obj" for x in found):
                return None
            names = {f[0] for f in own[1]}
            return ["obj", [f for x in found for f in x[1] if f[0] not in names] + own[1]]
        return None

    def fields(self, t, generic, depth):
        out, now, level = [], [], 0
        rows = []
        for k, x in enumerate(t):           # separated by ; or , or a new line
            if x[0] == "punct" and level == 0 and x[1] in (";", ","):
                rows.append(now)
                now = []
                continue
            if now and level == 0 and x[4] and now[-1][1] not in (":", "|", "&", "?") and x[1] not in ("|", "&", ":", "?"):
                rows.append(now)
                now = []
            if x[0] == "punct":
                level += (x[1] in OPEN or x[1] == "<") - (x[1] in CLOSE or x[1] == ">")
            now.append(x)
        for r in [r for r in rows + [now] if r]:
            if r[0][1] == "readonly" and len(r) > 1 and r[1][1] not in (":", "?"):
                r = r[1:]
            if r[0][1] == "[" and len(r) > 5:       # [key: string]: number
                end = matching(r, 0)
                inner = self.read(r[end + 2:], generic, depth + 1)
                if inner is None or out or len([x for x in rows + [now] if x]) > 1:
                    return None
                return ["record", inner]
            name = plain_string(r[0][1]) if r[0][0] == "string" else r[0][1]
            optional = r[1][1] == "?"
            if r[1 + optional][1] != ":":
                return None                 # a method: no value can be made for it
            inner = self.read(r[2 + optional:], generic, depth + 1)
            if inner is None:
                if optional:
                    continue                # may be left out, and is
                return None
            out.append([name, inner, optional])
        return ["obj", out]


def top(p, sign):
    depth = 0
    for k, x in enumerate(p):
        if x[0] == "punct":
            if x[1] == sign and depth == 0:
                return k
            depth += (x[1] in OPEN or x[1] == "<") - (x[1] in CLOSE or x[1] == ">")
    return None


def plain_string(s):
    if "\\" in s and not re.fullmatch(r"(?:[^\\]|\\[nrt\\'\"])*", s, re.S):
        raise Unclear("a text with special signs")
    return ast.literal_eval(s)


def number(s):
    s = s.replace("_", "")
    return int(s, 0) if re.fullmatch(r"0[xXbBoO].*|0|[1-9]\d*", s) else float(s)


# --------------------------------------------------------------------------- values

class Undefined:
    """The value `undefined`, which JSON does not have."""

    def __repr__(self):
        return "undefined"


UNDEFINED = Undefined()


class Lookup(dict):
    """A Map; the keys stay what they are."""


class Members(list):
    """A Set."""


def make(tree, rng, basic, depth=0):
    """A value of the type. `basic(kind)` makes the plain ones."""
    if isinstance(tree, str):
        return {"null": None, "undef": UNDEFINED}[tree] if tree in ("null", "undef") else basic(tree)
    kind = tree[0]
    if kind == "lit":
        return tree[1]
    if kind == "union":
        return make(rng.choice(tree[1]), rng, basic, depth)
    if kind == "tuple":
        return [make(x, rng, basic, depth + 1) for x in tree[1]]
    many = rng.choice((0, 1, 1, 2, 3, 4)) if depth < 3 else rng.choice((0, 1))
    if kind == "list":
        return [make(tree[1], rng, basic, depth + 1) for _ in range(many)]
    if kind == "set":
        out = Members()
        for _ in range(many):
            x = make(tree[1], rng, basic, depth + 1)
            if x not in out:
                out.append(x)
        return out
    if kind == "record":
        return {basic("str"): make(tree[1], rng, basic, depth + 1) for _ in range(many)}
    if kind == "map":
        out = Lookup()
        for _ in range(many):
            k = make(tree[1], rng, basic, depth + 1)
            if not isinstance(k, (list, dict)):
                out[k] = make(tree[2], rng, basic, depth + 1)
        return out
    out = {}
    for name, inner, optional in tree[1]:
        if not optional or rng.random() < 0.6:
            out[name] = make(inner, rng, basic, depth + 1)
    return out


def literal(v):
    """The value in JavaScript."""
    if v is UNDEFINED:
        return "undefined"
    if isinstance(v, Lookup):
        return "new Map([%s])" % ", ".join("[%s, %s]" % (literal(k), literal(x)) for k, x in v.items())
    if isinstance(v, Members):
        return "new Set([%s])" % ", ".join(literal(x) for x in v)
    if isinstance(v, dict):         # ["__proto__"] as a computed key is an ordinary field
        return "({%s})" % ", ".join("[%s]: %s" % (json.dumps(str(k)), literal(x)) for k, x in v.items())
    if isinstance(v, list):
        return "[%s]" % ", ".join(literal(x) for x in v)
    return json.dumps(v)


def shown(v):
    """The value for a report, which is JSON."""
    if v is UNDEFINED:
        return "undefined"
    if isinstance(v, Lookup):
        return [[shown(k), shown(x)] for k, x in v.items()]
    if isinstance(v, dict):
        return {str(k): shown(x) for k, x in v.items()}
    if isinstance(v, list):
        return [shown(x) for x in v]
    return v


def nullable(tree):
    return tree in ("null", "undef") or isinstance(tree, list) and tree[0] == "union" and any(nullable(x) for x in tree[1])
