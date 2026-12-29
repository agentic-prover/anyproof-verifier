"""Whether a function of a crate is the same code in another build.

Kani compiles a crate in its own way: with cfg(kani), with debug assertions and overflow checks on, with its own compiler,
as a build that is not a test. A result about code that is chosen by one of these would speak about that build only.

  cfg(kani)            the copy that is checked has this name taken out of every cfg of the project, so the project's own
                       stubs, contracts, Arbitrary implementations and kani-only code are not there; Kani's settings in
                       Cargo.toml are taken out as well. A dependency with such code is a reason to claim nothing.
  debug assertions     Kani is asked a second time with them off (kani_project).
  overflow checks      a run with them on that finds no overflow is a run with them off; `cfg(overflow_checks)` is refused.
  test, panic, env!,   looked for in every function that was compiled for the check, and in everything else that can be
                       reached by name: functions the compiler itself may run or a test build adds, types with the traits they
  file!, line! ...     implement, constants, macros, imports, in every module of the crate and of packages named by path.
  build scripts        what they switched on in Kani's build is compared with a build by the user's own compiler.
Features and the kind of machine are the project's defaults and this machine; the result says so."""
import glob
import os
import re

from . import front_ts, kani_project as kp

STRING = re.compile(r'''b?r(#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?'(?:\\(?:x..|u\{[^}]*\}|.)|[^'\\\n])'|//[^\n]*|/\*.*?\*/''', re.S)
PLACE = re.compile(r"\b(env|option_env|file|line|column|dbg|include)\s*!\s*[(\[{]|\b(Location\s*::\s*caller)\b")
FIXED_ENV = re.compile(r'\s*"(CARGO_PKG_\w+|CARGO_CRATE_NAME|CARGO_BIN_NAME)"')
DERIVED = re.compile(r"\s*,\s*(derive\s*\(\s*([\w:]+\s*,?\s*)*\)|allow\s*\([^)]*\)|warn\s*\([^)]*\)|deny\s*\([^)]*\)|doc\b.*|\s|,)*$", re.S)
BUILD_ENV = re.compile(r"\b(PROFILE|DEBUG|OPT_LEVEL|CARGO_CFG_DEBUG_ASSERTIONS|\w*KANI\w*|\w*RUSTFLAGS|CARGO_CFG_PANIC|SystemTime|Instant)\b")


def mask(text):
    """The text with comments and literals blanked, at the same length."""
    return STRING.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)


def predicates(text, plain=None):
    """[(start, end, predicate, what follows it in a cfg_attr)] of every cfg in a text."""
    plain = mask(text) if plain is None else plain
    out = []
    for m in re.finditer(r"\bcfg(_attr)?\s*!?\s*\(", plain):
        k, depth, comma = m.end(), 1, None
        while k < len(plain) and depth:
            depth += (plain[k] in "([{") - (plain[k] in ")]}")
            if plain[k] == "," and depth == 1 and comma is None and m[1]:
                comma = k
            k += 1
        end = comma if comma is not None else k - 1
        out.append((m.end(), end, text[m.end():end], text[end:k - 1] if comma is not None else ""))
    return out


def without_kani(text):
    """The text with the name kani in every cfg made one that is never set. Nothing moves."""
    if "kani" not in text or "cfg" not in text:
        return text
    for a, b, pred, _ in reversed(predicates(text)):
        text = text[:a] + re.sub(r"\bkani\b", "ap_x", pred) + text[b:]
    return text


def holds(pred, test, crate):
    """A predicate's value in the build that is checked, with `test` on or off; None when it is not known here."""
    pred = pred.strip()
    m = re.match(r"(all|any|not)\s*\((.*)\)$", pred, re.S)
    if m:
        got = [holds(x, test, crate) for x in kp.split(m[2])]
        if m[1] == "not":
            return None if not got or got[0] is None else not got[0]
        want = m[1] == "any"
        return want if want in got else None if None in got else not want
    if pred == "test":
        return test
    if pred == "ap_x":
        return False
    f = re.match(r'feature\s*=\s*"([^"]*)"$', pred)
    if f:
        return f[1] in crate.on
    return kp.cfg_true(pred, kp.host_cfg(crate.env)) if re.match(r"target_|unix$|windows$", pred) else None


SAME = {"ToOwned", "ToString", "String", "Vec", "Box", "vec", "format"}        # what std's prelude calls by these names as well
TESTS = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]\s*(?:#\s*\[[^\]]*\]\s*)*mod\s+\$?\w+\s*\{")


def without_tests(text):
    """A macro's text without the modules of tests in it that can add nothing to the rest: no implementation, no macro."""
    at = 0
    while True:
        m = TESTS.search(mask(text), at)
        if not m:
            return text
        plain, k, depth = mask(text), m.end(), 1
        while k < len(plain) and depth:
            depth += (plain[k] == "{") - (plain[k] == "}")
            k += 1
        if depth or re.search(r"\b(impl|macro_rules|macro_use|macro_export|no_mangle|derive)\b", plain[m.end():k]):
            at = m.end()
        else:
            text = text[:m.start()] + re.sub(r"[^\n]", " ", text[m.start():k]) + text[k:]


KEYWORDS = set("as async await break const continue crate dyn else enum extern false fn for if impl in let loop macro_rules match mod move mut pub ref "
               "return self Self static struct super trait true type unsafe use where while cfg cfg_attr test ident expr ty tt pat path block item "
               "literal lifetime meta vis stmt".split())
# traits of std whose methods are all known here, and the names every type can answer to through std
PLAIN = {"Debug", "Display", "Clone", "Copy", "Default", "PartialEq", "Eq", "Hash", "PartialOrd", "Ord", "Send", "Sync", "From", "Error"}
PLAIN_METHODS = set("fmt clone clone_from default eq ne hash hash_slice cmp partial_cmp lt le gt ge max min clamp borrow borrow_mut into try_into from "
                    "try_from to_owned clone_into to_string type_id source description cause provide drop".split())


class Item:
    """A piece of the crate. `needs`: the names that must all be reached before it can be used."""

    span = None

    def __init__(self, text, attrs, own, needs=()):
        self.text, self.attrs, self.own, self.needs, self.words_ = without_tests(text) if own and "cfg" in text else text, attrs, own, needs, None

    def place(self, full, node, crate):
        """Marks an ordinary function that is part of this build: whether it can run is read from what was compiled. A const
        function can also run inside the compiler, which leaves no trace, and goes by its name."""
        head = kp.tx(node).split("{")[0]
        if node.type == "function_item" and not re.search(r"\bconst\b", head) and not any(
                holds(p, False, crate) is False for a in self.attrs for _, _, p, rest in predicates(a) if not rest):
            self.span = (os.path.realpath(full), node.start_point[0] + 1, node.end_point[0] + 1)
        return self

    def ran(self, lines):
        return any(self.span[1] <= n <= self.span[2] for n in lines.get(self.span[0], ()))

    def words(self):
        if self.words_ is None:
            plain = mask(self.text) + " " + " ".join(mask(a) for a in self.attrs)
            # a macro is used as name!, and is kept under that
            self.words_ = set(re.findall(r"[A-Za-z_]\w*", plain)) | {x + "!" for x in re.findall(r"([A-Za-z_]\w*)\s*!(?!=)", plain)} - {"macro_rules!"}
        return self.words_

    def why(self, crate):
        """What in this item is another thing in another build."""
        for part in self.attrs + [self.text]:
            for _, _, pred, rest in predicates(part):
                keys = set(re.findall(r"[a-z_]\w*", mask(pred))) - {"all", "any", "not"}
                if "$" in pred:
                    return "a cfg made by a macro"
                if keys & {"panic", "overflow_checks", "ub_checks", "sanitize", "relocation_model"}:
                    return "cfg(%s)" % pred.strip()[:60]
                if "test" in keys and self.own and not (rest and DERIVED.match(rest)):
                    a, b = holds(pred, True, crate), holds(pred, False, crate)
                    if a is None or a != b:
                        return "cfg(%s)" % pred.strip()[:60]
            plain = mask(part)
            for m in PLACE.finditer(plain):
                if m[1] == "env" and FIXED_ENV.match(part[m.end():]):
                    continue
                return m[2] or "%s!" % m[1]
        return None


class Reach:
    """Everything of the crate, and of packages it names by path, that a name can mean."""

    def __init__(self, crate):
        self.crate, self.items, self.always, self.std = crate, {}, [], []
        self.others = {}
        self.placed, self.macros, self.calls, self.varied, self.varied_names = [], [], [], set(), set()
        self.added, self.methods, self.kinds, self.renamed = [], [], set(), set()
        self.traits, self.own_traits, self.promised, self.made = {}, set(), set(), set()
        files = [(f, True, crate.gates.get(f, [])) for f in crate.modules]
        for d in crate.locals:
            for base, dirs, names in os.walk(d):
                dirs[:] = [x for x in dirs if x not in kp.SKIP | {"tests", "benches", "examples"}]
                files += [(os.path.join(base, n), False, []) for n in names if n.endswith(".rs") and n != "build.rs"]
        for full, own, gates in files:
            try:
                root = front_ts.parser("rust").parse(crate.text(full).encode()).root_node
            except (OSError, UnicodeDecodeError):
                continue
            for old, new in re.findall(r"\b(\w+)\s+as\s+([A-Za-z_]\w*)\s*[,;}]", mask(crate.text(full))):
                self.renamed.add(new)
                self.others.setdefault(old, set()).add(new)
            self.full = full
            self.level(root, list(gates), own, False)
        self.foreign_macros()
        for name, it in list(self.macros):
            for other in self.others.get(name[:-1], ()):
                self.macros.append((other + "!", it))
                self.add([other + "!"], it)
        moved = True        # macros that use one of those are such macros as well
        while moved:
            moved = False
            for name, it in self.macros:
                if id(it) not in self.varied and (it.why(crate) or self.varied_names & it.words() - {name}):
                    self.varied.add(id(it))
                    self.varied_names.add(name)
                    moved = True
        for it in self.calls:       # what such a macro makes can belong to a type that only the macro's text names
            for name, m in self.macros:
                if id(m) in self.varied and name in it.words():
                    self.add(self.spread(m), it)
        for it in self.added:           # methods that a build of tests adds to a type
            if self.shadows(*it.needs):
                self.add([it.needs[0]], it)
        for it in self.methods:         # an impl written on an alias: its type goes by other names too
            if it.needs[1] not in self.kinds or it.needs[1] in self.renamed:
                it.needs = it.needs[:1]
        for name, it in self.std:       # the same thing with and without the import, unless the crate has its own of that name
            if name in self.items:
                self.add([name], it)

    def spread(self, macro):
        """The names in a macro's text and in those of the macros it uses."""
        out, todo, done = set(), [macro], set()
        while todo:
            m = todo.pop()
            if id(m) not in done:
                done.add(id(m))
                # a parameter stands for what the call gives, and the call has its own names
                out |= m.words() - (set(re.findall(r"\$(\w+)", m.text)) - set(re.findall(r"(?<![$\w])([A-Za-z_]\w*)", mask(m.text))))
                todo += [x for n, x in self.macros if n in m.words()]
        return out - KEYWORDS

    def foreign_macros(self):
        """Macros that other packages offer are written out in this crate, with this crate's switches."""
        copy = os.path.realpath(self.crate.copy)
        for p in getattr(self.crate, "meta", {}).get("packages", []):
            home = os.path.realpath(os.path.dirname(p["manifest_path"]))
            if home.startswith(copy):
                continue
            for full in glob.glob(os.path.join(glob.escape(home), "src", "**", "*.rs"), recursive=True):
                with open(full, encoding="utf-8", errors="replace") as fh:
                    text = fh.read()
                if "macro_export" not in text:
                    continue
                todo = [front_ts.parser("rust").parse(text.encode()).root_node]
                while todo:
                    n = todo.pop()
                    if n.type == "macro_definition":
                        it, name = Item(kp.tx(n), [], True), kp.tx(n.child_by_field_name("name")) + "!"
                        self.macros.append((name, it))
                        self.add([name], it)
                    elif n.type in ("source_file", "mod_item", "declaration_list"):
                        todo += n.children

    def shadows(self, method, kind):
        """Whether a method added to a type can take the place of another one that the same call means without it."""
        if kind not in self.kinds or kind in self.renamed or method in PLAIN_METHODS or method in self.promised or method in self.made:
            return True
        return bool(self.traits.get(kind, set()) - PLAIN - self.own_traits)

    def add(self, names, item):
        for n in names:
            self.items.setdefault(n, []).append(item)

    def level(self, node, outer, own, testing):
        marks = []
        for n in node.children:
            if n.type == "attribute_item":
                marks.append(kp.tx(n))
                continue
            if "comment" in n.type:
                continue
            attrs, marks = outer + marks, []
            tests = testing or any(kp.test_only(a) for a in attrs)
            name = kp.tx(n.child_by_field_name("name")).replace("r#", "")
            body = n.child_by_field_name("body")
            if n.type == "mod_item":
                if body is not None:
                    self.level(body, attrs, own, tests)
            elif n.type == "impl_item":
                kind = re.findall(r"\w+", re.sub(r"<.*", "", kp.tx(n.child_by_field_name("type")).lstrip("&"), flags=re.S))
                head = kp.tx(n)[:body.start_byte - n.start_byte] if body is not None else kp.tx(n)
                trait = n.child_by_field_name("trait") is not None
                if trait:
                    self.traits.setdefault(kind[-1] if kind else "", set()).add(
                        re.findall(r"\w+", re.sub(r"<.*", "", kp.tx(n.child_by_field_name("trait")), flags=re.S))[-1])
                every = not kind or kind[-1] in [g[0] for g in kp.generics(n)[1]]       # an implementation for every type
                parts, inner = [], []
                for c in body.children if body is not None else []:
                    if c.type == "attribute_item":
                        inner.append(kp.tx(c))
                    elif "comment" not in c.type and c.is_named:
                        nm = kp.tx(c.child_by_field_name("name"))
                        # a method is of use only where both its name and its type are: a value of a type comes from a
                        # field, a signature or an expression that names the type or an alias of it
                        needs = () if every or not nm or trait else (nm, kind[-1])
                        it = Item(head + " " + kp.tx(c), attrs + inner, own, needs).place(self.full, c, self.crate)
                        self.placed += [it] if it.span else []
                        if needs:
                            self.methods.append(it)
                            if own and all(holds(p, False, self.crate) is False for a in attrs + inner for _, _, p, r in predicates(a) if not r) and any(
                                    kp.test_only(a) for a in attrs + inner) and not any(
                                    kp.tx(o.child_by_field_name("name")) == nm for o in body.children if o is not c):
                                self.added.append(it)
                                parts.append(it)
                                inner = []
                                continue
                        if needs or every or not nm:
                            self.add([nm] if nm else set(re.findall(r"\w+", kp.tx(c))), it)
                        parts.append(it)
                        inner = []
                # an operator, a conversion or a drop is called without its name; a method of the type itself is not
                # the head of an impl of the type itself adds nothing but its methods, each of which carries its switches
                for it in ([Item(head, attrs, own)] + parts if trait else []):
                    self.always.append(it) if every else self.add(kind[-1:], it)
            elif tests and testing:
                continue        # inside a module of tests: no name of the rest means it
            elif n.type == "trait_item":
                self.own_traits.add(name)
                self.promised |= {kp.tx(c.child_by_field_name("name")) for c in (body.children if body is not None else []) if c.child_by_field_name("name") is not None}
                it = Item(kp.tx(n), attrs, own)
                self.add({name} | {kp.tx(c.child_by_field_name("name")) for c in (body.children if body is not None else []) if c.child_by_field_name("name") is not None}, it)
            elif n.type in ("macro_invocation", "expression_statement", "use_declaration", "foreign_mod_item", "extern_crate_declaration"):
                if re.match(r"use\s+(std|alloc|core)::(\w+::)*(%s)\s*;$" % "|".join(SAME), kp.tx(n)):
                    self.std.append((kp.tx(n).rstrip("; ").split("::")[-1], Item(kp.tx(n), attrs, own)))
                    continue
                it = Item(kp.tx(n), attrs, own)
                self.add(set(re.findall(r"[A-Za-z_]\w*", mask(kp.tx(n)))) - {"use", "crate", "self", "super", "as", "pub"}, it)
                if "macro" in n.type or "expression" in n.type:
                    self.calls.append(it)
                if re.search(r"\binclude\s*!", mask(kp.tx(n))) or n.type == "use_declaration" and "*" in kp.tx(n) and any("test" in a for a in attrs) and not tests:
                    self.always.append(it)
            elif name:
                if n.type in ("struct_item", "enum_item", "union_item"):
                    self.kinds.add(name)
                    self.traits.setdefault(name, set()).update(
                        w for a in attrs for d in re.findall(r"\bderive\s*\(([^)]*)\)", a) for w in re.findall(r"(\w+)\s*(?:,|$)", d))
                if n.type == "macro_definition":        # what a macro may define
                    self.made |= set(re.findall(r"\bfn\s+(\w+)", mask(kp.tx(n))))
                it = Item(kp.tx(n), attrs, own).place(self.full, n, self.crate)
                self.placed += [it] if it.span else []
                name += "!" if n.type == "macro_definition" else ""
                self.macros += [(name, it)] if n.type == "macro_definition" else []
                self.add([name], it)

    def why(self, f, more="", lines=None):
        """What a function can reach that is another thing in another build, or None. more: the text that calls it; lines:
        {file: lines} of the code that was compiled for it, where that is known."""
        first = Item(kp.tx(f.node) + " " + (f.owner or "") + " " + (f.trait or ""), f.attrs + self.crate.gates.get(self.crate.path, []), True)
        todo, seen, known, waiting = [(it, ()) for it in [first, Item(more, [], False)] + self.always], set(), set(), {}
        if lines is not None:
            todo += [(it, ()) for it in self.placed if it.ran(lines)]
        while todo:
            it, way = todo.pop(0)
            if id(it) in seen:
                continue
            if lines is not None and it.span and not it.ran(lines):
                continue
            left = [] if lines is not None and it.span else [n for n in it.needs if n not in known]
            if left:
                waiting.setdefault(left[0], []).append((it, way))
                continue
            seen.add(id(it))
            why = it.why(self.crate)
            if why:
                return "it can reach %s, which is another thing in another build, near `%s`%s" % (
                    why, re.sub(r"\s+", " ", it.text)[:50], " (by the names %s)" % ", ".join(way[-6:]) if way else "")
            for w in sorted(it.words() - known):
                known.add(w)
                todo += [(x, way + (w,)) for x in self.items.get(w, [])] + waiting.pop(w, [])
        return None


def flags_given(crate):
    """Compiler switches of the project that Kani's build does not take over."""
    for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS"):
        if "cfg" in crate.env.get(k, ""):
            return "%s switches code on or off" % k
    places, d = [os.environ.get("CARGO_HOME") or os.path.expanduser("~/.cargo")], crate.root
    while True:
        places.append(os.path.join(d, ".cargo"))
        if os.path.dirname(d) == d:
            break
        d = os.path.dirname(d)
    for p in places:
        for n in ("config", "config.toml"):
            try:
                with open(os.path.join(p, n), encoding="utf-8") as fh:
                    if re.search(r"^[^#\n]*rustflags[^#]*(--cfg|debug-assertions|overflow-checks)", fh.read(), re.M):
                        return "cargo's configuration gives the compiler switches that Kani's build does not take over"
            except (OSError, UnicodeDecodeError):
                continue
    return None


def switched(folder):
    """{package: {cfg}} that build scripts switched on, by the newest run of each."""
    out, when = {}, {}
    for base, _, files in os.walk(folder):
        for n in files:
            if n not in ("output", "stdout"):
                continue
            full = os.path.join(base, n)
            m = re.search(r"/build/([^/]+?)(?:-[0-9a-f]{16})?/", full + "/")
            if not m:
                continue
            t = os.path.getmtime(full)
            if t >= when.get(m[1], 0):
                with open(full, encoding="utf-8", errors="replace") as fh:
                    out[m[1]] = set(re.findall(r"^cargo::?rustc-cfg=(.*?)\s*$", fh.read(), re.M))
                when[m[1]] = t
    return out


def crate_wide(crate):
    """A reason that holds for every function of the crate, or None."""
    why = flags_given(crate)
    if why:
        return why
    copy = os.path.realpath(crate.copy)
    scripts = False
    for p in crate.meta["packages"]:
        home = os.path.realpath(os.path.dirname(p["manifest_path"]))
        mine = home.startswith(copy)
        for t in p["targets"]:
            if "custom-build" in t["kind"]:
                scripts = True
                if mine:
                    with open(t["src_path"], encoding="utf-8", errors="replace") as fh:
                        m = BUILD_ENV.search(kp.one_line(fh.read()))
                    if m:
                        return "its build script asks for %s" % m[1]
        if mine:
            continue
        for full in glob.glob(os.path.join(glob.escape(home), "**", "*.rs"), recursive=True):
            if re.search(r"/(tests|benches|examples)/", full[len(home):]):
                continue
            with open(full, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
            if "kani" in text and "cfg" in text and any(re.search(r"\bkani\b", x[2]) for x in predicates(text)) and not harmless(text):
                return "the dependency %s has code of its own for Kani" % p["name"]
    if scripts:
        ours = crate.user_build()
        if ours is None:
            return "the build scripts could not be compared with those of a build by the user's own compiler"
        theirs = switched(os.path.join(crate.home, "target"))
        for name in sorted(set(ours) & set(theirs)):
            if ours[name] != theirs[name]:
                return "the build script of %s switches on other code for another compiler (%s)" % (
                    name, ", ".join(sorted(ours[name] ^ theirs[name]))[:80])
        if set(ours) - set(theirs):
            return "the build scripts of Kani's build could not be read"
    return None


def harmless(text):
    """Whether every piece of code for Kani in a dependency is a module of proofs, or an implementation of Kani's own trait."""
    root = front_ts.parser("rust").parse(text.encode()).root_node
    seen, todo = 0, [root]
    while todo:
        n = todo.pop()
        marks = []
        for c in n.children:
            if c.type == "attribute_item":
                marks.append(kp.tx(c))
                continue
            about = [a for a in marks if any(re.search(r"\bkani\b", x[2]) for x in predicates(a))]
            if about and "comment" not in c.type:
                marks = []
                seen += len(about)
                if any(not re.match(r"#\[\s*cfg\s*\(\s*kani\s*\)\s*\]$", a) for a in about):
                    return False
                body = c.child_by_field_name("body")
                if c.type == "impl_item" and re.match(r"(::)?kani\s*::", kp.tx(c.child_by_field_name("trait"))):
                    continue
                if c.type != "mod_item" or body is None or re.search(r"\bmacro_rules\b|\bno_mangle\b", kp.tx(body)):
                    return False
                if any(x.type == "impl_item" and not re.match(r"(::)?kani\s*::", kp.tx(x.child_by_field_name("trait"))) for x in body.children):
                    return False
                continue
            if "comment" not in c.type:
                marks = []
            todo.append(c)
    return seen == sum(1 for x in predicates(text) if re.search(r"\bkani\b", x[2]))


def own_copies(text, name):
    """The text with `mut x: T` parameters of `fn name` written as `x: T` and a first statement `let mut x: T = x;`, on the same
    lines. In Rust the two mean the same; several verifiers take only the second. Unchanged when there is none or it is not plain."""
    seen = mask(text)
    heads = [m for m in re.finditer(r"\bfn\s+%s\s*\(" % re.escape(name), seen)]
    if len(heads) != 1:
        return text
    start = at = heads[0].end()
    depth, starts = 1, [start]
    while at < len(seen) and depth:
        depth += {"(": 1, "[": 1, "<": 1, ")": -1, "]": -1, ">": 0 if seen[at - 1] == "-" else -1}.get(seen[at], 0)
        if seen[at] == "," and depth == 1:
            starts.append(at + 1)
        at += 1
    close, opened = at - 1, seen.find("{", at)
    if depth or opened < 0 or ";" in seen[close:opened]:
        return text
    lets, out = [], list(text)
    for a, b in zip(starts, starts[1:] + [close + 1]):
        m = re.match(r"\s*(mut\s+)(\w+)\s*:\s*([\w<> \[\]]+?)\s*$", seen[a:b - 1])
        if m:
            lets.append(" let mut %s: %s = %s;" % (m[2], m[3], m[2]))
            for i in range(a + m.start(1), a + m.end(1)):
                out[i] = " " if out[i] != "\n" else "\n"
        elif re.match(r"\s*mut\b", seen[a:b - 1]):
            return text
    return "".join(out[:opened + 1]) + "".join(lets) + "".join(out[opened + 1:]) if lets else text


def with_own_copies(check):
    """For the `check` of a verifier that refuses `mut` parameters: it gets `own_copies`, and its answer says so."""
    def run(self, text, lang, func, spec, options):
        given = own_copies(text, func)
        res = check(self, given, lang, func, spec, options)
        if res and given != text:
            res["reason"] = str(res.get("reason") or "").replace("copied unchanged", "copied with each `mut` parameter as a local variable of the same name")
        return res
    return run
