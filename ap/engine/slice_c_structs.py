"""C functions that are given structs, by pointer or by value, and use plain members of them.

A member that the function uses becomes an input of its own; the rest of the struct is left out. This is only right while
the function reaches the struct in one way, member by member: any other use of the pointer (arithmetic, a cast, keeping it,
handing it to code outside, taking an address, a second pointer to the same type that could be the same object) is refused.
"""
import re

from . import front_ts
from .slice_c import declared, is_type, refuse, tx, walk

ZERO = re.compile(r"\(*\s*(?:\(\s*void\s*\*\s*\)\s*)?\(?\s*0[UL]*\s*\)*")
JOIN = "__"


def body_of(name, scopes):
    """(the node of the struct's member list, whether the name is a pointer to it) for a type name, or None."""
    pointer, seen = False, set()
    while name not in seen:
        seen.add(name)
        if name.startswith("struct "):
            return next(((s.structs[name[7:]], pointer) for s in scopes if name[7:] in s.structs), None)
        d = next((s.typedefs[name] for s in scopes if name in s.typedefs), None)
        if d is None:
            return None
        kind, how = d
        if how.type == "pointer_declarator" and not pointer and how.child_by_field_name("declarator").type == "type_identifier":
            pointer = True
        elif how.type != "type_identifier":
            return None
        if kind.type == "struct_specifier":
            if kind.child_by_field_name("body") is not None:
                return kind.child_by_field_name("body"), pointer
            name = "struct " + tx(kind.child_by_field_name("name"))
        elif kind.type == "type_identifier":
            name = tx(kind)
        else:
            return None
    return None


def members(body):
    """{member: the text of its type} for the plain members; a member of another form is left out and cannot be used."""
    out = {}
    for f in body.named_children:
        if f.type != "field_declaration" or any(c.type == "bitfield_clause" for c in f.children) or \
                any(tx(c) == "volatile" for c in f.children):
            continue
        for d in f.children_by_field_name("declarator"):
            if d.type == "field_identifier":
                out[tx(d)] = f.child_by_field_name("type")
    return out


class Structs:
    def __init__(self, found, target, scopes):
        """What the kept functions do with structs, or a refusal."""
        self.found, self.target, self.scopes = found, target, scopes
        self.names, self.bodies, self.used, self.params, self.asked = {}, {}, {}, {}, {}
        self.written, self.writes = set(), False        # members that are assigned; is anything but a local assigned?
        for f, (n, _) in found.items():
            self.params[f] = self.parameters(f, n)
        for f, (n, _) in found.items():
            self.uses(f, n)
        given = [p for p in self.params[target] if p[1] and p[2]]
        plain = [p for p in self.params[target] if p[1] is None and p[3].child_by_field_name("declarator") is not None
                 and p[3].child_by_field_name("declarator").type in ("pointer_declarator", "array_declarator")]
        if given and plain and self.writes:
            refuse("%s writes through a pointer, and %s could point into %s" % (target, plain[0][0], given[0][0]))
        for key, fields in self.used.items():
            known = members(self.bodies[key])
            for m in fields:
                if m not in known:
                    refuse("it uses the member %s, which is not a plain number of its struct" % m)
                self.asked[(key, m)] = known[m]

    def key(self, name):
        name = " ".join(name.split())
        if name not in self.names:
            got = body_of(name, self.scopes)
            self.names[name] = None if got is None else ("%d" % got[0].start_byte + ("a" if got[0].id in self.scopes[0].ids else "b"), got[1])
            if got:
                self.bodies[self.names[name][0]] = got[0]
        return self.names[name]

    def parameters(self, f, n):
        """[(name, struct key or None, is a pointer, may not be written)] of a function."""
        d = n.child_by_field_name("declarator")
        while d.type != "function_declarator":
            d = d.child_by_field_name("declarator")
        out = []
        for p in d.child_by_field_name("parameters").named_children:
            if p.type != "parameter_declaration":
                continue
            t, how = p.child_by_field_name("type"), p.child_by_field_name("declarator")
            got = self.key(tx(t)) if t.type in ("type_identifier", "struct_specifier") and not (is_type(t) and self.key(tx(t)) is None) else None
            if got is None:
                out.append((declared(how)[0] if how is not None else None, None, False, p))
                continue
            stars, x = got[1], how
            while x is not None and x.type == "pointer_declarator":
                stars += 1
                x = x.child_by_field_name("declarator")
            if x is None or x.type != "identifier" or stars > 1:
                refuse("the parameter %s of %s is more than one struct or a pointer to one" % (tx(p)[:40], f))
            out.append((tx(x), got[0], bool(stars), p))
            self.used.setdefault(got[0], set())
        return out

    def uses(self, f, n):
        mine = {name: (key, pointer) for name, key, pointer, _ in self.params[f] if key}
        kinds = [key for key, pointer in mine.values() if pointer]
        head = {x.id for x in walk(n.child_by_field_name("declarator"))}
        head |= {y.id for x in walk(n) if x.type == "sizeof_expression" for y in walk(x)}       # the compiler gives its value
        for x in walk(n):
            left = x.child_by_field_name("left") if x.type == "assignment_expression" else \
                x.child_by_field_name("argument") if x.type == "update_expression" else None
            while left is not None and left.type == "parenthesized_expression":
                left = left.named_children[0]
            if left is not None and left.type == "field_expression":
                self.written.add(tx(left.child_by_field_name("field")))
            self.writes = self.writes or left is not None and left.type != "identifier"
        for x in walk(n):
            if x.id in head:
                continue
            if x.type in ("type_identifier", "struct_specifier") and self.key(tx(x)):
                refuse("%s has a struct of its own" % f)
            if x.type in ("declaration",) and any(declared(d)[0] in mine for d in x.children_by_field_name("declarator")):
                refuse("%s has a local with the name of a parameter" % f)
            if x.type != "identifier" or tx(x) not in mine:
                continue
            key, pointer = mine[tx(x)]
            up = x.parent
            child = x
            while up.type == "parenthesized_expression" and up.parent.type not in ("if_statement", "while_statement", "do_statement"):
                child, up = up, up.parent
            if up.type == "field_expression" and up.child_by_field_name("argument").id == child.id:
                over = up.parent
                while over.type == "parenthesized_expression":
                    over = over.parent
                if over.type == "pointer_expression" and tx(over).startswith("&"):
                    refuse("%s takes the address of a member" % f)
                self.used[key].add(tx(up.child_by_field_name("field")))
                continue
            if up.type == "argument_list" and up.parent.child_by_field_name("function").type == "identifier":
                g = tx(up.parent.child_by_field_name("function"))
                at = [c.id for c in up.named_children].index(child.id)
                if g in self.params and at < len(self.params[g]) and self.params[g][at][1] == key and self.params[g][at][2] == pointer:
                    if pointer or g == f:
                        continue
            if pointer:
                if up.type == "binary_expression" and tx(up.child_by_field_name("operator")) in ("==", "!="):
                    other = up.child_by_field_name("right") if up.child_by_field_name("left").id == child.id else up.child_by_field_name("left")
                    if ZERO.fullmatch(tx(other)):
                        continue
                if up.type == "unary_expression" and tx(up.child_by_field_name("operator")) == "!" or \
                        up.type == "binary_expression" and tx(up.child_by_field_name("operator")) in ("&&", "||") or \
                        up.type in ("parenthesized_expression", "if_statement", "while_statement", "for_statement") or \
                        up.type == "conditional_expression" and up.child_by_field_name("condition").id == child.id:
                    continue
            refuse("%s uses %s other than through its members" % (f, tx(x)))
        if len(kinds) != len(set(kinds)):
            refuse("%s is given two pointers to one kind of struct, which can be the same object" % f)

    def tested(self):
        """Is some pointer to a struct compared with null? Then null is one of the inputs."""
        for f, (n, _) in self.found.items():
            mine = {name for name, key, pointer, _ in self.params[f] if key and pointer}
            for x in walk(n.child_by_field_name("body")):
                if x.type == "identifier" and tx(x) in mine:
                    up = x.parent
                    while up.type == "parenthesized_expression" and up.parent.type not in ("if_statement", "while_statement", "do_statement"):
                        up = up.parent
                    if up.type not in ("field_expression", "argument_list"):
                        return True
        return False

    def text_of(self, key):
        return "struct ap_s%s" % re.sub(r"\W", "", key)

    def types(self):
        """{name of a type in the functions: what is written for it in the cut text}"""
        return {name: self.text_of(got[0]) + (" *" if got[1] else "") for name, got in self.names.items() if got}

    def definitions(self, plain):
        """The structs with the members that are used; `plain` gives the type of a member in C's own words."""
        out = []
        for key, fields in sorted(self.used.items()):
            rows = ["%s %s;" % (plain(self.asked[(key, m)]), m) for m in sorted(fields)]
            out.append("%s { %s };" % (self.text_of(key), " ".join(rows) or "int ap_nothing;"))
        return out

    def asserted(self, plain):
        """For the project's own compiler: every member that is used has the type that the cut text gives it."""
        out = []
        for name, got in self.names.items():
            for m in sorted(self.used.get(got[0], ())) if got else ():
                kind = plain(self.asked[(got[0], m)])
                either = "%s: 1, char: 1" % kind if kind == "signed char" else "%s: 1" % kind
                out.append('_Static_assert(_Generic(((%s%s)0)->%s, %s, default: 0), "%s");' % (
                    name, "" if got[1] else " *", m, either, m))
        return " ".join(out)

    def flat(self, text, plain):
        """The target's text with its struct parameters given member by member, and {new name: how it is written in C}."""
        own = [p for p in self.params[self.target] if p[1]]
        if not own:
            return text, {}, []
        null, shown, notes = self.tested(), {}, []
        root = front_ts.parser("c").parse(text.encode()).root_node
        n = next(x for x in walk(root) if x.type == "function_definition")
        d = n.child_by_field_name("declarator")
        while d.type != "function_declarator":
            d = d.child_by_field_name("declarator")
        rows = [p for p in d.child_by_field_name("parameters").named_children if p.type == "parameter_declaration"]
        data, edits, first = text.encode(), [], []
        words = set(re.findall(r"\w+", text))
        for (name, key, pointer, _), node in zip(self.params[self.target], rows):
            if key is None:
                continue
            parts = []
            if pointer and null:
                parts.append("_Bool %s%sgiven" % (name, JOIN))
                shown["%s%sgiven" % (name, JOIN)] = "%s != NULL" % name
            elif pointer:
                notes.append("%s is not null and points to an object" % name)
            for m in sorted(self.used[key]):
                new = name + JOIN + m
                parts.append("%s %s" % (plain(self.asked[(key, m)]), new))
                shown[new] = name + ("->" if pointer else ".") + m
            if any(w.startswith(name + JOIN) for w in words):
                refuse("the names of the function cannot be told from those of its members")
            if not parts:
                parts, at = ["int %s%sunused" % (name, JOIN)], None
                shown["%s%sunused" % (name, JOIN)] = name
            edits.append((node.start_byte, node.end_byte, ", ".join(parts)))
            kind, at = self.text_of(key), name + JOIN + "at" if pointer else name
            first.append("%s %s;" % (kind, at) + "".join(" %s.%s = %s;" % (at, m, name + JOIN + m) for m in sorted(self.used[key])))
            if pointer and null:
                first.append("%s *%s = 0; if (%s%sgiven) %s = &%s;" % (kind, name, name, JOIN, name, at))
            elif pointer:
                first.append("%s *%s = &%s;" % (kind, name, at))
        body = n.child_by_field_name("body").start_byte + 1
        edits.append((body, body, " " + " ".join(first)))
        for a, b, new in sorted(edits, reverse=True):
            data = data[:a] + (new + "\n" * data[a:b].count(b"\n")).encode() + data[b:]
        return data.decode(), shown, notes


def clause(text, shown):
    """A clause of the contract with p->m written as the input it became."""
    for new, old in sorted(shown.items(), key=lambda x: -len(x[1])):
        if old.endswith("!= NULL"):
            p = re.escape(old[:-8])
            text = re.sub(r"\b%s\s*!=\s*(?:NULL|null|0)\b" % p, "(%s == True)" % new, text)
            text = re.sub(r"\b%s\s*==\s*(?:NULL|null|0)\b" % p, "(%s == False)" % new, text)
        else:
            parts = re.split(r"(->|\.)", old)
            text = re.sub(r"\b%s\s*%s\s*%s\b" % (re.escape(parts[0]), re.escape(parts[1]) if len(parts) > 1 else "",
                                               re.escape(parts[2]) if len(parts) > 2 else ""), new, text) if len(parts) > 1 else text
    return text
