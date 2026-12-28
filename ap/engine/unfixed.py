"""C and C++ expressions whose value the language does not fix.

`g(i++, i++)` and `h(&x) + h(&x)` depend on the order in which a compiler evaluates the parts, and `&a < &b` on where it
puts the variables. A run, and a prover that reads one compiler's output, see one choice and would call it a proof.

The parts of an expression that have no order between them are compared by what they read and write. "*" stands for all
memory behind pointers and in arrays; a function of the file is said to touch it when its body, or one it calls, does.
"""
import re

from .front_ts import F, named, parser, tx

LOOSE = {"binary_expression", "call_expression", "subscript_expression", "initializer_list", "assignment_expression"}
ORDERED = {"&&", "||"}
RELATIONS = {"<", ">", "<=", ">=", "-", "==", "!="}
WRITES = re.compile(r"\+\+|--|(?<![=!<>])=(?!=)")


class Unfixed(Exception):
    pass


def _strip(n):
    while n is not None and n.type in ("parenthesized_expression", "cast_expression"):
        n = F(n, "value") if n.type == "cast_expression" else (named(n) or [None])[0]
    return n


def _op(n):
    o = F(n, "operator")
    return tx(o) if o is not None else ""


class File:
    def __init__(self, bodies, macros):
        self.bodies, self.macros, self.known = bodies, macros, {}

    def touches(self, name, visiting=()):
        """(reads memory, writes memory) for a function of the file; both for any other."""
        if name in self.known:
            return self.known[name]
        if name not in self.bodies:
            return True, True
        if name in visiting:
            return False, False
        reads = writes = False
        for node in self.bodies[name]:
            for x in _all(F(node, "body")):
                if x.type == "subscript_expression" or x.type == "field_expression" or (
                        x.type == "pointer_expression" and _op(x) == "*"):
                    reads = True
                    up = x
                    while up.parent is not None and up.parent.type in ("parenthesized_expression", "field_expression", "subscript_expression"):
                        up = up.parent
                    p = up.parent
                    if p is not None and (p.type == "update_expression" or p.type == "assignment_expression" and F(p, "left") == up):
                        writes = True
                elif x.type == "call_expression":
                    r, w = self.touches(tx(F(x, "function")), visiting + (name,))
                    reads, writes = reads or r, writes or w
        if not visiting:
            self.known[name] = reads, writes
        return reads, writes


def _all(n):
    todo = [n] if n is not None else []
    while todo:
        x = todo.pop()
        yield x
        todo += x.children


def _clash(parts, what):
    for i, (r1, w1) in enumerate(parts):
        for r2, w2 in parts[i + 1:]:
            both = (w1 & (r2 | w2)) | (w2 & r1)
            if both:
                name = sorted(both)[0]
                raise Unfixed("the value of `%s` depends on the order in which its parts are evaluated, which C does not fix"
                              % " ".join(what.split())[:80])


def effects(n, file, arrays):
    """(names read, names written) by an expression. Raises Unfixed."""
    if n is None:
        return set(), set()
    go = lambda x: effects(x, file, arrays)
    t = n.type
    if t == "identifier":
        name = tx(n)
        body = file.macros.get(name)
        if body is not None and WRITES.search(body):
            raise Unfixed("the macro %s changes something inside an expression" % name)
        return {name}, set()
    if t in ("parenthesized_expression", "cast_expression"):
        return go(_strip(n))
    if t in ("sizeof_expression", "alignof_expression", "number_literal", "string_literal", "char_literal", "true", "false", "null"):
        return set(), set()
    if t == "pointer_expression":
        inner = F(n, "argument")
        r, w = go(inner)
        if _op(n) == "&":
            x = _strip(inner)
            return (r - {tx(x)}, w) if x is not None and x.type == "identifier" else (r - {"*"}, w)
        return r | {"*"}, w
    if t == "subscript_expression":
        a, b = go(F(n, "argument")), go(F(n, "index") or (named(n) + [None, None])[1])
        _clash([a, b], tx(n))
        return a[0] | b[0] | {"*"}, a[1] | b[1]
    if t == "field_expression":
        r, w = go(F(n, "argument"))
        return r | {"*"}, w
    if t == "update_expression":
        x = _strip(F(n, "argument"))
        r, w = go(x)
        return r, w | ({tx(x)} if x is not None and x.type == "identifier" else {"*"})
    if t == "assignment_expression":
        left, right = _strip(F(n, "left")), go(F(n, "right"))
        r, w = go(left)
        plain = left is not None and left.type == "identifier"
        if plain:
            target = {tx(left)}
            if target & right[1] and tx(left) not in _by_call(F(n, "right"), file):
                raise Unfixed("`%s` changes %s twice without an order between the two" % (" ".join(tx(n).split())[:80], tx(left)))
            return (r if _op(n) != "=" else set()) | right[0], w | right[1] | target
        _clash([(r - {"*"} if _op(n) == "=" else r, w), right], tx(n))
        return r | right[0], w | right[1] | {"*"}
    if t == "call_expression":
        name, args = tx(F(n, "function")), named(F(n, "arguments"))
        parts = [go(a) for a in args]
        if name in file.macros and any(w for _, w in parts):
            raise Unfixed("the macro %s is given an expression that changes something" % name)
        if name in file.macros and WRITES.search(file.macros[name]) and n.parent is not None and n.parent.type != "expression_statement":
            raise Unfixed("the macro %s changes something inside an expression" % name)
        _clash(parts, tx(n))
        r, w = set().union(*[p[0] for p in parts]), set().union(*[p[1] for p in parts])
        if name not in file.macros:
            reads, writes = file.touches(name)
            given = {tx(_strip(F(x, "argument"))) for a in args for x in _all(a) if x.type == "pointer_expression" and _op(x) == "&"
                     and _strip(F(x, "argument")) is not None and _strip(F(x, "argument")).type == "identifier"}
            handles = given or any(_is_pointer(a, arrays) for a in args)
            if handles and reads:
                r |= given | {"*"}
            if handles and writes:
                w |= given | {"*"}
        return r, w
    if t == "conditional_expression" or t == "comma_expression" or t == "binary_expression" and _op(n) in ORDERED:
        parts = [go(c) for c in named(n)]
        return set().union(*[p[0] for p in parts]), set().union(*[p[1] for p in parts])
    parts = [go(c) for c in named(n)]
    if t in LOOSE:
        _clash(parts, tx(n))
    return set().union(set(), *[p[0] for p in parts]), set().union(set(), *[p[1] for p in parts])


def _by_call(n, file):
    """Names that only a called function changes, through a pointer: a call ends before the assignment around it."""
    out, direct = set(), set()
    for x in _all(n):
        if x.type in ("update_expression", "assignment_expression"):
            y = _strip(F(x, "argument") or F(x, "left"))
            if y is not None:
                direct.add(tx(y))
        elif x.type == "call_expression":
            for a in _all(F(x, "arguments")):
                if a.type == "pointer_expression" and _op(a) == "&":
                    y = _strip(F(a, "argument"))
                    if y is not None:
                        out.add(tx(y))
    return out - direct


def _is_pointer(n, pointers):
    n = _strip(n)
    if n is None:
        return False
    if n.type == "identifier":
        return tx(n) in pointers
    if n.type == "pointer_expression":
        return _op(n) == "&"
    if n.type == "binary_expression":
        return any(_is_pointer(c, pointers) for c in (F(n, "left"), F(n, "right")))
    if n.type == "update_expression":
        return _is_pointer(F(n, "argument"), pointers)
    return n.type == "conditional_expression" and any(_is_pointer(c, pointers) for c in named(n)[1:])


def _objects(n, roots, seen=()):
    """The objects a pointer expression can point into; {"?"} when that is not clear."""
    n = _strip(n)
    if n is None:
        return {"?"}
    if n.type == "identifier":
        name = tx(n)
        if name in seen or name not in roots:
            return set() if name in seen else {"?"}
        return set().union(set(), *[_objects(e, roots, seen + (name,)) if not isinstance(e, str) else {e} for e in roots[name]])
    if n.type == "pointer_expression" and _op(n) == "&":
        x = _strip(F(n, "argument"))
        while x is not None and x.type in ("subscript_expression", "field_expression"):
            x = _strip(F(x, "argument"))
        if x is not None and x.type == "identifier":
            return _objects(x, roots, seen) if tx(x) in roots else {"&" + tx(x)}
        return {"?"}
    if n.type == "binary_expression" and _op(n) in "+-":
        sides = [c for c in (F(n, "left"), F(n, "right")) if _is_pointer(c, roots)]
        return _objects(sides[0], roots, seen) if len(sides) == 1 else {"?"}
    if n.type == "update_expression":
        return _objects(F(n, "argument"), roots, seen)
    if n.type == "conditional_expression":
        return set().union(set(), *[_objects(c, roots, seen) for c in named(n)[1:]])
    return {"?"}


def _declared(node):
    """{pointer or array: what it can point to} for the parameters and locals of a function."""
    roots = {}
    for x in _all(node):
        if x.type not in ("pointer_declarator", "array_declarator"):
            continue
        inner = x
        while inner is not None and inner.type != "identifier":
            inner = F(inner, "declarator") or (named(inner)[0] if inner.type == "parenthesized_declarator" and named(inner) else None)
        if inner is None or x.parent is not None and x.parent.type == "function_definition":
            continue
        name, up = tx(inner), x
        while up.parent is not None and up.parent.type in ("pointer_declarator", "array_declarator", "parenthesized_declarator"):
            up = up.parent
        p = up.parent
        held = roots.setdefault(name, [])
        if p is not None and p.type == "parameter_declaration":
            held.append("parameter " + name)
        elif x.type == "array_declarator":
            held.append("array " + name)
        elif p is not None and p.type == "init_declarator" and F(p, "value") is not None:
            held.append(F(p, "value"))
    for x in _all(node):
        if x.type == "assignment_expression" and _op(x) == "=":
            left = _strip(F(x, "left"))
            if left is not None and left.type == "identifier" and tx(left) in roots:
                roots[tx(left)].append(F(x, "right"))
    return roots


def _places(node):
    roots = _declared(node)
    for x in _all(F(node, "body")):
        if x.type != "binary_expression" or _op(x) not in RELATIONS:
            continue
        a, b = F(x, "left"), F(x, "right")
        if not (_is_pointer(a, roots) and _is_pointer(b, roots)):
            continue
        if _op(x) in ("==", "!=") and not any(y.type in ("binary_expression", "update_expression") for y in (_strip(a), _strip(b))):
            continue
        objects = _objects(a, roots) | _objects(b, roots)
        if len(objects) > 1 or "?" in objects:
            raise Unfixed("`%s` compares places in memory that are not in the same object, as far as can be seen; C does not "
                          "fix the answer" % " ".join(tx(x).split())[:80])
    return roots


def reason(nodes, bodies, macros):
    """Why some value in these function definitions is not fixed by the language, or None."""
    file = File(bodies, macros)
    try:
        for node in nodes:
            roots = _places(node)
            todo = [F(node, "body")]
            while todo:
                n = todo.pop()
                if n is None:
                    continue
                if n.type.endswith("_expression") or n.type in ("initializer_list", "identifier"):
                    effects(n, file, roots)
                else:
                    todo += n.children
    except Unfixed as e:
        return str(e)
    return None


# ------------------------------------------------------------------------------------ variables without a value

class _Unset(Exception):
    pass


ALL = None          # "every variable": the state after a return, a break or a continue


def _meet(a, b):
    return b if a is ALL else a if b is ALL else a & b


def _join(a, b):
    return ALL if a is ALL else a | b


class _Assigned:
    """Which local variables surely have a value at each point. What is not followed (arrays, structures, an address that
    is taken, goto, a macro with statements) counts as unset."""

    def __init__(self, macros):
        self.macros, self.open, self.jumps = macros, set(), False

    def expr(self, n, have):
        if n is None or n.type in ("sizeof_expression", "alignof_expression", "type_descriptor", "field_identifier"):
            return have
        t = n.type
        if t == "identifier":
            name = tx(n)
            if re.search(r"[;={]|\b(?:int|long|short|char|unsigned|signed|float|double|struct|bool|_Bool)\b", self.macros.get(name, "")):
                raise _Unset("the macro %s" % name)
            if name in self.open and have is not ALL and name not in have:
                raise _Unset(name)
            return have
        if t == "assignment_expression":
            left = _strip(F(n, "left"))
            have = self.expr(F(n, "right"), have)
            if left is not None and left.type == "identifier":
                return _join(have if _op(n) == "=" else self.expr(left, have), {tx(left)})
            return self.expr(left, have)
        if t == "conditional_expression" or t == "binary_expression" and _op(n) in ORDERED:
            parts = named(n)
            have = self.expr(parts[0], have)
            for c in parts[1:]:
                self.expr(c, have)
            return have
        for c in named(n):
            have = self.expr(c, have)
        return have

    def declare(self, n, have):
        for d in n.children_by_field_name("declarator"):
            value = F(d, "value") if d.type == "init_declarator" else None
            x = d
            while x is not None and x.type != "identifier":
                if x.type == "function_declarator":
                    x = None
                    break
                x = F(x, "declarator") or (named(x) or [None])[0]
            if x is None:
                continue
            name = tx(x)
            if value is not None:
                self.open.add(name)         # in `int x = x;` the second x is the new one
                have = _join(self.expr(value, have if have is ALL else have - {name}), {name})
                continue
            # an array or a structure as well: only an assignment to all of it gives it a value, and any other use before is refused
            self.open.add(name)
            have = have if have is ALL else have - {name}
        return have

    def stmt(self, n, have):
        if n is None or "comment" in n.type:
            return have
        t, kids = n.type, named(n)
        if t == "compound_statement":
            for c in kids:
                have = self.stmt(c, have)
            return have
        if t == "declaration":
            return self.declare(n, have)
        if t == "if_statement":
            have = self.expr(F(n, "condition"), have)
            other = F(n, "alternative")
            return _meet(self.stmt(F(n, "consequence"), have), self.stmt(other, have) if other is not None else have)
        if t == "else_clause":
            return self.stmt(kids[-1] if kids else None, have)
        if t == "while_statement":
            have = self.expr(F(n, "condition"), have)
            self.stmt(F(n, "body"), have)
            return have
        if t == "for_statement":
            first = F(n, "initializer")
            have = self.stmt(first, have) if first is not None and first.type == "declaration" else self.expr(first, have)
            have = self.expr(F(n, "condition"), have)
            after = self.stmt(F(n, "body"), have)
            self.expr(F(n, "update"), have if any(x.type == "continue_statement" for x in _all(F(n, "body"))) else after)
            return have
        if t == "do_statement":
            after = self.stmt(F(n, "body"), have)
            if any(x.type in ("break_statement", "continue_statement") for x in _all(F(n, "body"))):
                after = have
            return self.expr(F(n, "condition"), after)
        if t == "switch_statement":
            have = self.expr(F(n, "condition"), have)
            now = have
            for c in named(F(n, "body")):
                if c.type != "case_statement":
                    raise _Unset("a statement of a switch in front of its cases")
                now = _meet(now, have)              # reached from the switch, or by falling through
                for s in named(c):
                    if s != F(c, "value"):
                        now = self.stmt(s, now)
            return have
        if t in ("return_statement", "break_statement", "continue_statement"):
            for c in kids:
                self.expr(c, have)
            return ALL
        if t == "expression_statement":
            for c in kids:
                have = self.expr(c, have)
            return have
        if self.jumps and t == "goto_statement":
            return ALL
        if self.jumps and t == "labeled_statement":
            return self.stmt(kids[-1], have)
        raise _Unset("a statement that is not followed (%s)" % t.replace("_", " "))


def unseen(nodes, macros, tracked):
    """Why a run of these C functions with tracked values may not notice a variable that has no value yet, or None.
    `tracked(type)` tells whether a variable of the type carries the mark that it was set."""
    why = unset(nodes, macros)
    if not why:
        return None
    for x in (x for node in nodes for x in _all(F(node, "body"))):
        if x.type == "declaration":
            for d in x.children_by_field_name("declarator"):
                while d.type == "array_declarator":
                    d = F(d, "declarator")
                if d.type != "init_declarator" and not (d.type == "identifier" and tracked(tx(F(x, "type")))):
                    return why.replace("this tool does not report", "a traced run does not see")
        # a variable read and thrown away: `x;`, `(void)x;`, `(x, y)`
        gone = x.children[0] if x.type == "expression_statement" else F(x, "left") if x.type == "comma_expression" else None
        while gone is not None and gone.type in ("parenthesized_expression", "cast_expression"):
            gone = F(gone, "value") if gone.type == "cast_expression" else gone.children[1]
        if gone is not None and gone.type not in ("assignment_expression", "update_expression", "call_expression", "comma_expression", ";"):
            return why.replace("this tool does not report", "a traced run does not see")
    return None


def unset(nodes, macros):
    """Why one of these function definitions may read a variable that has no value yet, or None."""
    for node in nodes:
        a = _Assigned(macros)
        names = [x for x in _all(F(node, "body")) if x.type == "declaration"]
        jumps = [x.start_byte for x in _all(F(node, "body")) if x.type == "goto_statement"]
        # where every variable gets its value at the declaration, a goto can only skip a declaration behind it
        a.jumps = all(d.type == "init_declarator" for n in names for d in n.children_by_field_name("declarator")) \
            and not any(n.start_byte > min(jumps) for n in names if jumps)
        try:
            a.stmt(F(node, "body"), frozenset())
        except _Unset as e:
            what = str(e)
            if names or what.startswith("the macro"):
                return "`%s` may be read before it has a value, which this tool does not report" % what if " " not in what else (
                    "%s may hide a variable that has no value yet, which this tool does not report" % what)
    return None
