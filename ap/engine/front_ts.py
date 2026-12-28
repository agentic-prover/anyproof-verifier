"""C, C++, Java and Rust frontends over tree-sitter grammars.

These only parse into the structured tree. Constructs outside the modelled
fragment become ('unsupported', reason, line) nodes; nothing is approximated.
"""
import re

from .ir import BOOL, VOID, bv, ref

I32, I64, U32, U64 = bv(32), bv(64), bv(32, False), bv(64, False)
_parsers = {}


class Skip(Exception):
    pass


def parser(lang):
    if lang not in _parsers:
        import importlib
        from tree_sitter import Language, Parser
        mod = importlib.import_module("tree_sitter_" + lang)
        _parsers[lang] = Parser(Language(mod.language()))
    return _parsers[lang]


def tx(n):
    return n.text.decode()


def line(n):
    return n.start_point[0] + 1


def F(n, name):
    return n.child_by_field_name(name)


def named(n):
    return [c for c in n.named_children if c.type not in ("comment", "line_comment", "block_comment")]


def op_of(n):
    o = F(n, "operator")
    return o.type if o is not None else None


def check_errors(root):
    stack = [root]
    while stack:
        n = stack.pop()
        if n.type == "ERROR" or n.is_missing:
            raise SyntaxError("syntax error at line %d" % line(n))
        stack.extend(n.children)


# ------------------------------------------------------------------ C / C++
C_TYPES = {"int": I32, "signed": I32, "signed int": I32, "unsigned": U32, "unsigned int": U32,
           "long": I64, "long int": I64, "signed long": I64, "unsigned long": U64, "unsigned long int": U64,
           "long long": I64, "long long int": I64, "unsigned long long": U64, "unsigned long long int": U64,
           "short": bv(16), "short int": bv(16), "unsigned short": bv(16, False),
           "signed char": bv(8), "unsigned char": bv(8, False),
           "int8_t": bv(8), "int16_t": bv(16), "int32_t": I32, "int64_t": I64,
           "uint8_t": bv(8, False), "uint16_t": bv(16, False), "uint32_t": U32, "uint64_t": U64,
           "size_t": U64, "std::size_t": U64, "ssize_t": I64, "ptrdiff_t": I64, "std::ptrdiff_t": I64,
           "bool": BOOL, "_Bool": BOOL, "void": VOID}


def c_type(text):
    words = [w for w in text.replace("\n", " ").split() if w not in ("const", "static", "inline", "extern", "register")]
    return C_TYPES.get(" ".join(words))


def c_decl_type(tnode, quals, decl):
    """Type and name of a C/C++ declarator. Returns (name, Ty|None)."""
    base = " ".join(quals + [tx(tnode)])
    m = re.fullmatch(r"(?:const\s+)?(?:std::)?vector<\s*([\w: ]+?)\s*>(?:\s+const)?", " ".join(base.split()))
    d = decl
    if d is None:
        return None, None
    if d.type == "identifier":
        return tx(d), (None if m else c_type(base))
    if d.type in ("pointer_declarator", "array_declarator", "reference_declarator"):
        inner = F(d, "declarator") or (named(d)[-1] if named(d) else None)
        if inner is None or inner.type != "identifier":
            return (tx(inner) if inner is not None and inner.type == "identifier" else None), None
        if d.type == "reference_declarator":
            if m:
                el = c_type(m.group(1))
                return tx(inner), (ref(el) if el is not None and el.kind in ("bv", "bool") else None)
            return tx(inner), None
        if d.type == "array_declarator" and F(d, "size") is not None and tnode.parent.type != "parameter_declaration":
            return tx(inner), None
        el = c_type(base)
        if "volatile" in base or el is None or el.kind != "bv":
            return tx(inner), None
        return tx(inner), ref(el)
    return None, None


def c_num(text):
    t = text.lower().replace("'", "")
    if t[:1] in "+-":
        inner = c_num(t[1:])
        return inner if t[0] == "+" else ("un", "-", inner)
    if t.startswith("0x"):
        m = re.fullmatch(r"0x([0-9a-f]+)([ul]*)", t)
        base = 16
    elif t.startswith("0b"):
        m = re.fullmatch(r"0b([01]+)([ul]*)", t)
        base = 2
    elif len(t) > 1 and t[0] == "0" and t[1].isdigit():
        m = re.fullmatch(r"0([0-7]+)([ul]*)", t)
        base = 8
    else:
        m = re.fullmatch(r"([0-9]+)([ul]*)", t)
        base = 10
    if not m:
        raise Skip("literal " + text)
    v, suf = int(m.group(1), base), m.group(2)
    order = [I32, U32, I64, U64]
    if "u" in suf:
        order = [U32, U64]
    elif base == 10:
        order = [I32, I64]
    if "l" in suf:
        order = [t_ for t_ in order if t_.width == 64]
    for t_ in order:
        if v <= t_.hi:
            return ("num", v, t_)
    raise Skip("literal out of range")


class CFront:
    def __init__(self, cpp):
        self.cpp = cpp

    def expr(self, n):
        t = n.type
        if t == "parenthesized_expression":
            return self.expr(named(n)[0])
        if t == "number_literal":
            return c_num(tx(n))
        if t in ("true", "false"):
            return ("bool", t == "true")
        if t == "identifier":
            return ("name", tx(n))
        if t == "binary_expression":
            op = op_of(n)
            l, r = self.expr(F(n, "left")), self.expr(F(n, "right"))
            if op == "&&":
                return ("and", l, r)
            if op == "||":
                return ("or", l, r)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return ("cmp", op, l, r)
            if op in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"):
                return ("bin", op, l, r)
            raise Skip("operator " + str(op))
        if t == "unary_expression":
            op = op_of(n)
            if op in ("-", "!", "~", "+"):
                return ("un", op, self.expr(F(n, "argument")))
            raise Skip("unary operator " + str(op))
        if t == "pointer_expression":
            if op_of(n) == "*":
                return ("index", self.expr(F(n, "argument")), ("num", 0, I32))
            raise Skip("address-of")
        if t == "subscript_expression":
            idx = F(n, "index") or F(n, "indices")
            if idx is not None and idx.type == "subscript_argument_list":
                if len(named(idx)) != 1:
                    raise Skip("multi-argument subscript")
                idx = named(idx)[0]
            return ("index", self.expr(F(n, "argument")), self.expr(idx))
        if t == "conditional_expression":
            return ("cond", self.expr(F(n, "condition")), self.expr(F(n, "consequence")), self.expr(F(n, "alternative")))
        if t == "cast_expression":
            ty = c_type(tx(F(n, "type")))
            if ty is None or ty.kind != "bv":
                raise Skip("cast to " + tx(F(n, "type")))
            return ("cast", ty, self.expr(F(n, "value")))
        if t == "call_expression":
            fn, args = F(n, "function"), [self.expr(a) for a in named(F(n, "arguments"))]
            if fn.type == "identifier":
                return ("call", tx(fn), args)
            if self.cpp and fn.type == "field_expression" and tx(F(fn, "operator") or fn.children[1]) == ".":
                recv, name = self.expr(F(fn, "argument")), tx(F(fn, "field"))
                if name == "size" and not args:
                    return ("len", recv)
                return ("method", name, recv, args)
            if self.cpp and fn.type == "qualified_identifier" and tx(fn) in ("std::abs",):
                raise Skip("call to " + tx(fn))
            raise Skip("call form")
        if self.cpp and t == "static_cast_expression":
            raise Skip("static_cast")
        raise Skip("expression " + t)

    def assignment(self, n, out):
        t = n.type
        if t == "assignment_expression":
            op = op_of(n)
            tg, v = self.expr(F(n, "left")), self.expr(F(n, "right"))
            if tg[0] not in ("name", "index"):
                raise Skip("assignment target")
            if op == "=":
                out.append(("assign", tg, v, line(n), False))
            elif op[:-1] in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"):
                out.append(("assign", tg, ("bin", op[:-1], tg, v), line(n), True))
            else:
                raise Skip("assignment operator " + op)
            return True
        if t == "update_expression":
            tg = self.expr(F(n, "argument") or named(n)[0])
            if tg[0] not in ("name", "index"):
                raise Skip("update target")
            op = "+" if "++" in [c.type for c in n.children] else "-"
            out.append(("assign", tg, ("bin", op, tg, ("num", 1, I32)), line(n), True))
            return True
        return False

    def cond(self, n):
        if n.type in ("parenthesized_expression", "condition_clause"):
            kids = named(n)
            if len(kids) != 1:
                raise Skip("condition with a declaration")
            return self.expr(kids[0])
        return self.expr(n)

    def stmt(self, n, out):
        t = n.type
        try:
            if t == "compound_statement":
                out.append(("block", self.block(named(n))))
            elif t == "declaration":
                tnode = F(n, "type")
                quals = [tx(c) for c in n.children if c.type in ("type_qualifier", "storage_class_specifier")]
                if any(q in ("static", "extern", "volatile") for q in quals):
                    raise Skip("storage class " + " ".join(quals))
                ds = [c for c in named(n) if c.id != tnode.id and c.type not in ("type_qualifier", "storage_class_specifier")]
                for d in ds:
                    init = None
                    if d.type == "init_declarator":
                        init = F(d, "value")
                        d = F(d, "declarator")
                    name, ty = c_decl_type(tnode, [], d)
                    if name is None or ty is None:
                        raise Skip("declaration of " + tx(d))
                    if init is not None and init.type == "initializer_list":
                        raise Skip("initializer list")
                    out.append(("decl", name, ty, None if init is None else self.expr(init), line(n)))
            elif t == "expression_statement":
                kids = named(n)
                if not kids:
                    return
                e = kids[0]
                if self.assignment(e, out):
                    return
                if e.type == "call_expression" and tx(F(e, "function")) == "assert":
                    out.append(("assert", self.expr(named(F(e, "arguments"))[0]), line(n)))
                    return
                out.append(("expr", self.expr(e), line(n)))
            elif t == "if_statement":
                alt = F(n, "alternative")
                if alt is not None and alt.type == "else_clause":
                    alt = named(alt)[0]
                out.append(("if", self.cond(F(n, "condition")), self.body(F(n, "consequence")),
                            self.body(alt) if alt is not None else [], line(n)))
            elif t == "while_statement":
                out.append(("loop", self.cond(F(n, "condition")), self.body(F(n, "body")), [], line(n), False))
            elif t == "do_statement":
                out.append(("loop", self.cond(F(n, "condition")), self.body(F(n, "body")), [], line(n), True))
            elif t == "for_statement":
                pre, step = [], []
                init, c, upd = F(n, "initializer"), F(n, "condition"), F(n, "update")
                if init is not None:
                    if init.type == "declaration":
                        self.stmt(init, pre)
                    elif not self.assignment(init, pre):
                        raise Skip("for initialiser")
                if upd is not None:
                    for u in (named(upd) if upd.type == "comma_expression" else [upd]):
                        if not self.assignment(u, step):
                            raise Skip("for update")
                loop = ("loop", None if c is None else self.expr(c), self.body(F(n, "body")), step, line(n), False)
                out.append(("block", pre + [loop]))
            elif t == "return_statement":
                kids = named(n)
                out.append(("return", self.expr(kids[0]) if kids else None, line(n)))
            elif t == "break_statement":
                out.append(("break", line(n)))
            elif t == "continue_statement":
                out.append(("continue", line(n)))
            elif t == "throw_statement" and self.cpp:
                kids = named(n)
                name = tx(F(kids[0], "function")) if kids and kids[0].type == "call_expression" else "exception"
                out.append(("raise", "throw:" + name, line(n)))
            elif t in ("comment",):
                pass
            else:
                raise Skip("statement " + t)
        except Skip as e:
            out.append(("unsupported", str(e), line(n)))

    def block(self, nodes):
        out = []
        for c in nodes:
            self.stmt(c, out)
        return out

    def body(self, n):
        out = []
        self.stmt(n, out)
        return out

    def functions(self, root, text):
        funcs = []
        stack = list(root.named_children)
        while stack:
            n = stack.pop(0)
            if n.type in ("namespace_definition", "linkage_specification", "declaration_list"):
                stack = named(n) + stack
                continue
            if n.type != "function_definition":
                continue
            d = F(n, "declarator")
            tnode = F(n, "type")
            ret = c_type(tx(tnode)) if tnode is not None else None
            if d is None or d.type != "function_declarator" or F(d, "declarator").type != "identifier":
                continue
            params, ok = [], True
            for p in named(F(d, "parameters")):
                if p.type != "parameter_declaration":
                    ok = False
                    continue
                if tx(p).strip() == "void":
                    continue
                quals = [tx(c) for c in p.children if c.type == "type_qualifier"]
                name, ty = c_decl_type(F(p, "type"), quals, F(p, "declarator"))
                if name is None:
                    ok = False
                    continue
                params.append((name, ty))
            body = self.block(named(F(n, "body")))
            if not ok:
                body = [("unsupported", "parameter list", line(n))]
            funcs.append({"name": tx(F(d, "declarator")), "params": params, "ret": ret, "body": body,
                          "line": line(n), "end_line": n.end_point[0] + 1, "source": tx(n)})
        return funcs


# ------------------------------------------------------------------ Java
J_TYPES = {"int": I32, "long": I64, "short": bv(16), "byte": bv(8), "char": bv(16, False), "boolean": BOOL, "void": VOID}


def j_type(n):
    if n is None:
        return None
    if n.type == "array_type":
        el = J_TYPES.get(tx(F(n, "element")))
        if el is None or tx(F(n, "dimensions")).replace(" ", "") != "[]":
            return None
        return ref(el)
    return J_TYPES.get(tx(n))


def j_num(text):
    t = text.lower().replace("_", "")
    long = t.endswith("l")
    t = t.rstrip("l")
    ty = I64 if long else I32
    if t.startswith("0x") or t.startswith("0b") or (len(t) > 1 and t[0] == "0"):
        v = int(t, 0) if t[:2] in ("0x", "0b") else int(t, 8)
        if v >= 1 << ty.width:
            raise Skip("literal out of range")
        if v > ty.hi:
            v -= 1 << ty.width
    else:
        v = int(t)
        if v > ty.hi + 1:
            raise Skip("literal out of range")
    return ("num", v, ty)


class JavaFront(CFront):
    def __init__(self):
        self.cpp = False

    def expr(self, n):
        t = n.type
        if t == "parenthesized_expression":
            return self.expr(named(n)[0])
        if t.endswith("integer_literal"):
            return j_num(tx(n))
        if t in ("true", "false"):
            return ("bool", t == "true")
        if t == "identifier":
            return ("name", tx(n))
        if t == "binary_expression":
            op = op_of(n)
            l, r = self.expr(F(n, "left")), self.expr(F(n, "right"))
            if op == "&&":
                return ("and", l, r)
            if op == "||":
                return ("or", l, r)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return ("cmp", op, l, r)
            if op in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", ">>>"):
                return ("bin", op, l, r)
            raise Skip("operator " + str(op))
        if t == "unary_expression":
            op = op_of(n)
            arg = self.expr(F(n, "operand"))
            if op == "-" and arg[0] == "num":
                if arg[1] < 0:
                    raise Skip("literal")
                return ("num", -arg[1], arg[2])
            if op in ("-", "!", "~", "+"):
                return ("un", op, arg)
            raise Skip("unary operator " + str(op))
        if t == "array_access":
            return ("index", self.expr(F(n, "array")), self.expr(F(n, "index")))
        if t == "field_access":
            if tx(F(n, "field")) == "length":
                return ("len", self.expr(F(n, "object")))
            raise Skip("field access")
        if t == "ternary_expression":
            return ("cond", self.expr(F(n, "condition")), self.expr(F(n, "consequence")), self.expr(F(n, "alternative")))
        if t == "cast_expression":
            ty = j_type(F(n, "type"))
            if ty is None or ty.kind != "bv":
                raise Skip("cast")
            return ("cast", ty, self.expr(F(n, "value")))
        if t == "method_invocation":
            obj, name = F(n, "object"), tx(F(n, "name"))
            args = [self.expr(a) for a in named(F(n, "arguments"))]
            if obj is None:
                return ("call", name, args)
            if tx(obj) == "Math" and name in ("abs", "min", "max"):
                return ("call", name, args)
            raise Skip("method call " + tx(obj) + "." + name)
        if t == "array_creation_expression":
            el = J_TYPES.get(tx(F(n, "type")))
            dims = [c for c in named(n) if c.type == "dimensions_expr"]
            if el is None or el.kind not in ("bv", "bool") or len(dims) != 1 or F(n, "value") is not None \
                    or any(c.type == "dimensions" for c in named(n)):
                raise Skip("array creation form")
            return ("alloc", el, self.expr(named(dims[0])[0]))
        raise Skip("expression " + t)

    def check_num(self, e):
        """2147483648 is only legal directly under unary minus."""
        if isinstance(e, tuple):
            if e and e[0] == "num" and e[1] > e[2].hi:
                raise Skip("literal out of range")
            for x in e[1:]:
                self.check_num(x)
        elif isinstance(e, list):
            for x in e:
                self.check_num(x)

    def stmt(self, n, out):
        t = n.type
        mark = len(out)
        try:
            if t == "block":
                out.append(("block", self.block(named(n))))
            elif t == "local_variable_declaration":
                ty = j_type(F(n, "type"))
                if ty is None:
                    raise Skip("declaration type " + tx(F(n, "type")))
                for d in [c for c in named(n) if c.type == "variable_declarator"]:
                    if F(d, "dimensions") is not None:
                        raise Skip("array declarator")
                    v = F(d, "value")
                    if v is not None and v.type == "array_initializer":
                        raise Skip("array initializer")
                    out.append(("decl", tx(F(d, "name")), ty, None if v is None else self.expr(v), line(n)))
            elif t == "expression_statement":
                e = named(n)[0]
                if not self.assignment(e, out):
                    out.append(("expr", self.expr(e), line(n)))
            elif t == "if_statement":
                alt = F(n, "alternative")
                out.append(("if", self.cond(F(n, "condition")), self.body(F(n, "consequence")),
                            self.body(alt) if alt is not None else [], line(n)))
            elif t == "while_statement":
                out.append(("loop", self.cond(F(n, "condition")), self.body(F(n, "body")), [], line(n), False))
            elif t == "do_statement":
                out.append(("loop", self.cond(F(n, "condition")), self.body(F(n, "body")), [], line(n), True))
            elif t == "for_statement":
                pre, step = [], []
                for i in n.children_by_field_name("init"):
                    if i.type == "local_variable_declaration":
                        self.stmt(i, pre)
                    elif not self.assignment(i, pre):
                        raise Skip("for initialiser")
                for u in n.children_by_field_name("update"):
                    if not self.assignment(u, step):
                        raise Skip("for update")
                c = F(n, "condition")
                loop = ("loop", None if c is None else self.expr(c), self.body(F(n, "body")), step, line(n), False)
                out.append(("block", pre + [loop]))
            elif t == "enhanced_for_statement":
                ty = j_type(F(n, "type"))
                if ty is None or F(n, "value").type != "identifier":
                    raise Skip("enhanced for form")
                out.append(("each", tx(F(n, "name")), self.expr(F(n, "value")), self.body(F(n, "body")), line(n), ty))
            elif t == "return_statement":
                kids = named(n)
                out.append(("return", self.expr(kids[0]) if kids else None, line(n)))
            elif t == "break_statement":
                if named(n):
                    raise Skip("labelled break")
                out.append(("break", line(n)))
            elif t == "continue_statement":
                if named(n):
                    raise Skip("labelled continue")
                out.append(("continue", line(n)))
            elif t == "throw_statement":
                e = named(n)[0]
                if e.type != "object_creation_expression":
                    raise Skip("throw form")
                out.append(("raise", "throw:" + tx(F(e, "type")), line(n)))
            elif t == "assert_statement":
                out.append(("assert", self.expr(named(n)[0]), line(n)))
            else:
                raise Skip("statement " + t)
            self.check_num(out[mark:])
        except Skip as e:
            del out[mark:]
            out.append(("unsupported", str(e), line(n)))

    def functions(self, root, text):
        funcs = []
        stack = list(root.named_children)
        while stack:
            n = stack.pop(0)
            if n.type == "class_declaration":
                stack = named(F(n, "body")) + stack
                continue
            if n.type != "method_declaration" or F(n, "body") is None:
                continue
            params = []
            ok = F(n, "type_parameters") is None
            for p in named(F(n, "parameters")):
                if p.type != "formal_parameter" or F(p, "dimensions") is not None:
                    ok = False
                    continue
                params.append((tx(F(p, "name")), j_type(F(p, "type"))))
            body = self.block(named(F(n, "body"))) if ok else [("unsupported", "parameter list", line(n))]
            funcs.append({"name": tx(F(n, "name")), "params": params, "ret": j_type(F(n, "type")), "body": body,
                          "line": line(n), "end_line": n.end_point[0] + 1, "source": tx(n)})
        return funcs


# ------------------------------------------------------------------ Rust
R_TYPES = {"i8": bv(8), "i16": bv(16), "i32": I32, "i64": I64, "isize": I64,
           "u8": bv(8, False), "u16": bv(16, False), "u32": U32, "u64": U64, "usize": U64, "bool": BOOL}


def r_type(n):
    if n is None:
        return VOID
    t = n.type
    if t == "primitive_type":
        return R_TYPES.get(tx(n))
    if t == "unit_type":
        return VOID
    if t == "reference_type":
        inner = F(n, "type")
        if any(c.type == "lifetime" for c in n.children):
            pass
        if inner.type == "array_type" and F(inner, "length") is None:
            el = R_TYPES.get(tx(F(inner, "element")))
            return ref(el) if el is not None else None
        if inner.type == "generic_type":
            return r_type(inner)
        return None
    if t == "generic_type" and tx(F(n, "type")) == "Vec":
        args = named(F(n, "type_arguments"))
        el = R_TYPES.get(tx(args[0])) if len(args) == 1 else None
        return ref(el) if el is not None else None
    return None


def r_num(text):
    t = text.replace("_", "")
    m = re.fullmatch(r"(0x[0-9a-fA-F]+|0b[01]+|0o[0-7]+|[0-9]+)([iu](?:8|16|32|64|size))?", t)
    if not m:
        raise Skip("literal " + text)
    return ("num", int(m.group(1), 0), R_TYPES[m.group(2)] if m.group(2) else None)


class RustFront:
    def expr(self, n):
        t = n.type
        if t == "parenthesized_expression":
            return self.expr(named(n)[0])
        if t == "integer_literal":
            return r_num(tx(n))
        if t == "boolean_literal":
            return ("bool", tx(n) == "true")
        if t == "identifier":
            return ("name", tx(n))
        if t == "binary_expression":
            op = op_of(n)
            l, r = self.expr(F(n, "left")), self.expr(F(n, "right"))
            if op == "&&":
                return ("and", l, r)
            if op == "||":
                return ("or", l, r)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return ("cmp", op, l, r)
            if op in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"):
                return ("bin", op, l, r)
            raise Skip("operator " + str(op))
        if t == "unary_expression":
            op = n.children[0].type
            arg = self.expr(named(n)[-1])
            if op == "-" and arg[0] == "num":
                return ("num", -arg[1], arg[2])
            if op in ("-", "!"):
                return ("un", op, arg)
            raise Skip("unary operator " + op)
        if t == "reference_expression":
            return self.expr(F(n, "value"))
        if t == "index_expression":
            a, b = named(n)
            if b.type == "range_expression":
                raise Skip("slicing")
            return ("index", self.expr(a), self.expr(b))
        if t == "type_cast_expression":
            ty = r_type(F(n, "type"))
            if ty is None or ty.kind != "bv":
                raise Skip("cast")
            return ("cast", ty, self.expr(F(n, "value")))
        if t == "call_expression":
            fn, args = F(n, "function"), [self.expr(a) for a in named(F(n, "arguments"))]
            if fn.type == "identifier":
                return ("call", tx(fn), args)
            if fn.type == "field_expression":
                recv, name = self.expr(F(fn, "value")), tx(F(fn, "field"))
                if name == "len" and not args:
                    return ("len", recv)
                return ("method", name, recv, args)
            raise Skip("call form")
        if t == "if_expression":
            alt = F(n, "alternative")
            a, b = self.value_block(F(n, "consequence")), self.value_block(named(alt)[0]) if alt is not None else None
            if a is None or b is None:
                raise Skip("if expression with statements")
            return ("cond", self.cond(F(n, "condition")), a, b)
        raise Skip("expression " + t)

    def cond(self, n):
        if n.type == "let_condition":
            raise Skip("if let")
        return self.expr(n)

    def value_block(self, n):
        if n.type == "if_expression":
            return self.expr(n)
        kids = named(n)
        if n.type == "block" and len(kids) == 1 and not kids[0].type.endswith("_statement") and kids[0].type != "let_declaration":
            return self.expr(kids[0])
        return None

    def macro(self, n, out):
        name = tx(F(n, "macro"))
        if name in ("panic", "unreachable", "todo", "unimplemented"):
            out.append(("raise", "panic:explicit", line(n)))
            return
        if name in ("assert", "debug_assert"):
            body = tx(n.children[-1])[1:-1]
            depth, cut = 0, len(body)
            for i, ch in enumerate(body):
                depth += ch in "([{"
                depth -= ch in ")]}"
                if ch == "," and depth == 0:
                    cut = i
                    break
            sub = parser("rust").parse(("fn f(){ let _ = (" + body[:cut] + "); }").encode()).root_node
            check_errors(sub)
            let = named(F(named(sub)[0], "body"))[0]
            out.append(("assert", self.expr(F(let, "value")), line(n)))
            return
        raise Skip("macro " + name + "!")

    def stmt(self, n, out, tail=False):
        t = n.type
        mark = len(out)
        try:
            if t == "expression_statement":
                inner = named(n)[0]
                return self.stmt(inner, out, tail and not tx(n).rstrip().endswith(";"))
            if t == "let_declaration":
                pat = F(n, "pattern")
                if pat.type != "identifier":
                    raise Skip("let pattern")
                tn = F(n, "type")
                ty = r_type(tn) if tn is not None else None
                if tn is not None and ty is None:
                    raise Skip("type " + tx(tn))
                v = F(n, "value")
                if v is None:
                    raise Skip("let without a value")
                out.append(("decl", tx(pat), ty, self.expr(v), line(n)))
            elif t == "assignment_expression":
                tg = self.expr(F(n, "left"))
                if tg[0] not in ("name", "index"):
                    raise Skip("assignment target")
                out.append(("assign", tg, self.expr(F(n, "right")), line(n), False))
            elif t == "compound_assignment_expr":
                tg = self.expr(F(n, "left"))
                op = op_of(n)[:-1]
                if tg[0] not in ("name", "index") or op not in ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"):
                    raise Skip("compound assignment")
                out.append(("assign", tg, ("bin", op, tg, self.expr(F(n, "right"))), line(n), False))
            elif t == "if_expression":
                alt = F(n, "alternative")
                els = []
                if alt is not None:
                    a = named(alt)[0]
                    if a.type == "if_expression":
                        self.stmt(a, els, tail)
                    else:
                        els = self.block(a, tail)
                out.append(("if", self.cond(F(n, "condition")), self.block(F(n, "consequence"), tail), els, line(n)))
            elif t == "while_expression":
                out.append(("loop", self.cond(F(n, "condition")), self.block(F(n, "body")), [], line(n), False))
            elif t == "loop_expression":
                out.append(("loop", None, self.block(F(n, "body")), [], line(n), False))
            elif t == "for_expression":
                pat, v = F(n, "pattern"), F(n, "value")
                if v.type == "parenthesized_expression":
                    v = named(v)[0]
                if pat.type != "identifier" or v.type != "range_expression" or len(named(v)) != 2:
                    raise Skip("for over something other than a bounded range")
                lo, hi = named(v)
                incl = any(c.type == "..=" for c in v.children)
                out.append(("rsrange", tx(pat), self.expr(lo), self.expr(hi), incl, self.block(F(n, "body")), line(n)))
            elif t == "return_expression":
                kids = named(n)
                out.append(("return", self.expr(kids[0]) if kids else None, line(n)))
            elif t == "break_expression":
                if named(n):
                    raise Skip("break with a label or value")
                out.append(("break", line(n)))
            elif t == "continue_expression":
                if named(n):
                    raise Skip("labelled continue")
                out.append(("continue", line(n)))
            elif t == "macro_invocation":
                self.macro(n, out)
            elif t == "block":
                out.append(("block", self.block(n, tail)))
            elif t in ("line_comment", "block_comment", "empty_statement"):
                pass
            elif tail:
                out.append(("return", self.expr(n), line(n)))
            elif t == "call_expression":
                out.append(("expr", self.expr(n), line(n)))
            else:
                raise Skip("statement " + t)
        except Skip as e:
            del out[mark:]
            out.append(("unsupported", str(e), line(n)))

    def block(self, n, tail=False):
        out = []
        kids = named(n)
        for i, c in enumerate(kids):
            self.stmt(c, out, tail and i == len(kids) - 1)
        return out

    def functions(self, root, text):
        funcs = []
        for n in named(root):
            if n.type != "function_item":
                continue
            params, ok, excl = [], F(n, "type_parameters") is None, []
            for p in named(F(n, "parameters")):
                if p.type != "parameter" or F(p, "pattern").type not in ("identifier",):
                    ok = False
                    continue
                pt = F(p, "type")
                params.append((tx(F(p, "pattern")), r_type(pt)))
                if pt.type != "reference_type" or any(c.type == "mutable_specifier" for c in pt.children):
                    excl.append(tx(F(p, "pattern")))
            ret = r_type(F(n, "return_type"))
            body = self.block(F(n, "body"), tail=ret != VOID) if ok else [("unsupported", "parameter list", line(n))]
            funcs.append({"name": tx(F(n, "name")), "params": params, "ret": ret, "body": body, "exclusive": excl,
                          "line": line(n), "end_line": n.end_point[0] + 1, "source": tx(n)})
        return funcs


def parse(text, lang):
    root = parser({"c": "c", "cpp": "cpp", "java": "java", "rust": "rust"}[lang]).parse(text.encode()).root_node
    check_errors(root)
    front = {"c": lambda: CFront(False), "cpp": lambda: CFront(True), "java": JavaFront, "rust": RustFront}[lang]()
    return front.functions(root, text)
