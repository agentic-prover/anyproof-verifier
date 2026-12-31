"""What a proof by a connected tool may speak about, as a list of what is allowed.

A prover can read a construct of the language in another way than the compiler does. Refusing what is known to be misread finds
the next misreading only after it has given a wrong proof. Here it is the other way round: a proof, with limits or without, by a
tool that reads C, Java or Rust as it stands counts only if everything in the function, and in all code of the file that it can
reach, is on the list below: every kind of statement and expression, every operator, conversion, type, literal and call. What is
not on the list, also what nobody thought of, gives no proof. The refusals of the single adapters hold besides.

The lists are short on purpose. Nothing is on them that any tool was ever seen to misread, whichever tool it was: so C has no text and no
floating point here. A construct is added after an attack on every tool that reads the language, not before.
`reason(lang, text, name, path)` is None or says what is not on the list.

Constructs that every tool reads rightly alone were misread together, so three rules say how they may be combined: a call that changes
something its caller can see stands alone (a statement, or all of what a variable gets, a function returns or a condition asks); what is
changed inside an expression is a plain variable that this expression names only once; the labels of a `switch` stand directly in its body.
"""
import json
import os
import re
import tempfile

from . import front_ts, procs

WORD = re.compile(r"[A-Za-z_]\w*")


def reason(lang, text, name, path=None):
    try:
        return {"c": c, "java": java, "rust": rust}[lang](text, name, path) if lang in ("c", "java", "rust") else None
    except Exception as e:      # no list was gone through, so nothing is allowed
        return "its code could not be compared with the list of what is allowed (%s)" % type(e).__name__


# ---------------------------------------------------------------- C, on the syntax tree of clang after the preprocessor

C_KINDS = set("""CompoundStmt DeclStmt IfStmt WhileStmt DoStmt ForStmt ReturnStmt BreakStmt ContinueStmt NullStmt SwitchStmt CaseStmt
DefaultStmt GotoStmt LabelStmt IntegerLiteral CharacterLiteral ImplicitCastExpr CStyleCastExpr ParenExpr
BinaryOperator CompoundAssignOperator UnaryOperator ConditionalOperator ArraySubscriptExpr MemberExpr DeclRefExpr CallExpr InitListExpr
ImplicitValueInitExpr ConstantExpr UnaryExprOrTypeTraitExpr FunctionDecl ParmVarDecl VarDecl FieldDecl RecordDecl EnumDecl
EnumConstantDecl""".split())
C_CASTS = set("""NoOp LValueToRValue IntegralCast IntegralToBoolean ArrayToPointerDecay FunctionToPointerDecay NullToPointer
ToVoid""".split())
C_UNARY = {"-", "+", "!", "~", "++", "--", "*", "&"}
C_NUMBER = {"_Bool", "char", "signed", "unsigned", "short", "int", "long", "void"}
C_WHOLE = {"_Bool", "char", "signed", "unsigned", "short", "int", "long"}
C_KEYS = C_NUMBER | {"const", "restrict", "struct", "enum"}
DESIGNATED = re.compile(r"[{,]\s*(?:\.\s*[A-Za-z_]\w*|\[[^\]]*\])[^,;{}=]*=(?!=)|[{,]\s*[A-Za-z_]\w*\s*:")


def _tree(text, path):
    from . import slice_c
    given = []
    if path and os.path.isfile(str(path)):
        given = list(slice_c.flags(os.path.abspath(str(path)))[0])
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "unit.c")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(text)
        beside = ["-iquote", os.path.dirname(os.path.abspath(str(path)))] if path else []
        r = procs.call(["clang", "-E", "-P", "-w"] + given + beside + [src], capture_output=True, text=True, errors="replace", timeout=60, cwd=d)
        if r.returncode:
            return None, None
        flat = os.path.join(d, "flat.c")
        with open(flat, "w", encoding="utf-8") as fh:
            fh.write(r.stdout)
        a = procs.call(["clang", "-x", "c", "-w", "-fsyntax-only", "-Xclang", "-ast-dump=json"] + [g for g in given if g.startswith(("-std=", "-f", "-m"))] + [flat],
                       capture_output=True, text=True, errors="replace", timeout=90, cwd=d)
        if a.returncode:
            return None, None
        return json.loads(a.stdout), r.stdout


def _inner(n):
    """What an operator or conversion is applied to, without parentheses and the conversions that nobody wrote."""
    n = n.get("inner", [{}])[0]
    while n.get("kind") == "ParenExpr" or n.get("kind") == "ImplicitCastExpr" and n.get("castKind") in ("LValueToRValue", "IntegralCast", "NoOp"):
        n = n.get("inner", [{}])[0]
    return n


def _truth(n):
    t = n.get("type") or {}
    return bool({"_Bool", "bool"} & set(WORD.findall(t.get("desugaredQualType") or t.get("qualType") or "")))


def _yes_or_no(n):
    """Whether a whole number is 0 or 1 by its form: a comparison, `!`, `&&`, `||`, 0, 1."""
    if n.get("kind") == "ConditionalOperator":
        return all(_yes_or_no(_inner({"inner": [x]})) for x in n["inner"][1:])
    return _truth(n) or n.get("kind") == "BinaryOperator" and n.get("opcode") in ("<", "<=", ">", ">=", "==", "!=", "&&", "||") or n.get(
        "kind") == "UnaryOperator" and n.get("opcode") == "!" or n.get("kind") == "IntegerLiteral" and n.get("value") in ("0", "1")


def _up(n):
    """The nearest node above that is no pair of parentheses or conversion."""
    n = n.get("_up")
    while n is not None and n.get("kind") in ("ParenExpr", "ImplicitCastExpr", "CStyleCastExpr", "ConstantExpr"):
        n = n.get("_up")
    return n


def _is_whole(n):
    """Whether an expression stands alone, as a statement, a condition, a first value or a result."""
    return n is None or n.get("kind", "").endswith("Stmt") or n.get("kind") == "VarDecl"


def _below(n):
    todo = [n]
    while todo:
        x = todo.pop()
        if isinstance(x, dict) and x.get("kind"):
            yield x
            todo += x.get("inner", [])


def _named(n):
    """The variable that an assignment target is, or None for an element, a field, or what a pointer shows."""
    while n.get("kind") in ("ParenExpr", "ImplicitCastExpr"):
        n = n.get("inner", [{}])[0]
    return (n.get("referencedDecl") or {}).get("id") if n.get("kind") == "DeclRefExpr" else None


def _changes(n):
    return n.get("kind") == "CompoundAssignOperator" or n.get("kind") == "BinaryOperator" and n.get("opcode") == "=" or n.get(
        "kind") == "UnaryOperator" and n.get("opcode") in ("++", "--")


ONLY_READ = re.compile(r"(str(n?cmp|r?chr|str|c?spn|pbrk|len)|mem(cmp|chr)|is[a-z]+|to(upper|lower)|l{0,2}abs|ato(i|ll?)|f?(abs|mod|min|max|dim|ma)|sqrt|floor|ceil|trunc|copysign)$")       # C library functions that change nothing


def _seen_outside(name, code):
    """Whether a call of this function changes something that its caller can see, itself or through what it calls."""
    todo, met = [name], {name}
    while todo:
        f = code[todo.pop()]
        own = {x["id"] for x in _below(f) if x["kind"] in ("ParmVarDecl", "VarDecl") and x.get("storageClass") != "static"}
        for x in _below(f):
            if _changes(x):
                t = x["inner"][0]
                while t.get("kind") in ("ParenExpr", "MemberExpr", "ArraySubscriptExpr") and not t.get("isArrow") or t.get(
                        "kind") == "ImplicitCastExpr" and t.get("castKind") in ("ArrayToPointerDecay", "NoOp"):
                    t = t["inner"][0]       # an element or field of an array or struct of its own
                if t.get("kind") != "DeclRefExpr" or _named(t) not in own:
                    return True
            if x["kind"] == "CallExpr":
                g = _inner(x)
                while g.get("kind") == "ImplicitCastExpr":
                    g = g["inner"][0]
                who = (g.get("referencedDecl") or {}).get("name")
                if who not in code:
                    if who and ONLY_READ.match(who):
                        continue
                    return True
                if who not in met:
                    met.add(who)
                    todo.append(who)
    return False


def c(text, name, path=None):
    from . import cbmc_project
    top, flat = _tree(text, path)
    if top is None:
        return "clang could not read its file"
    code, outside, types, records = {}, {}, {}, {}
    for n in top.get("inner", []):
        k = n.get("kind")
        if k == "FunctionDecl":
            if any(x.get("kind") == "CompoundStmt" for x in n.get("inner", [])):
                if n["name"] in code:
                    return "%s is defined more than once" % n["name"]
                code[n["name"]] = n
        elif k == "VarDecl":
            outside.setdefault(n["name"], []).append(n)
        elif k == "TypedefDecl":
            types[n["name"]] = n["type"].get("desugaredQualType") or n["type"]["qualType"]
        elif k in ("RecordDecl", "EnumDecl") and n.get("name") and (k == "EnumDecl" or n.get("completeDefinition")):
            records[n["name"]] = n
    if name not in code:
        return "%s was not found in what the compiler reads" % name
    for piece in cbmc_project.used(flat, name):
        if DESIGNATED.search(re.sub(r"\"(?:[^\"\\]|\\.)*\"|'(?:[^'\\]|\\.)*'", "0", piece)) and re.search(r"=\s*\{", piece):
            return "it gives first values by place or name"
    todo, seen, labels = [code[name]], {name}, set()

    def type_(t, depth=0):
        """None, or why this type is not on the list."""
        words = WORD.findall(t)
        if depth > 20 or re.search(r"[^\w\s*\[\](),.]", t) or "..." in t:
            return "the type %s" % t[:60]
        if any(not x.isdigit() for x in re.findall(r"\[([^\]]*)\]", t) if x):
            return "an array whose length is not fixed"
        for i, w in enumerate(words):
            if w in C_KEYS:
                continue
            if i and words[i - 1] in ("struct", "enum"):
                if w not in seen_types:
                    seen_types.add(w)
                    if w not in records:
                        return "the type %s" % t[:60]
                    todo.append(records[w])
            elif w in types:
                if w not in seen_types:
                    seen_types.add(w)
                    why = type_(types[w], depth + 1)
                    if why:
                        return why
            else:
                return "the type %s" % t[:60]
        return None

    seen_types = set()
    while todo:
        n = todo.pop()
        if not isinstance(n, dict) or not n.get("kind"):
            continue                    # an empty place, such as a missing part of a for
        k = n["kind"]
        if k.endswith("Comment"):
            continue
        if k not in C_KINDS:
            return "the list has no %s" % k
        if n.get("type"):
            why = type_(n["type"].get("desugaredQualType") or n["type"]["qualType"])
            if why:
                return why
        if k in ("ImplicitCastExpr", "CStyleCastExpr") and n.get("castKind") not in C_CASTS:
            return "a conversion of the kind %s" % n.get("castKind")
        if k == "UnaryOperator" and n.get("opcode") not in C_UNARY:
            return "the operator %s" % n.get("opcode")
        if k == "UnaryOperator" and n["opcode"] in ("++", "--", "-", "~", "+") and _truth(_inner(n)):
            return "%s of a _Bool" % n["opcode"]
        if k == "CompoundAssignOperator" and _truth(n):
            return "%s to a _Bool" % n.get("opcode")
        if n.get("castKind") == "IntegralToBoolean" and not _yes_or_no(_inner(n)):
            return "a number that becomes a _Bool"
        if k == "CharacterLiteral" and not 0 <= n.get("value", -1) < 128:
            return "a character beyond ASCII"
        if k == "UnaryExprOrTypeTraitExpr" and (n.get("name") != "sizeof" or not n.get("argType") or set(
                WORD.findall(n["argType"].get("desugaredQualType") or n["argType"]["qualType"])) - C_WHOLE or "*" in n["argType"]["qualType"]):
            return "%s of something that is no plain whole-number type" % n.get("name")
        if k == "SwitchStmt":
            on, body = n["inner"][0], n["inner"][-1]
            if (on.get("type") or {}).get("qualType") != "int" or body.get("kind") != "CompoundStmt":
                return "a switch over something that is no int"
            for x in body.get("inner", []):
                while isinstance(x, dict) and x.get("kind") in ("CaseStmt", "DefaultStmt"):
                    labels.add(x["id"])
                    x = x["inner"][-1]
        if k in ("CaseStmt", "DefaultStmt") and n["id"] not in labels:
            return "a label of a switch inside another statement"
        if k == "CaseStmt" and (n.get("isGNURange") or any((x.get("type") or {}).get("qualType") != "int" for x in _below(n["inner"][0]))):
            return "a case that is no plain int"
        if _changes(n) and not _is_whole(_up(n)):
            what, top = _named(n["inner"][0]), n
            while not _is_whole(top["_up"]):
                top = top["_up"]
            if what is None or sum((x.get("referencedDecl") or {}).get("id") == what for x in _below(top)) != 1:
                return "a change inside an expression of something that it names twice, or that is no plain variable"
        if k == "FieldDecl" and n.get("isBitfield"):
            return "a bit-field"
        if k == "RecordDecl" and (n.get("tagUsed") != "struct" or n.get("parentDeclContextId") and not n.get("name")):
            return "a union or a struct without a name"
        if k == "VarDecl" and (n.get("tls") or n.get("storageClass") in ("register", "auto")):
            return "a variable with a special place"
        if k == "FunctionDecl" and n.get("variadic"):
            return "a function with any number of arguments"
        if k == "DeclRefExpr":
            r = n.get("referencedDecl") or {}
            who = r.get("name", "")
            if r.get("kind") == "FunctionDecl":
                if who in code:
                    if who not in seen:
                        seen.add(who)
                        todo.append(code[who])
                elif who.startswith("__"):
                    return "%s, which belongs to the compiler" % who
            elif r.get("kind") == "VarDecl" and who in outside and who not in seen:
                seen.add(who)
                todo += outside[who]
        if k == "CallExpr":
            f = n.get("inner", [{}])[0]
            while f.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                f = f.get("inner", [{}])[0]
            if f.get("kind") != "DeclRefExpr" or (f.get("referencedDecl") or {}).get("kind") != "FunctionDecl":
                return "a call through a pointer"
            up, who = _up(n), f["referencedDecl"]["name"]
            if not (_is_whole(up) or up.get("kind") == "BinaryOperator" and up.get("opcode") == "=" and _named(up["inner"][0]) and _is_whole(_up(up))) and (
                    not ONLY_READ.match(who) if who not in code else _seen_outside(who, code)):
                return "a call of %s, which can change something, inside an expression" % who
        for x in n.get("inner", []):
            if isinstance(x, dict):
                x["_up"] = n
                todo.append(x)
    return None


# ---------------------------------------------------------------- Java and Rust, on the syntax tree of tree-sitter

def _t(n):
    return n.text.decode("utf-8", "replace")


ASCII = re.compile(r'"[ !#-\[\]-~]*"')
JAVA_KINDS = set("""method_declaration modifiers formal_parameters formal_parameter block local_variable_declaration variable_declarator
expression_statement if_statement while_statement do_statement for_statement enhanced_for_statement return_statement break_statement
continue_statement labeled_statement throw_statement assignment_expression binary_expression unary_expression update_expression ternary_expression
parenthesized_expression cast_expression array_access array_creation_expression array_initializer dimensions dimensions_expr field_access
method_invocation argument_list identifier integral_type floating_point_type boolean_type void_type array_type type_identifier
decimal_integer_literal hex_integer_literal binary_integer_literal decimal_floating_point_literal true false character_literal string_literal
string_fragment object_creation_expression throws switch_expression switch_block switch_block_statement_group switch_rule switch_label
scoped_type_identifier null_literal""".split())
JAVA_MATH = {"abs", "max", "min", "floorMod", "floorDiv"}
JAVA_TEXT = {"length", "charAt", "isEmpty", "equals", "startsWith", "endsWith"}      # of a String
JAVA_THROWN = re.compile(r"(?:java\.lang\.)?(?:\w*Exception|\w*Error)\Z")
JAVA_LIMITS = re.compile(r"(?:Integer|Long|Short|Byte|Character)\.(?:MAX_VALUE|MIN_VALUE)\Z")


def _all(n):
    todo = [n]
    while todo:
        x = todo.pop()
        yield x
        todo += x.children


def _number(n, texts):
    """Whether this expression is a number whatever it is given; `texts`: every name of the file that is declared with a text."""
    if n.type in ("parenthesized_expression", "unary_expression", "update_expression", "ternary_expression", "binary_expression", "array_access"):
        return n.type == "binary_expression" and _t(n.child_by_field_name("operator")) not in ("+",) or not any(
            x.type in ("string_literal", "null_literal") or x.type == "identifier" and _t(x) in texts for x in _all(n))
    if n.type == "method_invocation":
        return _t(n.child_by_field_name("name")) not in texts
    if n.type == "cast_expression":
        return n.child_by_field_name("type").type in ("integral_type", "floating_point_type")
    return n.type.endswith("_literal") and n.type not in ("string_literal", "null_literal") or n.type == "field_access" or n.type == "identifier" and _t(n) not in texts


ALONE = ("variable_declarator", "block", "switch_block_statement_group", "constructor_body", "switch_expression")


def _above(n):
    n = n.parent
    while n is not None and n.type in ("parenthesized_expression", "cast_expression"):
        n = n.parent
    return n


def _alone(n):
    """Whether an expression with this node above it stands alone."""
    return n is None or n.type.endswith("_statement") or n.type in ALONE


def _method(n):
    """The id of the method around a node, or None."""
    while n is not None and n.type != "method_declaration":
        n = n.parent
    return n and n.id


def _java_outside(method, methods):
    """Whether a call of one of the methods with this name changes something that its caller can see, itself or through what it calls."""
    todo, met = [method], {method}
    while todo:
        for m in methods[todo.pop()]:
            own = {_t(x.child_by_field_name("name")) for x in _all(m) if x.type in ("formal_parameter", "variable_declarator", "enhanced_for_statement") and x.child_by_field_name("name")}
            for x in _all(m):
                if x.type in ("assignment_expression", "update_expression"):
                    t = x.child_by_field_name("left") or next(y for y in x.children if y.is_named)
                    if t.type != "identifier" or _t(t) not in own:
                        return True
                if x.type == "method_invocation":
                    who = _t(x.child_by_field_name("name"))
                    if who in methods and who not in met:
                        met.add(who)
                        todo.append(who)
    return False


def java(text, name, path=None):
    root = front_ts.parser("java").parse(text.encode()).root_node
    if root.has_error:
        return "its file could not be read"
    methods, declared, todo = {}, set(), [root]
    while todo:
        n = todo.pop()
        if n.type == "method_declaration":
            methods.setdefault(_t(n.child_by_field_name("name")), []).append(n)
        if n.type in ("class_declaration", "interface_declaration", "enum_declaration", "record_declaration", "type_parameter", "annotation_type_declaration"):
            declared.update(_t(x) for x in n.children if x.type in ("identifier", "type_identifier"))
        todo += n.children
    if declared & {"String", "Math", "Integer", "Long", "Short", "Byte", "Character"} or re.search(r"^\s*import\s+static\b", text, re.M):
        return "a name of java.lang has another meaning in its file"
    short = name.split(".")[-1].split("(")[0]
    if short not in methods:
        return "%s was not found" % short
    # (the method that declares it, or None for a field or a method; the name)
    texts = {(_method(x.parent.parent if x.parent.type == "method_declaration" else x), _t(x)) for x in _all(root) if x.type == "identifier" and x.parent.type in ("formal_parameter", "variable_declarator", "enhanced_for_statement", "method_declaration")
             and "String" in _t(x.parent.parent if x.parent.type == "variable_declarator" else x.parent).split("{")[0]}
    todo, seen, thrown = [x for x in methods[short]], {short}, set()
    first = len(todo)
    while todo:
        n = todo.pop()
        k = n.type
        if not n.is_named or k in ("line_comment", "block_comment"):
            continue
        if k not in JAVA_KINDS:
            return "the list has no %s" % k.replace("_", " ")
        if k == "method_declaration":
            mods = next((_t(x) for x in n.children if x.type == "modifiers"), "")
            if "static" not in mods.split() or re.search(r"\b(synchronized|native|strictfp|abstract)\b|@", mods):
                return "%s is not a plain static method" % _t(n.child_by_field_name("name"))
            if n.child_by_field_name("body") is None:
                return "%s has no code" % _t(n.child_by_field_name("name"))
        if k == "type_identifier" and n.id not in thrown and _t(n) != "String":
            return "the type %s" % _t(n)
        if k == "scoped_type_identifier" and n.id not in thrown:
            return "the type %s" % _t(n)
        if k == "throws":
            continue
        if k == "switch_rule":
            return "a switch with arrows"
        if k == "switch_label" and (sum(x.is_named for x in n.children) > 1 or any(x.type not in ("decimal_integer_literal", "character_literal") for x in n.children if x.is_named)):
            return "a case that is no plain number or character"
        if k == "switch_expression" and not _alone(n.parent):
            return "a switch that gives a value"
        if k == "assignment_expression" and _t(n.child_by_field_name("operator")) in ("<<=", ">>=", ">>>=") and not re.fullmatch(r"[12]?\d|3[01]", _t(n.child_by_field_name("right"))):
            return "%s by something that is no number from 0 to 31" % _t(n.child_by_field_name("operator"))
        if k in ("assignment_expression", "update_expression") and not _alone(_above(n)):
            what, top = n.child_by_field_name("left") or next(x for x in n.children if x.is_named), n
            while not _alone(top.parent):
                top = top.parent
            if what.type != "identifier" or sum(x.type == "identifier" and _t(x) == _t(what) for x in _all(top)) != 1:
                return "a change inside an expression of something that it names twice, or that is no plain variable"
        if k == "string_literal" and not ASCII.fullmatch(_t(n)):
            return "a text with an escape or beyond ASCII"
        if k == "character_literal" and not re.fullmatch(r"'[ -&(-\[\]-~]'", _t(n)):
            return "a character with an escape or beyond ASCII"
        if k in ("binary_expression", "assignment_expression") and _t(n.child_by_field_name("operator")) in ("+", "+=") and not all(
                _number(n.child_by_field_name(x), {t for m, t in texts if m in (None, _method(n))}) for x in ("left", "right")):
            return "+ on something that may be a text"
        if k == "binary_expression" and (_t(n.child_by_field_name("operator")) == "instanceof"):
            return "instanceof"
        if k == "field_access":
            if JAVA_LIMITS.match(re.sub(r"\s", "", _t(n))):
                continue
            if _t(n.child_by_field_name("field")) != "length":
                return "the field %s" % _t(n)[:50]
        if k == "object_creation_expression":
            kind = n.child_by_field_name("type")
            if n.parent.type != "throw_statement" or not JAVA_THROWN.match(_t(kind)) or _t(kind).split(".")[-1] in declared or any(x.type == "class_body" for x in n.children):
                return "new %s" % _t(kind)[:40]
            continue                    # what a thrown error says does not matter, but its parts must have no effect
        if k == "throw_statement" and not any(x.type == "object_creation_expression" for x in n.children):
            return "throw of something that is not made there"
        if k == "method_invocation":
            on, what = n.child_by_field_name("object"), _t(n.child_by_field_name("name"))
            args = n.child_by_field_name("arguments")
            if on is None or on.type == "identifier" and _t(on) in declared:
                if what not in methods:
                    return "the method %s" % what
                up = _above(n)
                if not (_alone(up) or up.type == "assignment_expression" and _t(up.child_by_field_name("operator")) == "=" and up.child_by_field_name("left").type == "identifier" and _alone(
                        _above(up))) and _java_outside(what, methods):
                    return "a call of %s, which can change something, inside an expression" % what
                if what not in seen:
                    seen.add(what)
                    todo += methods[what]
            elif _t(on) in ("Math", "java.lang.Math") and what in JAVA_MATH:
                pass
            elif what in JAVA_TEXT and what not in methods and _t(on) not in ("Integer", "Long", "Character", "Objects", "Arrays"):
                todo.append(on)
            else:
                return "the method %s" % _t(n).split("(")[0][:50]
            todo.append(args)
            continue
        todo += n.children
    return None if first else "%s was not found" % short


RUST_KINDS = set("""function_item visibility_modifier parameters parameter block let_declaration expression_statement if_expression
else_clause while_expression loop_expression for_expression match_expression match_block match_arm match_pattern or_pattern range_pattern
tuple_pattern tuple_struct_pattern mut_pattern return_expression break_expression continue_expression assignment_expression
compound_assignment_expr binary_expression unary_expression parenthesized_expression type_cast_expression index_expression call_expression
arguments field_expression reference_expression tuple_expression array_expression range_expression identifier field_identifier
primitive_type reference_type array_type tuple_type unit_type unit_expression generic_type type_arguments type_identifier scoped_identifier
integer_literal boolean_literal char_literal negative_literal string_literal string_content mutable_specifier label
macro_invocation let_condition let_chain empty_statement inner_attribute_item""".split())
RUST_TYPES = {"i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "bool", "char", "str"}
WAYS = [w + "_" + o for w in ("wrapping", "checked", "saturating", "overflowing") for o in ("add", "sub", "mul", "div", "rem", "neg", "shl", "shr", "abs", "pow")]
RUST_METHODS = set(WAYS) | set("""abs unsigned_abs pow min max signum is_negative is_positive rem_euclid div_euclid abs_diff count_ones count_zeros
leading_zeros trailing_zeros rotate_left rotate_right swap_bytes is_power_of_two len is_empty is_some is_none is_ok is_err unwrap_or
get copied clamp""".split())
RUST_PATHS = re.compile(r"(?:(?:i|u)(?:8|16|32|64|128|size)::(?:MAX|MIN|BITS|from|%s)|(?:std::cmp::|core::cmp::)?(?:min|max))\Z" % "|".join(sorted(set(WAYS) | {"pow", "abs"})))
RUST_NAMES = {"Some", "None", "Ok", "Err", "Option", "Result"}


def rust(text, name, path=None):
    root = front_ts.parser("rust").parse(text.encode()).root_node
    if root.has_error:
        return "its file could not be read"
    functions, others, constants, todo = {}, set(), {}, [root]
    while todo:
        n = todo.pop()
        if n.type == "function_item":
            functions.setdefault(_t(n.child_by_field_name("name")), []).append(n)
        elif n.type in ("struct_item", "enum_item", "union_item", "trait_item", "type_item", "mod_item", "macro_definition"):
            others.add(_t(n.child_by_field_name("name")))
        elif n.type == "const_item":
            constants.setdefault(_t(n.child_by_field_name("name")), []).append(n)
        elif n.type == "use_declaration":
            others.update(WORD.findall(_t(n)))
        todo += n.children
    if others & (RUST_NAMES | RUST_TYPES) or set(functions) & {"min", "max"}:
        return "a name of the standard library has another meaning in its file"
    short = re.split(r"\.|::", name)[-1]
    if len(functions.get(short, [])) != 1:
        return "%s was not found, or more than once" % short
    todo, seen = [functions[short][0]], {short}
    while todo:
        n = todo.pop()
        k = n.type
        if not n.is_named or k in ("line_comment", "block_comment"):
            continue
        if k not in RUST_KINDS:
            return "the list has no %s" % k.replace("_", " ")
        if k == "function_item":
            before = n.prev_named_sibling
            while before is not None and before.type in ("line_comment", "block_comment", "attribute_item"):
                if before.type == "attribute_item" and not re.match(r"#\[\s*(allow|must_use|inline|doc)\b", _t(before)):
                    return "the attribute %s" % _t(before)[:40]
                before = before.prev_named_sibling
            if any(x.type in ("type_parameters", "where_clause", "function_modifiers", "self_parameter") for x in n.children):
                return "%s is not a plain function" % _t(n.child_by_field_name("name"))
        if k == "primitive_type" and _t(n) not in RUST_TYPES:
            return "the type %s" % _t(n)
        if k == "type_identifier" and _t(n) not in ("Option", "Result"):
            return "the type %s" % _t(n)
        if k == "integer_literal" and re.search(r"f(32|64)$", _t(n)) and not _t(n).startswith("0x"):
            return "a floating-point number"
        if k == "string_literal" and not ASCII.fullmatch(_t(n)):
            return "a text with an escape or beyond ASCII"
        if k == "char_literal" and not re.fullmatch(r"'[ -&(-\[\]-~]'", _t(n)):
            return "a character with an escape or beyond ASCII"
        if k == "field_expression" and n.parent.type != "call_expression" and not _t(n.child_by_field_name("field")).isdigit():
            return "the field %s" % _t(n)[:40]
        if k == "scoped_identifier":
            if not RUST_PATHS.match(re.sub(r"\s", "", _t(n))):
                return "the name %s" % _t(n)[:50]
            continue
        if k == "identifier":
            w = _t(n)
            if w in constants and w not in seen:
                seen.add(w)
                if len(constants[w]) != 1:
                    return "%s is given more than once" % w
                todo += [constants[w][0].child_by_field_name("type"), constants[w][0].child_by_field_name("value")]
            elif w in functions and w not in seen and not (n.parent.type == "function_item"):
                seen.add(w)
                if len(functions[w]) != 1:
                    return "%s is given more than once" % w
                todo += functions[w]
        if k == "macro_invocation":
            m = _t(n.child_by_field_name("macro"))
            inside = next((_t(x) for x in n.children if x.type == "token_tree"), "()")[1:-1]
            if m in ("panic", "unreachable", "unimplemented", "todo") and not re.sub(ASCII, "", inside).strip():
                continue
            if m not in ("assert", "assert_eq", "assert_ne") or m in others:
                return "the macro %s" % m
            sub = front_ts.parser("rust").parse(("fn ap_m() { (%s,); }" % inside).encode()).root_node
            if sub.has_error:
                return "the macro %s" % m
            KEEP.append(sub)
            todo.append(sub.children[0].child_by_field_name("body"))
            continue
        if k == "block" and n.parent.type in ("binary_expression", "arguments", "index_expression", "array_expression", "tuple_expression", "unary_expression", "type_cast_expression",
                                              "compound_assignment_expr", "range_expression", "reference_expression", "parenthesized_expression", "field_expression"):
            return "a block inside an expression"
        if k == "call_expression":
            f, up = n.child_by_field_name("function"), n.parent
            if f.type == "identifier" and _t(f) in functions and any(x.type == "mutable_specifier" and x.parent.type == "reference_type" for x in _all(functions[_t(f)][0].child_by_field_name("parameters"))) and not (
                    up.type in ("expression_statement", "let_declaration", "block", "return_expression") or up.type == "assignment_expression" and up.child_by_field_name("left").type == "identifier"):
                return "a call of %s, which can change something, inside an expression" % _t(f)
            if f.type == "field_expression":
                if _t(f.child_by_field_name("field")) not in RUST_METHODS:
                    return "the method %s" % _t(f.child_by_field_name("field"))
                todo += [f.child_by_field_name("value"), n.child_by_field_name("arguments")]
                continue
            if f.type not in ("identifier", "scoped_identifier") or f.type == "identifier" and _t(f) not in functions and _t(f) not in RUST_NAMES:
                return "a call of %s" % _t(f)[:40]
        todo += n.children
    return None


KEEP = []       # trees whose nodes are looked at later must stay alive
