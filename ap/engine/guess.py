"""Types for the parameters of a Python function that declares none, read from how the body uses them.

A guess is only ever used to choose inputs for testing. It is never the basis of a proof, it is always named in the
answer, and a failure found with it is reported as one on a guessed type. Where the uses do not agree, or say nothing,
there is no guess."""
import ast

TEXT = set("capitalize casefold center encode endswith expandtabs find format isalnum isalpha isascii isdecimal isdigit "
           "isidentifier islower isnumeric isprintable isspace istitle isupper join ljust lower lstrip partition replace rfind "
           "rjust rpartition rsplit rstrip split splitlines startswith strip swapcase title translate upper zfill".split())
LIST = {"append", "extend", "insert", "sort", "reverse"}
DICT = {"items", "keys", "values", "setdefault"}
SHARED = {"count", "index", "copy", "pop", "get", "remove", "clear"}        # of several types: they say too little
NAMES = set("s string str text word name title date line sentence message msg url path filename email key token label char "
            "paragraph pattern prefix suffix code".split())
NUMBER, SEVERAL = "number", "several"


class NoGuess(Exception):
    pass


def constant(node):
    """The kind of a literal, or None."""
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        node = node.operand
    if isinstance(node, ast.Constant):
        v = node.value
        return "bool" if isinstance(v, bool) else NUMBER if isinstance(v, (int, float)) else "str" if isinstance(v, str) else None
    if isinstance(node, (ast.List, ast.ListComp)):
        return "list"
    if isinstance(node, (ast.Tuple, ast.Set)) and node.elts:
        kinds = {constant(e) for e in node.elts}
        return "in " + kinds.pop() if len(kinds) == 1 and None not in kinds else None
    return None


def kind(name, trees, depth=0):
    """The type of `name` as text, from its uses, or None when nothing was said."""
    if depth > 2:
        return None
    said, elements, real = set(), [], False
    for tree in trees:
        up = {c: p for p in ast.walk(tree) for c in ast.iter_child_nodes(p)}
        for n in ast.walk(tree):
            if not (isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Load)):
                continue
            p = up.get(n)
            if isinstance(p, ast.Attribute):
                call = up.get(p)
                if not (isinstance(call, ast.Call) and call.func is p):
                    raise NoGuess("its attribute %s is used" % p.attr)
                if p.attr in TEXT:
                    said.add("str")
                elif p.attr in LIST:
                    said.add("list")
                elif p.attr in DICT:
                    said.add("dict")
                elif p.attr not in SHARED:
                    raise NoGuess("its method %s is called" % p.attr)
            elif isinstance(p, ast.Subscript) and p.value is n:
                if constant(p.slice) == "str":
                    raise NoGuess("it is a record with the key %r" % p.slice.value)
                said.add(SEVERAL)
                g = up.get(p)
                if isinstance(g, (ast.BinOp, ast.AugAssign)) and not isinstance(p.slice, ast.Slice):
                    other = [constant(x) for x in ast.iter_child_nodes(g) if x is not p]
                    elements.append("str" if "str" in other else NUMBER)
            elif isinstance(p, (ast.For, ast.comprehension)) and p.iter is n:
                said.add(SEVERAL)
                if not isinstance(p.target, ast.Name):
                    raise NoGuess("its elements are taken apart")
                inner = kind(p.target.id, trees, depth + 1)
                elements.append(inner)
            elif isinstance(p, ast.Call) and n in p.args and isinstance(p.func, ast.Name):
                f = p.func.id
                if f in ("sum",) or f in ("max", "min") and len(p.args) == 1:
                    said.add("list")
                    elements.append(NUMBER)
                elif f in ("range", "abs", "round", "divmod", "chr") or f in ("max", "min"):
                    said.add(NUMBER)
                elif f in ("len", "sorted", "enumerate", "set", "list", "tuple", "reversed", "any", "all"):
                    said.add(SEVERAL)
                elif f == "ord":
                    raise NoGuess("it is a single character")
                elif f == "int":
                    said.add("str")
                elif f == "isinstance" or f not in ("str", "bool", "print", "repr", "type", "float"):
                    raise NoGuess("it is given to %s" % f)
            elif isinstance(p, ast.Call):
                fn = p.func
                if not (isinstance(fn, ast.Attribute) and fn.attr in ("append", "add", "insert")):
                    raise NoGuess("it is given to another function")
            elif isinstance(p, (ast.BinOp, ast.AugAssign)):
                sides = [p.left, p.right] if isinstance(p, ast.BinOp) else [p.target, p.value]
                other = constant(sides[0] if sides[1] is n else sides[1])
                if other == "str":
                    said.add("str")
                elif not isinstance(p.op, (ast.Add, ast.Mult)) or other == NUMBER:
                    said.add(NUMBER)
                elif other in (None, "list"):
                    said.add("list" if other else "sum")
                real = real or any(isinstance(x, ast.Constant) and isinstance(x.value, float) for x in sides)
            elif isinstance(p, ast.UnaryOp) and not isinstance(p.op, ast.Not):
                said.add(NUMBER)
            elif isinstance(p, ast.Compare):
                sides = [p.left] + p.comparators
                i = sides.index(n)
                if i and isinstance(p.ops[i - 1], (ast.In, ast.NotIn)):
                    said.add(SEVERAL)
                else:
                    for x in sides:
                        got = constant(x)
                        if got and x is not n:
                            said.add(got.replace("in ", ""))
                            real = real or any(isinstance(y, ast.Constant) and isinstance(y.value, float) for y in ast.walk(x))
                    if any(isinstance(o, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)) for o in p.ops):
                        said.add("sum")
    weak = "sum" in said
    said.discard("sum")
    if "str" in said and said <= {"str", SEVERAL}:
        return "str"
    if said == {"bool"}:
        return "bool"
    if said and said <= {NUMBER, "bool"} or not said and weak:
        return "float" if real else "int"
    if said and said <= {"list", SEVERAL}:
        known = {e for e in elements if e}
        if "list" not in said and not known & {NUMBER, "int", "float"} and (
                not known or known == {"str"}):       # what is done with it can be done with a text and with a list
            if name.lower().strip("_0123456789") in NAMES:
                return "str"
            raise NoGuess("it could be a text or a list")
        if len(known) > 1:
            raise NoGuess("its elements are used in different ways")
        e = known.pop() if known else NUMBER
        return "list[%s]" % ("int" if e == NUMBER else e)
    if said and said <= {"dict", SEVERAL}:
        return "dict[str, int]"
    if said:
        raise NoGuess("it is used in different ways")
    return None


def python(text, name, spec=None):
    """(the text with the guessed types written in, {parameter: type}). NoGuess says for which parameter none was found."""
    node = next((n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == name), None)
    if node is None or node.args.vararg or node.args.kwarg or node.args.kwonlyargs:
        raise NoGuess("no guess for this form of function")
    trees = list(node.body)
    for part in ("requires", "ensures"):
        for c in (spec or {}).get(part) or []:
            try:
                trees.append(ast.parse(c.replace("==>", " or "), mode="eval"))
            except SyntaxError:
                pass
    args = node.args.posonlyargs + node.args.args
    given = dict(zip([a.arg for a in args][len(args) - len(node.args.defaults):], node.args.defaults))
    whole = ast.Module(body=[n if isinstance(n, ast.stmt) else ast.Expr(n.body) for n in trees], type_ignores=[])
    types = {}
    for a in args:
        if a.annotation is None:
            try:
                got = kind(a.arg, [whole])
                default = constant(given[a.arg]) if a.arg in given else None
                if default in (NUMBER, "str", "bool") and got in (None, "int", "float", default):
                    got = "float" if isinstance(getattr(given[a.arg], "value", None), float) else {NUMBER: got or "int"}.get(default, default)
                if got is None:
                    raise NoGuess("the code does not show it")
            except NoGuess as e:
                raise NoGuess("parameter %s has no declared type, and the code does not settle it (%s)" % (a.arg, e))
            types[a.arg] = got
    lines = text.split("\n")
    for a in sorted((a for a in args if a.arg in types), key=lambda a: (a.end_lineno, a.end_col_offset), reverse=True):
        row = lines[a.end_lineno - 1].encode("utf-8")
        lines[a.end_lineno - 1] = (row[:a.end_col_offset] + (": " + types[a.arg]).encode() + row[a.end_col_offset:]).decode("utf-8")
    return "\n".join(lines), types


def tested(res, text, name, spec, source=None):
    """`res`, refused because a type is missing, with what testing on guessed types found. Never a proof."""
    from . import testing
    try:
        typed, types = python(text, name, spec)
    except (NoGuess, SyntaxError) as e:
        return dict(res, reason="%s: add type hints to have it checked" % (e if "no declared type" in str(e) else "%s, and %s" % (res["reason"], e)))
    said = ", ".join("%s: %s" % kv for kv in types.items())
    got = testing.python(typed, name, spec, source, guessed=True)
    if got.get("failure"):
        f = got["failure"]
        return dict(res, status="guessed_failure", guessed=types, reason="guessed %s" % said, failures=[{
            "inputs": f["inputs"], "outcome": f["outcome"], "line": f.get("line"), "clause": f.get("clause"),
            "evidence": "found by testing on a guessed type; the real function was run on this input"}])
    ran, odd = got.get("ran") or 0, got.get("odd") or 0
    if odd > ran or not ran:
        why = got.get("skipped") or ("the function does not take values of these types" if odd else "no generated input could be used")
        return dict(res, guessed=types, reason="%s. With the types guessed from the code (%s) it could not be tested: %s" % (res["reason"], said, why))
    out = testing.add(dict(res, reason=res["reason"]), typed, "python", name, spec, source, got=got)
    if out["status"] == "tested_no_violation":
        out = dict(out, guessed=types, reason="guessed %s. %s" % (said, out["reason"]))
    return out
