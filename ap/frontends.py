import ast
import re

import z3 as z
from pycparser import c_ast as c
from pycparser import c_parser

from .core import python_source, require
from .integers import HI, Symbols


def collect(nodes, identifier, translate):
    require(len(nodes) <= 16, "over 16 functions")
    out = {}
    for fn in nodes:
        name = identifier(fn)
        require(
            name not in out and name.isascii() and len(name) < 100, "ambiguous symbol"
        )
        try:
            out[name] = translate(fn)
        except TranslationError:
            raise
        except (ValueError, KeyError):
            out[name] = {"checks": {}}
    return out


class TranslationError(ValueError):
    """An accepted encoding disagrees with the reference semantics or could not be validated."""


def validate_integer_translation(function, source_expr, encoded):
    """Cross-check a standalone Python expression without running project code.

    This path shares CPython's parser and Z3, but no operator mapping, environment
    or expression builder with Symbols. Use integer differences for comparisons.
    """
    names = [a.arg for a in function.args.args]
    def reference(node):
        if isinstance(node, ast.Name):
            return z.Int(f"arg{names.index(node.id)}")
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return z.IntVal(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return 0 - reference(node.operand)
        if isinstance(node, ast.BinOp):
            left, right = reference(node.left), reference(node.right)
            if isinstance(node.op, ast.Add):
                return left - (0 - right)
            if isinstance(node.op, ast.Sub):
                return left + (-right)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            delta = reference(node.left) - reference(node.comparators[0])
            op = node.ops[0]
            if isinstance(op, ast.Lt):
                return delta <= -1
            if isinstance(op, ast.LtE):
                return delta < 1
            if isinstance(op, ast.Gt):
                return delta >= 1
            if isinstance(op, ast.GtE):
                return delta > -1
            if isinstance(op, ast.Eq):
                return z.And(delta <= 0, delta >= 0)
            if isinstance(op, ast.NotEq):
                return z.Or(delta < 0, delta > 0)
        if isinstance(node, ast.IfExp):
            condition = reference(node.test)
            skip = z.Not(condition) if z.is_bool(condition) else condition == 0
            return z.If(skip, reference(node.orelse), reference(node.body))
        raise TranslationError("Missing reference semantics for " + function.name)

    try:
        expected = reference(source_expr)
        if not z.is_int(expected):
            raise TranslationError("Reference result is not an integer")
        solver = z.Solver()
        solver.set(timeout=150)
        solver.add(encoded != expected)
        answer = solver.check()
        if answer == z.sat:
            model = solver.model()
            raise TranslationError(f"Translation mismatch in {function.name}. "
                                   f"Reference {model.eval(expected, model_completion=True)}, "
                                   f"encoded {model.eval(encoded, model_completion=True)}. Proof withheld.")
        if answer != z.unsat:
            raise TranslationError("Translation validation inconclusive. Proof withheld.")
    except z.Z3Exception as exc:
        raise TranslationError("Could not compare translations. Proof withheld.") from exc


class Python:
    model = "python-exact-builtin-int-v1"

    def analyze(self, source, proposals):
        try:
            tree = ast.parse(python_source(source))
        except SyntaxError:
            raise ValueError("Python parse failed") from None
        require(
            all(isinstance(f, ast.FunctionDef) for f in tree.body),
            "expected standalone Python function definitions",
        )
        return collect(
            tree.body, lambda f: f.name, lambda f: self.translate(f, proposals)
        )

    def translate(self, f, proposals):
        a = f.args
        require(
            not (
                f.decorator_list
                or getattr(f, "type_params", [])
                or a.defaults
                or a.kwonlyargs
                or a.vararg
                or a.kwarg
                or a.posonlyargs
            )
        )
        for hint in [p.annotation for p in a.args] + [f.returns]:
            require(hint is None or isinstance(hint, ast.Name) and hint.id == "int")
        s = Symbols([p.arg for p in a.args])
        ops = {
            ast.Add: "+",
            ast.Sub: "-",
            ast.Lt: "<",
            ast.Gt: ">",
            ast.Eq: "==",
            ast.NotEq: "!=",
            ast.LtE: "<=",
            ast.GtE: ">=",
        }

        def expr(e):
            s.step()
            if isinstance(e, ast.Name):
                return s.env[e.id]
            if (
                isinstance(e, ast.Constant)
                and type(e.value) is int
                and e.value.bit_length() <= 256
            ):
                return z.IntVal(e.value)
            if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
                x = expr(e.operand)
                require(z.is_int(x))
                return -x
            if isinstance(e, ast.BinOp):
                return s.combine(ops[type(e.op)], expr(e.left), expr(e.right), True)
            if isinstance(e, ast.Compare) and len(e.ops) == 1:
                return s.combine(
                    ops[type(e.ops[0])], expr(e.left), expr(e.comparators[0]), True
                )
            if isinstance(e, ast.IfExp):
                cond, yes, no = map(expr, (e.test, e.body, e.orelse))
                require(z.is_int(yes) and z.is_int(no))
                return z.If(cond if z.is_bool(cond) else cond != 0, yes, no)
            raise ValueError()

        body = f.body
        if ast.get_docstring(f) is not None:
            body = body[1:]
        require(len(body) == 1 and isinstance(body[0], ast.Return))
        encoded = expr(body[0].value)
        require(z.is_int(encoded))
        validate_integer_translation(f, body[0].value, encoded)
        info = s.finish(encoded, proposals.get(f.name, []))
        info["translation_check"] = "equivalent to reference integer encoding"
        return info


class C:
    model = "c-signed-int32-v1"

    def analyze(self, source, proposals):
        src = source.decode("ascii")
        require(
            not any(x in src for x in ["#", "\\", "??", "/*", "//", "%:"]),
            "C comments and preprocessing unsupported",
        )
        try:
            tree = c_parser.CParser().parse(src)
        except c_parser.ParseError:
            raise ValueError("C parse failed") from None
        require(
            all(isinstance(f, c.FuncDef) for f in tree.ext),
            "expected standalone C function definitions",
        )
        return collect(
            tree.ext, lambda f: f.decl.name, lambda f: self.translate(f, proposals)
        )

    def translate(self, f, proposals):
        def plain(t):
            return (
                isinstance(t, c.TypeDecl)
                and not t.quals
                and isinstance(t.type, c.IdentifierType)
                and t.type.names == ["int"]
            )

        t = f.decl.type
        require(
            isinstance(t, c.FuncDecl)
            and plain(t.type)
            and t.args
            and not f.param_decls
            and not f.decl.funcspec
        )
        require(all(isinstance(p, c.Decl) and plain(p.type) for p in t.args.params))
        s = Symbols([p.name for p in t.args.params], c=True)

        def expr(e, path):
            s.step()
            if isinstance(e, c.ID):
                return s.env[e.name]
            if (
                isinstance(e, c.Constant)
                and e.type == "int"
                and re.fullmatch("0|[1-9][0-9]{0,9}", e.value)
                and int(e.value) <= HI
            ):
                return z.IntVal(int(e.value))
            if isinstance(e, c.TernaryOp):
                cond = expr(e.cond, path) != 0
                return z.If(
                    cond,
                    expr(e.iftrue, z.And(path, cond)),
                    expr(e.iffalse, z.And(path, z.Not(cond))),
                )
            require(isinstance(e, c.BinaryOp))
            return s.combine(e.op, expr(e.left, path), expr(e.right, path), path)

        body = f.body.block_items
        require(body and len(body) == 1 and isinstance(body[0], c.Return))
        return s.finish(
            expr(body[0].expr, z.BoolVal(True)), proposals.get(f.decl.name, [])
        )


def adapters():
    return {".py": Python(), ".c": C()}
