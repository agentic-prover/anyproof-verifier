"""Proof-producing, straight-line integer verification. No project code is run."""
import ast
import copy
import importlib
import json
from pathlib import Path
import re

import z3

from . import affine_certificate, kernel
from .native_names import UnsupportedBinding, check_names
from .core import digest, require, solver_session

LANG = {".c": "c", ".cc": "cpp", ".cpp": "cpp", ".cxx": "cpp",
        ".java": "java", ".rs": "rust", ".py": "python"}
LO, HI = -(2**31), 2**31-1
FORMAT = "anyproof-lean-affine-v1"
BOUND_FORMAT = "anyproof-lean-bound-v1"


def native_source(raw, lang, symbol):
    """Require an entire standalone definition and parse its expression structurally."""
    from tree_sitter import Language, Parser
    require(raw.isascii() and b"\x00" not in raw and b"\\" not in raw and b"#" not in raw,
            "Use a standalone ASCII function without preprocessors or escapes.")
    parser = Parser(Language(importlib.import_module("tree_sitter_" + lang).language()))
    root = parser.parse(raw).root_node
    require(not root.has_error and root.named_child_count == 1, "Expected one complete definition.")
    node = root.named_children[0]
    name = r"[A-Za-z_][a-zA-Z_0-9]*"
    text = raw.decode("ascii").strip()
    if lang == "java":
        require(node.type == "class_declaration", "Expected one Java class.")
        owner = node.child_by_field_name("name").text.decode()
        body = node.child_by_field_name("body")
        require(body.named_child_count == 1, "Use one static method in a standalone class.")
        node = body.named_children[0]
        require(node.type == "method_declaration" and symbol in
                (node.child_by_field_name("name").text.decode(), owner+"."+node.child_by_field_name("name").text.decode()),
                "Select the exact static method.")
        symbol = symbol.split(".")[-1]
        pattern = rf"(?:public\s+)?(?:final\s+)?class\s+{name}\s*\{{\s*(?:(?:public|private|protected)\s+)?static\s+int\s+({name})\s*\(([^()]*)\)\s*\{{\s*([^{{}}]+)\s*\}}\s*\}}"
    elif lang == "rust":
        require(node.type == "function_item", "Expected a Rust i32 function.")
        pattern = rf"(?:pub\s+)?fn\s+({name})\s*\(([^()]*)\)\s*->\s*i32\s*\{{\s*([^{{}}]+)\s*\}}"
    else:
        require(node.type == "function_definition", "Expected a standalone int function.")
        pattern = rf"(?:static\s+)?int\s+({name})\s*\(([^()]*)\)\s*\{{\s*([^{{}}]+)\s*\}}"
    match = re.fullmatch(pattern, text)
    require(match and match[1] == symbol, "Expected the named, single-return integer function.")
    names = []
    for field in match[2].split(","):
        arg = re.fullmatch(rf"({name})\s*:\s*i32" if lang == "rust" else rf"int\s+({name})", field.strip())
        require(arg and arg[1] not in names and arg[1] != "result", "Use distinct named int or i32 parameters.")
        names.append(arg[1])
    require(1 <= len(names) <= 3, "Use one to three parameters.")
    body = node.child_by_field_name("body")
    require(1 <= body.named_child_count <= 9, "Expected up to eight local assignments and one return.")
    locals_ = {}
    expr = body.named_children[-1]
    if expr.type == "expression_statement" and lang == "rust":
        require(expr.named_child_count == 1, "Invalid Rust return.")
        expr = expr.named_children[0]
        require(expr.type == "return_expression", "Missing Rust return.")
    if expr.type in ("return_statement", "return_expression"):
        require(expr.named_child_count == 1, "Ambiguous return.")
        expr = expr.named_children[0]
    else:
        require(lang == "rust", "Missing return.")

    def read(n, depth=0):
        require(depth <= 24, "Expression too deep.")
        t = n.text.decode()
        if n.type == "identifier" and t in locals_:
            return locals_[t]
        if n.type == "identifier" and t in names:
            return ast.Name(id=t, ctx=ast.Load())
        if n.type in ("decimal_integer_literal", "integer_literal", "number_literal"):
            require(re.fullmatch(r"0|[1-9][0-9]{0,9}", t) and int(t) <= HI, "Expected a decimal int literal.")
            return ast.Constant(value=int(t))
        if n.type == "parenthesized_expression" and n.named_child_count == 1:
            return read(n.named_children[0], depth+1)
        if n.type == "unary_expression" and n.child_count == 2 and n.children[0].text == b"-":
            return ast.UnaryOp(op=ast.USub(), operand=read(n.children[1], depth+1))
        ops = {b"+": ast.Add, b"-": ast.Sub, b"*": ast.Mult}
        require(n.type == "binary_expression" and n.child_count == 3 and n.children[1].text in ops,
                "Only integer literals, parameters, +, - and multiplication by constants are supported.")
        return ast.BinOp(left=read(n.children[0], depth+1), op=ops[n.children[1].text](),
                         right=read(n.children[2], depth+1))

    for stmt in body.named_children[:-1]:
        kind = {"java": "local_variable_declaration", "rust": "let_declaration"}.get(lang, "declaration")
        require(stmt.type == kind, "Expected a fresh local integer declaration.")
        decl = stmt if lang == "rust" else stmt.child_by_field_name("declarator")
        require(decl is not None, "Missing local initializer.")
        value = decl.child_by_field_name("value")
        require(value is not None, "Missing local value.")
        prefix = rf"let\s+({name})(?:\s*:\s*i32)?" if lang == "rust" else rf"int\s+({name})"
        binding = re.fullmatch(prefix + r"\s*=\s*" + re.escape(value.text.decode()) + r"\s*;", stmt.text.decode())
        require(binding and binding[1] not in names and binding[1] not in locals_
                and binding[1] not in ("result", "_"), "Expected a fresh local name and one initializer.")
        locals_[binding[1]] = read(value)
        require(sum(1 for _ in ast.walk(locals_[binding[1]])) <= 100, "Local expression too large.")
    check_names(lang, symbol, [*names, *locals_] + ([owner] if lang == "java" else []))
    result = copy.copy(read(expr))
    require(sum(1 for _ in ast.walk(result)) <= 100, "Expanded native expression too large.")
    result._initializers = tuple(locals_.values())
    return names, result


def native_reference(raw, lang, symbol):
    """Check native parameter order and expression grouping with a separate parser."""
    text = raw.decode("ascii")
    require(not any(mark in text for mark in ("++", "--", "/*", "//", "#", "\\")),
            "Unsupported tokens in the native source.")
    header, body = text.rsplit("{", 1)
    name = symbol.rsplit(".", 1)[-1]
    fields = re.search(r"\b" + re.escape(name) + r"\s*\(([^()]*)\)", header)
    require(fields, "Missing parameter list in source replay.")
    names = [item.split(":")[0].strip() if lang == "rust" else item.split()[-1]
             for item in fields[1].split(",")]
    expression = body.split("}", 1)[0].strip()
    locals_ = {}

    def parsed(text):
        require(re.fullmatch(r"[a-zA-Z0-9_()+*\s-]+", text), "Unsupported return expression.")

        class Expand(ast.NodeTransformer):
            def visit_Name(self, node):
                require(node.id in names or node.id in locals_, "Unbound native name.")
                return locals_.get(node.id, node)

        value = Expand().visit(ast.parse("(" + text + ")", mode="eval").body)
        require(sum(1 for _ in ast.walk(value)) <= 100, "Expanded native expression too large.")
        return value

    while "=" in expression:
        first, separator, expression = expression.partition(";")
        require(separator and len(locals_) < 8, "Expected a terminated local declaration.")
        left, _, rhs = first.partition("=")
        words = left.replace(":", " : ").split()
        require(len(words) >= 2 and (words[0] == "let" and words[2:] in ([], [":", "i32"])
                if lang == "rust" else words[0] == "int" and len(words) == 2),
                "Invalid local declaration.")
        key = words[1]
        require(key not in names and key not in locals_, "Shadowed local.")
        locals_[key] = parsed(rhs.strip())
        expression = expression.strip()
    if expression.startswith("return") and re.match(r"return\b", expression):
        expression = expression[6:].strip()
    expression = expression.removesuffix(";").strip()
    require(re.fullmatch(r"[a-zA-Z0-9_()+*\s-]+", expression), "Unsupported return expression.")
    result = copy.copy(parsed(expression))
    result._initializers = tuple(locals_.values())
    return names, result


def encode(node, env, checks):
    """Produce a closed constructor tree and an independent Z3 expression."""
    if isinstance(node, ast.Name) and node.id in env:
        i = list(env).index(node.id)
        return "." + "xyz"[i], env[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value.bit_length() <= 192:
        return f"(.lit ({node.value} : Int))", z3.IntVal(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        a, x = encode(node.operand, env, checks)
        tree, term = f"(.neg {a})", -x
    else:
        require(isinstance(node, ast.BinOp), "Expected a straight-line affine expression.")
        a, x = encode(node.left, env, checks)
        b, y = encode(node.right, env, checks)
        if isinstance(node.op, ast.Add):
            tree, term = f"(.plus {a} {b})", x + y
        elif isinstance(node.op, ast.Sub):
            tree, term = f"(.minus {a} {b})", x - y
        elif isinstance(node.op, ast.Mult) and isinstance(node.left, ast.Constant):
            tree, term = f"(.left ({node.left.value} : Int) {b})", x * y
        elif isinstance(node.op, ast.Mult) and isinstance(node.right, ast.Constant):
            tree, term = f"(.right {a} ({node.right.value} : Int))", x * y
        else:
            raise ValueError("Only multiplication by an integer literal is supported.")
    checks.append(z3.And(term >= LO, term <= HI))
    return tree, term


def solve_coefficients(terms, variables):
    """Ask Z3 for a common form. Basis evaluation is a search heuristic only."""
    solver = z3.Solver()
    solver.set(timeout=1200)
    coeff = z3.Ints("c0 c1 c2 offset")
    for i in range(4):
        bindings = [(x, z3.IntVal(int(j == i))) for j, x in enumerate(variables)]
        for term in terms:
            solver.add(z3.substitute(term, *bindings) == coeff[3] + (coeff[i] if i < 3 else 0))
    require(solver.check() == z3.sat, "No common global affine certificate. Scoped equalities need another proof.")
    return [solver.model().eval(x).as_long() for x in coeff]


def native_steps(node):
    return getattr(node, "_initializers", ())


def native_local_module(raw, declaration, names, expected):
    """Require Lean to recover ordered initializers and final expression from the original bytes."""
    lang, owner, name, source = declaration
    require(lang in ("c", "cpp", "java", "rust") and source == list(raw),
            "Native declaration differs from original source bytes.")
    symbol = bytes(name).decode("ascii")
    params, node = native_source(raw, lang, symbol)
    require(params == names and native_steps(node), "Missing native assignments.")
    env = {key: z3.Int(f"x{i}") for i, key in enumerate(names)}
    steps = ", ".join(encode(e, env, [])[0] for e in native_steps(node))
    readers = ("Bindings.lean", "PythonSource.lean", "PythonLocals.lean", "NativeBody.lean",
               "Machine32.lean", "NativeLocals.lean")
    code = "".join(Path(__file__).with_name(f).read_text(encoding="utf8") for f in readers)
    expected.update({"nativeSelection", "parameterAgreement", "sourceAgreement", "stepsInRange",
                     "AffineVC.checkedSteps", "AffineVC.machineAgreement", "AffineVC.wordCorrespondence"})
    return code + f"""
def nativeProgram := readNativeLocals .{lang} {owner} {name} {list(raw)}
def initializers : List Expr := [{steps}]
def recoveredNames := nativeProgram.map Prod.fst
def readLocalBody (names : Words) : Option Expr := do
  let (ids, _, result) ← nativeProgram
  guard (names == ids)
  return result
set_option maxRecDepth 4096 in
theorem nativeSelection : nativeProgram = some (paramBytes, initializers, inputExpr) := by rfl
theorem parameterAgreement : recoveredNames = some paramBytes := by
  unfold recoveredNames
  rw [nativeSelection]
  rfl
theorem sourceAgreement : readLocalBody paramBytes = some inputExpr := by
  unfold readLocalBody
  rw [nativeSelection]
  rfl
theorem stepsInRange (x y z : Int) (h : domain x y z) : safeSteps x y z initializers := by
  simp [initializers, safeSteps, domain, fits, safe, value] at * <;> omega
"""


def local_machine(code, inventory, is_bound):
    theorem = "nativeLocalBound" if is_bound else "nativeLocalContract"
    inventory.add(theorem)
    relation = ("readBound names comparisonBytes = some requestedBound ∧ "
                "holdsBound x y z (machineResult x y z e) requestedBound" if is_bound else
                "readEquation names equationBytes = some outputExpr ∧ "
                "machineResult x y z e = value x y z outputExpr")
    final = ("rw [machineAgreement x y z inputExpr hs]\n  exact ⟨comparisonAgreement, outputBound x y z h⟩"
             if is_bound else "exact ⟨equationAgreement, (machineAgreement x y z inputExpr hs).trans hv⟩")
    return code + f"""
theorem {theorem} (x y z : Int) (given : textDomain x y z) :
    ∃ names steps e, nativeProgram = some (names, steps, e) ∧
      (∀ t ∈ steps, safe x y z t ∧ machineResult x y z t = value x y z t) ∧
      safe x y z e ∧ {relation} := by
  have h := (requirementAgreement x y z).mp given
  obtain ⟨hs, hv⟩ := checkedClaim x y z h
  refine ⟨paramBytes, initializers, inputExpr, nativeSelection,
    checkedSteps x y z initializers (stepsInRange x y z h), hs, ?_⟩
  {final}
#print axioms {theorem}
"""


def input_conditions(env, fixed, requires):
    xs = list(env.values())
    scope = []
    lean = []
    if fixed:
        for x in xs:
            scope.extend([x >= LO, x <= HI])
            lean.append(f"fits {x}")
    for text in requires:
        guard = ast.parse(text, mode="eval").body
        require(isinstance(guard, ast.Compare) and len(guard.ops) <= 4, "Use integer comparisons as input conditions.")
        sides = [encode(t, env, []) for t in [guard.left, *guard.comparators]]
        parts = []
        for (a, x), op, (b, y) in zip(sides, guard.ops, sides[1:]):
            ops = {ast.Lt: ("<", x < y), ast.LtE: ("≤", x <= y), ast.Eq: ("=", x == y),
                   ast.Gt: (">", x > y), ast.GtE: ("≥", x >= y), ast.NotEq: ("≠", x != y)}
            require(type(op) in ops, "Unsupported comparison.")
            token, term = ops[type(op)]
            scope.append(term)
            parts.append(f"value x0 x1 x2 {a} {token} value x0 x1 x2 {b}")
        lean.append(" ∧ ".join(parts))
    return scope, lean


def obligation(raw, lang, symbol, claim, requires):
    require(0 < len(raw) <= 65536 and lang in LANG.values(), "Source exceeds the supported size or language.")
    require(isinstance(claim, str) and isinstance(requires, list) and len(requires) <= 10
            and all(isinstance(r, str) and 0 < len(r) <= 250 and r.isascii() and r.isprintable()
                    and "#" not in r for r in requires), "Use up to ten explicit integer input conditions.")
    fixed = lang != "python"
    if fixed:
        names, node = native_source(raw, lang, symbol)
        other_names, other_node = native_reference(raw, lang, symbol)
        require(names == other_names and ast.dump(node) == ast.dump(other_node)
                and list(map(ast.dump, native_steps(node))) == list(map(ast.dump, native_steps(other_node))),
                "Native parser disagreement. Proof withheld.")
    else:
        names, node = affine_certificate.source_expression(raw, symbol)
    require(1 <= len(names) <= 3 and len(set(names)) == len(names), "Use one to three distinct inputs.")
    rhs = affine_certificate.claim_expression(claim)
    require(sum(1 for _ in ast.walk(node)) <= 100, "Source expression too large.")
    env = {name: z3.Int(f"x{i}") for i, name in enumerate(names)}
    xs = list(env.values())
    checks = []
    if fixed:
        for step in native_steps(node):
            encode(step, env, checks)
    src, actual = encode(node, env, checks)
    spec, expected = encode(rhs, env, [])
    scope, lean = input_conditions(env, fixed, requires)
    # Bind the constructors to a separately rendered expression and exact ordered guards.
    labels = {k: f"x{i}" for i, k in enumerate(names)}
    reference = kernel.expression(node, labels), kernel.expression(rhs, labels)
    guards = ([f"fits {x}" for x in xs] if fixed else []) + [
        kernel.condition(ast.parse(r, mode="eval").body, labels) for r in requires]
    return names, xs, src, spec, actual, expected, checks if fixed else [], scope, lean, reference, guards


def return_bytes(raw, lang, symbol):
    """Keep spelling and parentheses for comparison against the source reader."""
    if lang == "python":
        fn, = (n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name == symbol)
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        if len(body) != 1:
            return None  # Expanded locals have no single corresponding source expression.
        stmt = body[0]
        require(isinstance(stmt, ast.Return) and raw.isascii(), "Expected a direct ASCII return.")
        segment = ast.get_source_segment(raw.decode("ascii"), stmt)
        require(segment and segment.startswith("return"), "Missing exact return bytes.")
        value = segment[6:].encode("ascii").strip()
    else:
        if b"=" in raw:
            return None
        value = raw.rsplit(b"{", 1)[1].split(b"}", 1)[0].strip().removesuffix(b";").strip()
        if re.match(rb"return\b", value):
            value = value[6:].strip()
    require(0 < len(value) <= 256 and value in raw, "Expected a contiguous expression of at most 256 bytes.")
    return value


def declaration_bytes(raw, lang, symbol):
    """Native input is the whole file. Python selects the exact def prefix."""
    require(lang in LANG.values(), "Unsupported declaration dialect.")
    if lang == "python":
        fn, = (n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name == symbol)
        text = ast.get_source_segment(raw.decode("ascii"), fn)
        require(text and ")" in text, "Missing function header.")
        raw = text[:text.index(")") + 1].encode("ascii")
    require(len(raw) <= 1024, "Declaration exceeds the formal reader limit of 1024 bytes.")
    owner, _, name = symbol.rpartition(".")
    require(not owner or lang == "java", "Unexpected qualified name.")
    return lang, list(owner.encode("ascii")), list(name.encode("ascii")), list(raw)


def module(src, spec, coeff, conditions, point, fixed, reference, guards, spelling, names, declaration, raw, equation, requires):
    """All identifiers and proof commands are fixed. Only checked integer data varies."""
    require(len(coeff) == 4 and len(point) == 3 and all(
        type(v) is int and v.bit_length() <= 512 for v in coeff + point), "Invalid certificate integers.")
    form = "⟨" + ", ".join(map(str, coeff)) + "⟩"
    inputs = " ".join(f"({v} : Int)" for v in point)
    domain = " ∧ ".join(f"({term})" for term in conditions) or "True"
    exact = " ∧ ".join(f"({term})" for term in guards) or "True"
    data = Path(__file__).with_name("Affine.lean").read_text(encoding="utf8")
    text = data + f"""
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open AffineVC
def inputExpr : Expr := {src}
def outputExpr : Expr := {spec}
def candidate : Form := {form}
theorem sourceVC : lower inputExpr = candidate := by rfl
theorem claimVC : lower outputExpr = candidate := by rfl
def domain (x0 x1 x2 : Int) : Prop := {domain}
theorem sourceBinding (x0 x1 x2 : Int) : value x0 x1 x2 inputExpr = {reference[0]} := by rfl
theorem claimBinding (x0 x1 x2 : Int) : value x0 x1 x2 outputExpr = {reference[1]} := by rfl
theorem guardBinding (x0 x1 x2 : Int) : domain x0 x1 x2 ↔ ({exact}) := by rfl
theorem inhabited : ∃ x0 x1 x2, domain x0 x1 x2 := by
  refine ⟨{inputs.replace(') (', '), (')}, ?_⟩
  unfold domain
  simp [fits, value] <;> omega
"""
    if fixed:
        text += """
theorem checkedClaim (x0 x1 x2 : Int) (h : domain x0 x1 x2) :
    returns32 x0 x1 x2 inputExpr (value x0 x1 x2 outputExpr) := by
  apply checked32 inputExpr outputExpr candidate sourceVC claimVC
  simp [domain, inputExpr, safe, fits, value] at * <;> omega
"""
    else:
        text += """
theorem checkedClaim (x0 x1 x2 : Int) :
    value x0 x1 x2 inputExpr = value x0 x1 x2 outputExpr :=
  certificateSound inputExpr outputExpr candidate sourceVC claimVC x0 x1 x2
"""
    text += f"""
theorem boundContract (x0 x1 x2 : Int) (h : {exact}) :
    {reference[0]} = {reference[1]} := by
  exact (sourceBinding x0 x1 x2).symm.trans
    (({("(checkedClaim x0 x1 x2 ((guardBinding x0 x1 x2).mpr h)).2" if fixed else "checkedClaim x0 x1 x2")}).trans
      (claimBinding x0 x1 x2))
"""
    expected = {"sourceBinding", "claimBinding", "guardBinding", "boundContract", "AffineVC.translationCorrect", "AffineVC.certificateSound", "sourceVC",
                "claimVC", "inhabited", "checkedClaim"}
    text += Path(__file__).with_name("Syntax.lean").read_text(encoding="utf8")
    text += Path(__file__).with_name("ContractText.lean").read_text(encoding="utf8")
    text += f"""
def paramBytes : Words := {[list(name.encode("ascii")) for name in names]}
def requirementBytes : Words := {[list(r.encode("ascii")) for r in requires]}
def equationBytes : WordBytes := {list(equation.encode("ascii"))}
def textDomain (x0 x1 x2 : Int) : Prop :=
  textRequires {str(fixed).lower()} paramBytes requirementBytes x0 x1 x2
set_option maxRecDepth 4096 in
theorem requirementsParsed : (requirementBytes.mapM (readGuard paramBytes)).isSome = true := by rfl
set_option maxRecDepth 4096 in
theorem requirementAgreement (x0 x1 x2 : Int) :
    textDomain x0 x1 x2 ↔ domain x0 x1 x2 := by rfl
set_option maxRecDepth 4096 in
theorem equationAgreement : readEquation paramBytes equationBytes = some outputExpr := by rfl
theorem textInhabited : ∃ x0 x1 x2, textDomain x0 x1 x2 := by
  obtain ⟨a,b,c,h⟩ := inhabited
  exact ⟨a,b,c,(requirementAgreement a b c).mpr h⟩
theorem textClaim (x0 x1 x2 : Int) (h : textDomain x0 x1 x2) :
    readEquation paramBytes equationBytes = some outputExpr ∧
    {("returns32 x0 x1 x2 inputExpr (value x0 x1 x2 outputExpr)" if fixed else "value x0 x1 x2 inputExpr = value x0 x1 x2 outputExpr")} :=
  ⟨equationAgreement, checkedClaim x0 x1 x2{" ((requirementAgreement x0 x1 x2).mp h)" if fixed else ""}⟩
"""
    expected.update({"requirementsParsed", "requirementAgreement", "equationAgreement", "textInhabited", "textClaim"})
    if fixed and spelling is None:
        text += native_local_module(raw, declaration, names, expected)
    elif spelling is not None:
        text += Path(__file__).with_name("Bindings.lean").read_text(encoding="utf8")
        lang, owner, name_bytes, raw_bytes = declaration
        require(lang in LANG.values() and fixed == (lang != "python"), "Incorrect declaration dialect.")
        if fixed:
            # Keep the theorem tied to the file we hash, even if every extractor
            # agrees on the same incorrect declaration and return expression.
            require(raw_bytes == list(raw), "Native declaration differs from original source bytes.")
            raw_bytes = list(raw)
        text += f"""
def expressionBytes : WordBytes := {list(spelling)}
def declarationBytes : WordBytes := {raw_bytes}
def recoveredNames := declarationNames .{lang} {owner} {name_bytes} declarationBytes expressionBytes
set_option maxRecDepth 4096 in
theorem parameterAgreement : recoveredNames = some paramBytes := by rfl
theorem sourceAgreement : readArithmetic paramBytes expressionBytes = some inputExpr := by rfl
"""
        selection, selected = "", ""
        if lang == "python":
            require(len(raw) <= 4096, "Python module exceeds the 4096-byte formal source reader limit.")
            text += Path(__file__).with_name("PythonSource.lean").read_text(encoding="utf8")
            lines = [list(line) for line in raw.split(b"\n")]
            text += f"""
def moduleLines : Words := {lines}
def moduleBytes : WordBytes := {list(raw)}
def selectedReturn := selectPython {name_bytes} declarationBytes moduleLines
def matchesModule : Prop :=
  List.intercalate [10] moduleLines = moduleBytes ∧ selectedReturn = some expressionBytes
set_option maxRecDepth 4096 in
theorem pythonSelection : matchesModule := by
  constructor <;> rfl
"""
            expected.add("pythonSelection")
            selection, selected = "matchesModule ∧ ", "pythonSelection, "
        text += f"""theorem parsedContract (x0 x1 x2 : Int) (h : textDomain x0 x1 x2) :
    ∃ names e, {selection}recoveredNames = some names ∧ readArithmetic names expressionBytes = some e ∧
      readEquation names equationBytes = some outputExpr ∧
      {("returns32 x0 x1 x2 e (value x0 x1 x2 outputExpr)" if fixed else "value x0 x1 x2 e = value x0 x1 x2 outputExpr")} :=
  ⟨paramBytes, inputExpr, {selected}parameterAgreement, sourceAgreement, textClaim x0 x1 x2 h⟩
"""
        expected.update({"parameterAgreement", "sourceAgreement", "parsedContract"})
    else:
        require(not fixed and raw.isascii() and len(raw) <= 4096,
                "Local assignment proofs require an ASCII Python module up to 4096 bytes.")
        lang, owner, name_bytes, header = declaration
        require(lang == "python" and not owner, "Expected a Python function.")
        for reader in ("Bindings.lean", "PythonSource.lean", "PythonLocals.lean"):
            text += Path(__file__).with_name(reader).read_text(encoding="utf8")
        lines = [list(line) for line in raw.split(b"\n")]
        text += f"""
def moduleLines : Words := {lines}
def moduleBytes : WordBytes := {list(raw)}
def declarationBytes : WordBytes := {header}
def recoveredNames := declarationNames .python [] {name_bytes} declarationBytes []
def matchesModule : Prop := List.intercalate [10] moduleLines = moduleBytes
def readLocalBody (names : Words) := selectLocals {name_bytes} declarationBytes names moduleLines
set_option maxRecDepth 4096 in
theorem pythonSelection : matchesModule := by rfl
set_option maxRecDepth 4096 in
theorem parameterAgreement : recoveredNames = some paramBytes := by rfl
set_option maxRecDepth 4096 in
theorem sourceAgreement : readLocalBody paramBytes = some inputExpr := by rfl
theorem parsedContract (x0 x1 x2 : Int) (h : textDomain x0 x1 x2) :
    ∃ names e, matchesModule ∧ recoveredNames = some names ∧ readLocalBody names = some e ∧
      readEquation names equationBytes = some outputExpr ∧
      value x0 x1 x2 e = value x0 x1 x2 outputExpr :=
  ⟨paramBytes, inputExpr, pythonSelection, parameterAgreement, sourceAgreement, textClaim x0 x1 x2 h⟩
"""
        expected.update({"pythonSelection", "parameterAgreement", "sourceAgreement", "parsedContract"})
    if fixed:
        expected.add("AffineVC.checked32")
    return text + "".join("#print axioms " + n + "\n" for n in sorted(expected)), expected


def bound_claim(claim):
    """Recognize a one- or two-sided return comparison without evaluating it."""
    if not (isinstance(claim, str) and 0 < len(claim) <= 250 and claim.isascii()
            and claim.isprintable() and "#" not in claim and ("<" in claim or ">" in claim)):
        return None
    try:
        tree = ast.parse(claim, mode="eval").body
    except (SyntaxError, ValueError, RecursionError):
        return None
    if not (isinstance(tree, ast.Compare) and 1 <= len(tree.ops) <= 2
            and all(type(op) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE) for op in tree.ops)):
        return None
    sides = [tree.left, *tree.comparators]
    positions = [i for i, t in enumerate(sides) if isinstance(t, ast.Name) and t.id == "result"]
    if len(positions) != 1 or len(sides) == 3 and positions != [1]:
        return None
    return tree


def bound_terms(tree, names, xs, actual):
    """Produce a candidate predicate for Lean and a separate solver query."""
    env = dict(zip(names, xs))
    values, sides, ops, tests = [], [], [], []
    for node in [tree.left, *tree.comparators]:
        if isinstance(node, ast.Name) and node.id == "result":
            values.append(actual)
            sides.append(".result")
        else:
            encoded, term = encode(node, env, [])
            values.append(term)
            sides.append(f"(.input {encoded})")
    for a, op, b in zip(values, tree.ops, values[1:]):
        token, predicate = {ast.Lt: (".lt", a < b), ast.LtE: (".le", a <= b),
                            ast.Gt: (".gt", a > b), ast.GtE: (".ge", a >= b)}[type(op)]
        ops.append(token)
        tests.append(predicate)
    kind = ".single" if len(ops) == 1 else ".chain"
    return f"{kind} {sides[0]} {' '.join(ops)} {sides[-1]}", z3.And(*tests)


def bound_module(code, claim, encoded, fixed, *, local_body=False):
    """Bind the exact requested relation to the parsed source value."""
    reader = "readLocalBody paramBytes" if local_body else "readArithmetic paramBytes expressionBytes"
    selection = "" if fixed else "matchesModule ∧ "
    selected = "" if fixed else "pythonSelection, "
    safe = "returns32 x0 x1 x2 inputExpr (value x0 x1 x2 outputExpr) ∧ " if fixed else ""
    checked = "checkedClaim x0 x1 x2 h, " if fixed else ""
    code += Path(__file__).with_name("Bounds.lean").read_text(encoding="utf8")
    code += f"""
def comparisonBytes : WordBytes := {list(claim.encode('ascii'))}
def requestedBound : OutputBound := {encoded}
set_option maxRecDepth 4096 in
theorem comparisonAgreement : readBound paramBytes comparisonBytes = some requestedBound := by rfl
theorem outputBound (x0 x1 x2 : Int) (h : domain x0 x1 x2) :
    holdsBound x0 x1 x2 (value x0 x1 x2 inputExpr) requestedBound := by
  simp [domain, fits, requestedBound, holdsBound, limitRelation, limitValue, inputExpr, value] at *
  <;> omega
theorem parsedBound (x0 x1 x2 : Int) (given : textDomain x0 x1 x2) :
    {selection}recoveredNames = some paramBytes ∧
    {reader} = some inputExpr ∧
    readBound paramBytes comparisonBytes = some requestedBound ∧
    {safe}holdsBound x0 x1 x2 (value x0 x1 x2 inputExpr) requestedBound :=
  let h := (requirementAgreement x0 x1 x2).mp given
  ⟨{selected}parameterAgreement, sourceAgreement, comparisonAgreement, {checked}outputBound x0 x1 x2 h⟩
#print axioms comparisonAgreement
#print axioms outputBound
#print axioms parsedBound
"""
    return code


def machine_module(code, inventory, is_bound):
    """Prove that signed decoding of the parsed word expression meets the contract."""
    code += Path(__file__).with_name("Machine32.lean").read_text(encoding="utf8")
    required = {"AffineVC.wordCorrespondence", "AffineVC.safeFits", "AffineVC.machineAgreement",
                "machineContract"}
    code += """
theorem machineContract (x y z : Int) (h : textDomain x y z) :
    ∃ names e, recoveredNames = some names ∧ readArithmetic names expressionBytes = some e ∧
      readEquation names equationBytes = some outputExpr ∧ safe x y z e ∧
      machineResult x y z e = value x y z outputExpr := by
  obtain ⟨names, e, hn, he, hc, hs, hv⟩ := parsedContract x y z h
  exact ⟨names, e, hn, he, hc, hs, (machineAgreement x y z e hs).trans hv⟩
"""
    if is_bound:
        required.add("machineBound")
        code += """
theorem machineBound (x y z : Int) (h : textDomain x y z) :
    recoveredNames = some paramBytes ∧
    readArithmetic paramBytes expressionBytes = some inputExpr ∧
    readBound paramBytes comparisonBytes = some requestedBound ∧
    safe x y z inputExpr ∧ holdsBound x y z (machineResult x y z inputExpr) requestedBound := by
  obtain ⟨hn, he, hb, hs, hv⟩ := parsedBound x y z h
  rw [machineAgreement x y z inputExpr hs.1]
  exact ⟨hn, he, hb, hs.1, hv⟩
"""
    inventory.update(required)
    return code + "".join("#print axioms " + name + "\n" for name in sorted(required))


def native_module(code, inventory, lang, symbol, raw, is_bound):
    """Read the whole native function again in Lean, without a host-chosen body."""
    owner, _, name = symbol.rpartition(".")
    require(lang in ("c", "cpp", "java", "rust"), "Unsupported native dialect.")
    code += Path(__file__).with_name("NativeBody.lean").read_text(encoding="utf8")
    code += f"""
def nativeProgram := readNative .{lang} {list(owner.encode("ascii"))} {list(name.encode("ascii"))} {list(raw)}
set_option maxRecDepth 4096 in
theorem nativeSelection : nativeProgram = some (paramBytes, inputExpr) := by rfl
"""
    if is_bound:
        code += """
theorem nativeBound (x y z : Int) (h : textDomain x y z) :
    ∃ names e, nativeProgram = some (names, e) ∧
      readBound names comparisonBytes = some requestedBound ∧
      safe x y z e ∧ holdsBound x y z (machineResult x y z e) requestedBound := by
  obtain ⟨_, _, hb, hs, hv⟩ := machineBound x y z h
  exact ⟨paramBytes, inputExpr, nativeSelection, hb, hs, hv⟩
"""
    else:
        code += """
theorem nativeContract (x y z : Int) (h : textDomain x y z) :
    ∃ names e, nativeProgram = some (names, e) ∧
      readEquation names equationBytes = some outputExpr ∧
      safe x y z e ∧ machineResult x y z e = value x y z outputExpr := by
  obtain ⟨names, e, hn, he, hc, hs, hv⟩ := machineContract x y z h
  rw [parameterAgreement] at hn
  cases Option.some.inj hn
  rw [sourceAgreement] at he
  cases Option.some.inj he
  exact ⟨paramBytes, inputExpr, nativeSelection, hc, hs, hv⟩
"""
    required = {"nativeSelection", "nativeBound" if is_bound else "nativeContract"}
    inventory.update(required)
    return code + "".join("#print axioms " + name + "\n" for name in sorted(required))


@solver_session
def prove(raw, lang, symbol, claim, requires, replay=None, *, helper_rules=None):
    require(isinstance(requires, list), "Expected an ordered list of input rules.")
    requires = list(requires)
    from . import conditional, helper_call, loop, size_branch, two_guards
    from . import array_sum, native_fill, sequence
    from . import array_call
    if array_call.matches(raw, lang) and not array_call.is_helper(raw, symbol):
        return array_call.prove(raw, lang, symbol, claim, requires, replay,
                                [] if helper_rules is None else helper_rules)
    if native_fill.matches(raw, lang):
        require(not helper_rules, "Unexpected native fill helper requirements.")
        return native_fill.prove(raw, lang, symbol, claim, requires, replay)
    if array_sum.matches(raw, lang):
        require(not helper_rules, "Unexpected array helper rules.")
        return array_sum.prove(raw, lang, symbol, claim, requires, replay)
    if sequence.matches(raw, lang):
        require(not helper_rules, "Unexpected sequence helper rules.")
        return sequence.prove(raw, symbol, claim, requires, replay)
    if size_branch.matches(raw, lang):
        require(not helper_rules, "Unexpected size helper requirements.")
        return size_branch.prove(raw, symbol, claim, requires, replay)
    if loop.matches(raw, lang):
        require(not helper_rules, "Unexpected loop helper requirements.")
        return loop.prove(raw, lang, symbol, claim, requires, replay)
    if helper_call.matches(raw, lang, symbol):
        return helper_call.prove(raw, lang, symbol, claim, requires,
                                 [] if helper_rules is None else helper_rules, replay)
    require(not helper_rules, "Unexpected helper requirements.")
    if two_guards.matches(raw, lang):
        return two_guards.prove(raw, lang, symbol, claim, requires, replay)
    if conditional.matches(raw, lang):
        return conditional.prove(raw, lang, symbol, claim, requires, replay)
    bound = bound_claim(claim)
    equation = claim
    if bound is not None:
        require(0 < len(raw) <= 65536 and lang in LANG.values(), "Unsupported bound source.")
        _, node = (affine_certificate.source_expression(raw, symbol) if lang == "python"
                   else native_source(raw, lang, symbol))
        equation = "result == " + ast.unparse(node)
    names, xs, src, spec, actual, expected, checks, scope, lean, reference, guards = obligation(raw, lang, symbol, equation, requires.copy())
    fmt = BOUND_FORMAT if bound is not None else FORMAT
    prop, mismatch = actual == expected, "The output differs from the requested equality."
    if bound is not None:
        encoded, prop = bound_terms(bound, names, xs, actual)
        mismatch = "The output violates the requested bound."
    if replay is not None:
        require(isinstance(replay, dict) and replay.get("status") == "kernel_checked"
                and replay.get("sha256") == digest(raw) and replay.get("language") == lang
                and replay.get("claim") == claim and replay.get("symbol") == symbol
                and replay.get("requires") == requires, "Certificate source, claim or domain mismatch.")
        supplied = replay.get("proof")
        require(isinstance(supplied, dict) and supplied.get("format") == fmt
                and supplied.get("parameters") == names, "Certificate format or parameter mismatch.")
        point, coeff = supplied.get("feasible_input"), supplied.get("coefficients")
        require(type(point) is list and type(coeff) is list, "Missing certificate data.")
    else:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Input requirements are inconsistent or feasibility is unknown.")
        def inputs():
            m = solver.model()
            return [m.eval(x, model_completion=True).as_long() for x in xs]
        point = inputs() + [0] * (3-len(xs))
        for test, reason in [(z3.And(*checks), "An intermediate result exceeds signed 32-bit range."),
                             (prop, mismatch)]:
            verdict = solver.check(z3.Not(test))
            if verdict == z3.sat:
                return dict(status="proof_withheld", reason=reason, model_witness=dict(zip(names, inputs())),
                            evidence="Z3 model only", end_to_end="not established")
            require(verdict == z3.unsat, "Solver inconclusive. Proof withheld.")
        coeff = solve_coefficients((actual, expected), xs)
    spelling = return_bytes(raw, lang, symbol)
    if spelling is None and lang != "python":
        require(b"=" in raw and native_steps(native_source(raw, lang, symbol)[1]),
                "Native proofs require a source-bound return expression.")
    elif spelling is None:
        # The local reader requires a real assignment before the return.
        fn, = (n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name == symbol)
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        require(len(body) > 1 and isinstance(body[-1], ast.Return),
                "Direct Python proofs require a source-bound return expression.")
    declaration = declaration_bytes(raw, lang, symbol)
    owner, _, requested = symbol.rpartition(".")
    require(declaration[:3] == (lang, list(owner.encode("ascii")), list(requested.encode("ascii"))),
            "Declaration does not match the requested language and function.")
    code, inventory = module(src, spec, coeff, lean, point, lang != "python", reference, guards,
                             spelling, names, declaration, raw, equation, requires)
    if bound is not None:
        code = bound_module(code, claim, encoded, lang != "python", local_body=spelling is None)
        inventory.update({"comparisonAgreement", "outputBound", "parsedBound"})
    model_code = code
    machine = {}
    local_native = lang != "python" and spelling is None
    if local_native:
        code = local_machine(code, inventory, bound is not None)
        machine = dict(machine_theorem="nativeLocalBound" if bound is not None else "nativeLocalContract",
                       machine_semantics="Signed 32-bit operations with all initializers and return in range")
    elif lang != "python":
        code = machine_module(model_code, inventory, bound is not None)
        word_code = code
        code = native_module(word_code, inventory, lang, symbol, raw, bound is not None)
        machine = dict(machine_theorem="machineBound" if bound is not None else "machineContract",
                       machine_semantics="Signed decoding of 32-bit bit-vector operations, with all intermediates in range")
    if replay is not None:
        # Legacy modules are accepted only on exact reconstruction. Always
        # check the stronger current theorem, even for a legacy replay.
        has_machine = "machine_theorem" in supplied or "machine_semantics" in supplied
        require(lang != "python" or not has_machine, "Machine model mismatch.")
        require(not local_native or has_machine, "Missing local machine proof.")
        previous = lang != "python" and not has_machine
        expected_code = model_code if previous else code
        if machine and not local_native and has_machine and supplied.get("theorem_sha256") == digest(word_code.encode()):
            expected_code = word_code
        require(supplied.get("theorem_sha256") == digest(expected_code.encode())
                and supplied.get("theorem", expected_code) == expected_code,
                "Certificate module differs from reconstruction.")
        if machine and not previous:
            require(all(supplied.get(k) == v for k, v in machine.items()), "Machine model mismatch.")
    # Never run theorem text from a report. Recreate it with the installed translator.
    axioms = kernel.check_lean_module(code, inventory)
    return dict(status="kernel_checked", end_to_end="not established", language=lang,
                sha256=digest(raw), symbol=symbol, claim=claim, requires=requires,
                scope="Exact Python integers" if lang == "python" else "Signed 32-bit inputs and no intermediate overflow",
                proof=dict(prover="Lean 4", format=fmt, theorem=code, **machine,
                           theorem_sha256=digest(code.encode()), direct_return=spelling is not None,
                           **({"source_equation": equation, "bound_theorem": "parsedBound"} if bound is not None else {}),
                           axioms=axioms, parameters=names, coefficients=coeff, feasible_input=point,
                           certificate="Z3 common affine form, three coefficients followed by the offset",
                           translation="Lean proved lower preserves value for every AffineVC expression",
                           contract_check="Lean parsed the equation and ordered input comparisons and checked domain equivalence",
                           source_check=("Lean parsed the complete native source and checked every initializer and the return"
                                         if local_native else "Lean checked ordered local assignments and the return against the complete Python module bytes" if spelling is None else
                                         "Lean matched the requested Python definition and return to the complete module bytes"
                                         if lang == "python" else
                                         "Lean parsed the complete native function directly from source bytes and checked its signed machine result"),
                           parameter_check="Lean recovered ordered parameter names from declaration bytes",
                           trusted_boundary="Source parsing and extraction, correspondence to the formal expression language, "
                           "integer types, fixed bindings, compiler and runtime, Lean kernel and standard library"))


@solver_session
def infer(raw, lang, symbol, requires=None):
    from . import conditional, loop, size_branch, two_guards
    from . import array_sum, native_fill, sequence
    from . import array_call
    if array_call.matches(raw, lang) and not array_call.is_helper(raw, symbol):
        from . import array_chain
        if array_chain.matches(raw):
            scopes, index = array_chain.resolve(raw, lang, symbol)
            return scopes[index][-1]
        return array_call.split(raw, lang, symbol)[0][-1]
    if native_fill.matches(raw, lang):
        return native_fill.prepare(raw, lang, symbol, None, [] if requires is None else requires)[-1]
    if array_sum.matches(raw, lang):
        return array_sum.prepare(raw, lang, symbol, None, [] if requires is None else requires)[2]
    if sequence.matches(raw, lang):
        from . import fill
        if fill.matches(raw):
            return fill.prepare(raw, symbol, None, [] if requires is None else requires)[-1]
        return sequence.inspect_loop(raw, symbol)[3]
    if size_branch.matches(raw, lang):
        return size_branch.infer(raw, symbol)
    if loop.matches(raw, lang):
        return loop.infer(raw, lang, symbol, [] if requires is None else requires)
    if two_guards.matches(raw, lang):
        return two_guards.parse(raw, lang, symbol)[1]
    if conditional.matches(raw, lang):
        return conditional.infer(raw, lang, symbol, [] if requires is None else requires)
    from . import helper_call
    if helper_call.matches(raw, lang, symbol):
        names, node = helper_call.expanded(raw, lang, symbol)
    elif lang == "python":
        names, node = affine_certificate.source_expression(raw, symbol)
    else:
        names, node = native_source(raw, lang, symbol)
    env = {name: z3.Int(f"x{i}") for i, name in enumerate(names)}
    _, term = encode(node, env, [])
    coeff = solve_coefficients([term], list(env.values()))
    pieces = []
    for name, k in list(zip(names, coeff)) + [(None, coeff[-1])]:
        if not k:
            continue
        mag = str(abs(k)) if name is None else name if abs(k) == 1 else f"{name} * {abs(k)}"
        pieces.append(((" - " if k < 0 else " + ") if pieces else ("-" if k < 0 else "")) + mag)
    return "result == " + ("".join(pieces) or "0")


def infer_bound(raw, lang, symbol, equation, requires):
    """Suggest a range. Only a subsequent source proof can certify it."""
    from . import conditional, helper_call, loop, size_branch, two_guards
    from . import array_sum, native_fill, sequence
    if native_fill.matches(raw, lang) or array_sum.matches(raw, lang):
        return None
    if sequence.matches(raw, lang):
        return None
    if size_branch.matches(raw, lang) or two_guards.matches(raw, lang):
        return None
    if loop.matches(raw, lang):
        names, xs, scope, _, _, body, _, _, actual = loop.prepare(raw, lang, symbol, equation, requires)
        if not isinstance(body, str):
            return None
    elif helper_call.matches(raw, lang, symbol):
        _, _, names, *_, xs, scope, actual = helper_call.prepare(raw, lang, symbol, equation, requires, [])
    elif conditional.matches(raw, lang):
        if bound_claim(equation) is not None:
            return None
        names, xs, scope, *_, actual = conditional.prepare(raw, lang, symbol, equation, requires)
    else:
        names, xs, _, _, actual, _, _, scope, *_ = obligation(raw, lang, symbol, equation, requires)
    return suggest_range(lang, names, xs, actual, scope)


def suggest_range(lang, names, xs, actual, scope):
    solver = z3.Solver()
    solver.set(timeout=350)
    solver.add(*scope)
    limits = []
    for lower in (True, False):
        optimizer = z3.Optimize()
        optimizer.set(timeout=500)
        optimizer.add(*scope)
        objective = optimizer.minimize(actual) if lower else optimizer.maximize(actual)
        value = objective.value() if optimizer.check() == z3.sat else None
        endpoint = None
        if z3.is_int_value(value):
            n = value.as_long()
            if n.bit_length() <= 192 and (lang == "python" or n != (LO if lower else HI)):
                endpoint = str(n)
        if endpoint is None:
            for name, x in zip(names, xs):
                violation = actual < x if lower else actual > x
                if solver.check(violation) == z3.unsat and solver.check(actual != x) == z3.sat:
                    endpoint = name
                    break
        limits.append(endpoint)
    lo, hi = limits
    if lo == hi:
        return None
    return " <= ".join(v for v in (lo, "result", hi) if v is not None)


def retained_check(db, name, symbol, saved, requires, expected_record):
    """Use the original obligations after an edit, without changing the ledger."""
    from . import contracts
    keys = [key for key in saved["units"] if key == symbol or key.rsplit(".", 1)[-1] == symbol]
    require(len(keys) <= 1, "Ambiguous stored function. Supply a qualified name.")
    if not keys:
        return None
    key = keys[0]
    unit = saved["units"][key]
    outputs = [c for c in unit["clauses"] if c["kind"] == "ensures"]
    if not any("confirm intent" not in c["origin"] for c in outputs):
        return None
    rules = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
    require(requires is None or requires == rules,
            "Input conditions differ from the stored contract. Omit them to use its original scope.")
    if len(outputs) == 1:
        answer = contracts.source_proof(db, name, key, outputs[0]["text"], rules, standalone_check=True,
                                        expected_record=expected_record)
    else:
        answer = contracts.certify_file(db, name, selected=key, expected_record=expected_record)
    answer.update(claim_source="stored", symbol=key)
    return answer


def replay_fields(pairs):
    """Reject ambiguous JSON at any depth before selecting a certificate."""
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate key in replay certificate.")
        result[key] = value
    return result


@solver_session
def check(db, path, symbol, claim=None, requires=None, replay_path=None, *, expected_record=None):
    """A fresh, read-only proof request. Never mark a stored or inferred intention confirmed."""
    from . import contracts, examples
    result = dict(status="proof_withheld", end_to_end="not established", review_intent=claim is None)
    checking_source = False
    try:
        name = db.relative(path)
        lang = LANG.get(Path(name).suffix)
        require(lang, "Use Python, Rust, Java, C or C++.")
        file = db.root / name
        with file.open("rb") as stream:
            raw = stream.read(65537)
        require(len(raw) <= 65536, "Source too large for standalone checking.")
        if expected_record is None and claim is None and replay_path is None:
            expected_record = contracts.record_digest(db, name)
        saved = contracts.load(db, name, expected_record=expected_record)
        if saved:
            require(saved["sha256"] == digest(raw), "Source changed. Refresh your stored contract first.")
            examples.ensure_current(db, saved)
            for key, unit in saved["units"].items():
                if key == symbol or key.rsplit(".", 1)[-1] == symbol:
                    require(not unit.get("example_conflict") and not unit.get("translation_issue")
                            and not unit.get("waived"), "Resolve the stored conflict or waiver before checking.")
            if claim is None and replay_path is None:
                retained = retained_check(db, name, symbol, saved, requires, expected_record)
                if retained is not None:
                    examples.ensure_current(db, saved)
                    require(contracts.load(db, name, expected_record=expected_record) == saved and file.read_bytes() == raw,
                            "Source or stored requirements changed during verification. Retry.")
                    return retained
        requires = [] if requires is None else requires
        replay = None
        if replay_path is not None:
            require(claim is not None, "Supply the expected claim independently for replay.")
            report_file = db.root / db.relative(replay_path)
            require(report_file.is_file(), "Expected a local JSON certificate.")
            with report_file.open("rb") as stream:
                blob = stream.read(256001)
            require(len(blob) <= 256000, "Oversized certificate.")
            replay = json.loads(blob, object_pairs_hook=replay_fields)
            require(isinstance(replay, dict), "Expected a certificate object.")
            require(not any(key in replay for key in ("class_file", "class_sha256", "object_file", "object_sha256")),
                    "Compiled replay requires the original --class-file or --object-file alongside --replay.")
            if replay.get("claim") != claim and bound_claim(claim) is not None:
                nested = replay.get("inferred_bound")
                if isinstance(nested, dict) and nested.get("claim") == claim:
                    replay = nested
        checking_source = replay_path is None
        inferred_claim = claim is None
        if claim is None:
            claim = infer(raw, lang, symbol, requires)
        result.update(path=name, symbol=symbol, claim=claim, requires=requires, sha256=digest(raw))
        from . import array_call, helper_call, negative_replay, size_branch
        if replay is not None and ("range_proof" in replay or replay.get("category") == "missing_array_range"):
            from . import array_inference
            report = array_inference.reconstruct(raw, lang, symbol, claim, requires, replay)
        elif replay is not None and negative_replay.negative(replay):
            report = negative_replay.reconstruct(raw, lang, symbol, claim, requires, replay, saved=saved)
        elif array_call.matches(raw, lang):
            from . import caller_witness
            helper_rules = ([] if array_call.is_helper(raw, symbol) else
                            array_call.requirements(raw, lang, symbol, saved))
            report = None
            if replay is None and helper_rules:
                report = caller_witness.report(raw, lang, symbol, claim, requires, helper_rules)
            if report is None:
                report = prove(raw, lang, symbol, claim, requires, replay, helper_rules=helper_rules)
        elif not size_branch.matches(raw, lang) and helper_call.matches(raw, lang, symbol):
            helper_rules = helper_call.requirements(raw, lang, symbol, saved)
            report = prove(raw, lang, symbol, claim, requires, replay, helper_rules=helper_rules)
        else:
            report = prove(raw, lang, symbol, claim, requires, replay)
        checking_source = False
        if lang == "python" and report["status"] == "kernel_checked" and "bytecode_proof" not in report:
            equation = report["proof"].get("source_equation", claim)
            report["bytecode_proof"] = kernel.check(raw, symbol, equation, requires, {"format": affine_certificate.FORMAT})
            if equation != claim:
                report["bytecode_claim"] = equation
        if result["review_intent"] and report["status"] == "kernel_checked":
            try:
                candidate = infer_bound(raw, lang, symbol, claim, requires)
            except (ValueError, z3.Z3Exception):
                candidate = None
            if candidate:
                related = check(db, name, symbol, candidate, requires)
                require(related.get("sha256") == digest(raw), "Source changed during range checking. Retry.")
                related["review_intent"] = True
                report["inferred_bound"] = related
        if saved:
            examples.ensure_current(db, saved)
        require(contracts.load(db, name, expected_record=expected_record) == saved and file.read_bytes() == raw, "Source or contract changed. Retry.")
        if replay is not None:
            require(db.root / db.relative(replay_path) == report_file and report_file.is_file(),
                    "Certificate moved during replay. Retry.")
            with report_file.open("rb") as stream:
                require(stream.read(256001) == blob, "Certificate changed during replay. Retry.")
            if report.get("category") == "missing_array_range":
                require(report["range_proof"]["status"] == "kernel_checked", "Missing range proof.")
                report["replay"] = ("Lean rechecked the widest safe input range and the conditional update. "
                                    "The original claim remains open.")
            elif report.get("counterexample_check") == "kernel_checked":
                report["replay"] = ("Lean rechecked the reconstructed source counterexample under the supplied "
                                    "contract. The positive contract remains unproved.")
            else:
                require(report.get("status") == "kernel_checked", "No checked certificate was reconstructed.")
                report["replay"] = "Rebuilt from current source and independently supplied contract. Lean checked the reconstructed certificate."
            result["review_intent"] = True
        result.update(report)
        if inferred_claim:
            # The claim was read off the implementation, so a checked theorem only
            # restates the code. It says nothing about what the code should do.
            result["claim_origin"] = "inferred from the implementation"
            result["intent"] = ("unconfirmed. This result restates the code and cannot show it is correct. "
                                "Supply the intended claim to check the code against it.")
    except (ValueError, TypeError, OSError, KeyError, AttributeError, IndexError, ImportError,
            SyntaxError, OverflowError, RecursionError, z3.Z3Exception) as exc:
        result["reason"] = str(exc)[:240] or "Unsupported expression. Proof withheld."
        if isinstance(exc, UnsupportedBinding):
            result.update(category="unsupported_binding",
                          next_step="Check the declaration with the project compiler and review the selected names.")
            return result
        if checking_source:
            from . import array_sum, fill, loop, native_fill
            if isinstance(exc, native_fill.EmptyArrayRange):
                result.update(category="inconsistent_array_range",
                              next_step="Review the conflicting input clauses. No proof was issued.")
                return result
            if isinstance(exc, fill.EmptyDivisor):
                result.update(category="inconsistent_divisor", next_step="Review the conflicting divisor "
                              "conditions with callers. No positive proof was issued.")
                return result
            if isinstance(exc, (native_fill.UnsafeElementRange, fill.MissingDivisor)):
                try:
                    if isinstance(exc, fill.MissingDivisor):
                        detail = fill.zero_report(raw, symbol, claim, requires)
                    else:
                        detail = native_fill.overflow_report(raw, lang, symbol, claim, requires, exc)
                    if saved:
                        examples.ensure_current(db, saved)
                    require(contracts.load(db, name, expected_record=expected_record) == saved and file.read_bytes() == raw,
                            "Source or contract changed during arithmetic checking. Retry.")
                except (ValueError, OSError, TypeError, KeyError, RecursionError, OverflowError) as changed:
                    result["reason"] = str(changed)[:240]
                    return result
                result.update(detail)
                return result
            if lang == "python" and fill.matches(raw):
                try:
                    *_, domain, equation = fill.inspect_fill(raw, symbol)
                except (ValueError, TypeError, OSError, SyntaxError, ImportError, RecursionError, OverflowError):
                    pass
                else:
                    if claim is not None and claim != equation:
                        result.update(category="unsupported_array_claim")
                    elif requires != domain:
                        # A failed checker or stale replay need not mean the caller's
                        # stronger divisor precondition is wrong.
                        try:
                            fill.prepare(raw, symbol, claim, requires)
                        except (ValueError, TypeError, IndexError, KeyError):
                            pass
                        else:
                            return result
                        result.update(category="array_input_scope", proposed_requires=domain,
                                      next_step="Check these list and arithmetic requirements against callers. "
                                                "Keep any wider input domain open.")
                    return result
            from . import array_call
            if array_call.matches(raw, lang) and not array_call.is_helper(raw, symbol):
                result.update(category="array_call_unchecked",
                              next_step="Check the direct call, ordered arguments and helper conditions, including empty slices.")
                return result
            if native_fill.matches(raw, lang):
                try:
                    parsed = native_fill.inspect_fill(raw, lang, symbol)
                except (ValueError, TypeError, ImportError, OSError, RecursionError, OverflowError):
                    result.update(category="unsupported_fill", next_step="Check the bounds, write target and update.")
                else:
                    domain, equation = parsed[-2:]
                    try:
                        native_fill.element_bounds(parsed, requires)
                    except (ValueError, TypeError, IndexError, KeyError):
                        result.update(category="array_input_scope", proposed_requires=domain,
                                      next_step="Compare the write permissions and bounds with callers before specifying.")
                        if claim is None or claim == equation:
                            from . import array_inference
                            try:
                                proposal = array_inference.proposal(parsed, requires)
                            except (ValueError, TypeError, IndexError, KeyError):
                                return result
                            try:
                                detail = array_inference.report(raw, lang, symbol, parsed, requires, proposal)
                                if saved:
                                    examples.ensure_current(db, saved)
                                require(contracts.load(db, name, expected_record=expected_record) == saved and file.read_bytes() == raw,
                                        "Source or contract changed during range inference. Retry.")
                            except (ValueError, TypeError, OSError, RecursionError, OverflowError) as failed:
                                result.update(reason=str(failed)[:240], next_step="Retry range inference "
                                              "with the checker available and the same input rules.")
                                return result
                            result.update(detail, path=name)
                    else:
                        if claim is not None and claim != equation:
                            result.update(category="unsupported_array_claim")
                return result
            if array_sum.matches(raw, lang):
                try:
                    _, _, domain, equation, _ = array_sum.recognize(raw, lang, symbol)
                except (ValueError, TypeError, ImportError, OSError, RecursionError, OverflowError):
                    pass
                else:
                    if requires != domain and not (lang == "java" and requires == [domain[0].replace(" != null", " is not null")]):
                        result.update(category="array_input_scope", proposed_requires=domain,
                                      next_step="Review every condition against actual callers. Keep wider requirements open.")
                    elif claim is not None and claim != equation:
                        result.update(category="unsupported_array_claim")
                    return result
            try:
                detail = loop.unsupported_reason(raw, lang, symbol)
            except (ValueError, TypeError, OSError, SyntaxError, RecursionError, ImportError, OverflowError):
                detail = None
            if detail:
                result.update(category="unsupported_loop", checker_detail=result["reason"],
                              reason=detail + ". This loop is outside the proof rule. Correctness remains unknown.",
                              next_step="Keep the claim open. Review the loop and test boundary cases separately.")
    return result
