"""One direct call in a two-function file. Never execute project code."""
import ast
import copy
import importlib
from pathlib import Path
import re

import z3

from . import affine_certificate, kernel, verified as v
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-direct-call-v1"


def matches(raw, lang, symbol):
    from . import conditional
    raw = conditional.routing_bytes(raw, lang)
    if not 0 < len(raw) <= 4096 or not raw.isascii():
        return False
    if lang == "python":
        tree = ast.parse(raw)
        return (len(tree.body) == 2 and all(isinstance(f, ast.FunctionDef) for f in tree.body)
                and tree.body[1].name == symbol and len(tree.body[1].body) == 1
                and isinstance(tree.body[1].body[0], ast.Return)
                and isinstance(tree.body[1].body[0].value, ast.Call))
    return lang in ("c", "cpp", "java", "rust") and len(re.findall(
        rb"\b(?:int|fn)\s+[a-zA-Z_]\w*\s*\(", raw)) == 2


def caller_for(raw, lang, symbol):
    """Return the paired caller when the selected unit is the native helper."""
    if lang == "python" or not matches(raw, lang, symbol):
        return None
    owner, dot, name = symbol.rpartition(".")
    first, second = native_pair(raw, lang, owner)
    return owner + dot + second[0] if first[0] == name else None


def definition(fn):
    args = fn.args
    require(not fn.decorator_list and not args.defaults and not args.posonlyargs and not args.kwonlyargs
            and not args.vararg and not args.kwarg and len(fn.body) == 1 and isinstance(fn.body[0], ast.Return)
            and all(isinstance(a.annotation, ast.Name) and a.annotation.id == "int" for a in args.args),
            "Use typed positional parameters and one return per function.")
    return fn.name, [a.arg for a in args.args], fn.body[0].value


def native_pair(raw, lang, owner):
    from tree_sitter import Language, Parser
    root = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(raw).root_node
    text = raw.decode("ascii").strip()
    require(not root.has_error and not re.search(r"\+\+|--|[^A-Za-z0-9_ \t\r\n{}():,;*+>\-]", text),
            "Unsupported syntax in direct call.")
    ident = r"[A-Za-z_][A-Za-z_0-9]*"
    if lang == "java":
        cls = re.fullmatch(rf"(?:public\s+)?(?:final\s+)?class\s+({ident})\s*\{{(.*)\}}", text, re.S)
        require(cls and (not owner or cls[1] == owner), "Wrong Java class.")
        text = cls[2].strip()
    else:
        require(not owner, "Expected unqualified name.")
    if lang == "rust":
        pattern = rf"(?:pub\s+)?fn\s+({ident})\s*\(([^()]*)\)\s*->\s*i32\s*\{{([^{{}}]+)\}}"
    else:
        prefix = r"(?:(?:public|private|protected)\s+)?static\s+" if lang == "java" else r"(?:static\s+)?"
        pattern = prefix + rf"int\s+({ident})\s*\(([^()]*)\)\s*\{{\s*return\b([^;{{}}]+);\s*\}}"
    pair = []
    for _ in range(2):
        match = re.match(pattern, text)
        require(match, "Use exactly two direct integer returns.")
        ids = []
        for field in match[2].split(","):
            arg = re.fullmatch(rf"({ident})\s*:\s*i32" if lang == "rust" else rf"int\s+({ident})", field.strip())
            require(arg and not (lang == "rust" and arg[1] == "_"), "Expected named integer inputs.")
            ids.append(arg[1])
        expr = ast.parse("(" + match[3] + ")", mode="eval").body
        pair.append((match[1], ids, expr))
        text = text[match.end():].strip()
    require(not text, "Unexpected tokens after caller.")
    return pair


def parse(raw, lang, symbol):
    require(matches(raw, lang, symbol), "Expected a direct local helper call.")
    owner, _, name = symbol.rpartition(".")
    pair = ([definition(fn) for fn in ast.parse(raw).body] if lang == "python"
            else native_pair(raw, lang, owner))
    (helper, params, body), (caller, names, call) = pair
    require(caller == name and helper != caller and helper not in names and isinstance(call, ast.Call)
            and isinstance(call.func, ast.Name) and call.func.id == helper and not call.keywords
            and len(call.args) == len(params), "Expected an unshadowed helper with its exact argument list.")
    for ids in (params, names):
        require(1 <= len(ids) <= 3 and len(set(ids)) == len(ids) and "result" not in ids,
                "Use one to three distinct integer parameters.")
    for node in [body, *call.args]:
        require(isinstance(node, ast.expr) and sum(1 for _ in ast.walk(node)) <= 100,
                "Expected a short arithmetic expression.")
        if lang != "python":
            require(all(type(n.value) is int and 0 <= n.value <= v.HI for n in ast.walk(node)
                        if isinstance(n, ast.Constant)), "Unsupported native integer literal.")
    return helper, params, body, names, call.args


def requirements(raw, lang, symbol, saved):
    if not saved or not matches(raw, lang, symbol):
        return []
    if caller_for(raw, lang, symbol):
        return []
    helper = parse(raw, lang, symbol)[0]
    units = [u for k, u in saved["units"].items() if k.rsplit(".", 1)[-1] == helper]
    require(len(units) == 1, "Missing or ambiguous helper contract. Refresh the file.")
    unit = units[0]
    from . import contracts
    require(not (unit.get("example_conflict") or unit.get("waived") or unit.get("translation_issue")
                 or contracts.scope_changes(unit)), "Resolve the helper contract conflict first.")
    return [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]


def expanded(raw, lang, symbol):
    caller = caller_for(raw, lang, symbol)
    _, params, body, names, args = parse(raw, lang, caller or symbol)
    if caller:
        return params, body
    bindings = dict(zip(params, args, strict=True))
    class Substitute(ast.NodeTransformer):
        def visit_Name(self, node):
            require(node.id in bindings, "Unbound helper variable.")
            return bindings[node.id]
    node = Substitute().visit(copy.deepcopy(body))
    require(sum(1 for _ in ast.walk(node)) <= 120, "Expanded helper is too large for inference.")
    return names, node


@solver_session
def prepare(raw, lang, symbol, claim, rules, helper_rules):
    caller = caller_for(raw, lang, symbol)
    helper, params, body, names, args = parse(raw, lang, caller or symbol)
    require(type(rules) is list and type(helper_rules) is list and max(len(rules), len(helper_rules)) <= 10
            and all(type(s) is str and 0 < len(s) <= 250 and s.isascii() and s.isprintable()
                    and "#" not in s for s in [claim, *rules, *helper_rules]), "Unsupported call contract.")
    fixed = lang != "python"
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    xs = list(env.values())
    checks = []
    encoded = [v.encode(expr, env, checks) for expr in args]
    terms = [t for _, t in encoded]
    actuals = [e for e, _ in encoded] + [".lit 0"] * (3-len(args))
    body_checks = []
    tree, actual = v.encode(body, dict(zip(params, terms)), body_checks)
    prog = "⟨" + ", ".join([*actuals, tree]) + "⟩"
    if caller:
        require(not helper_rules, "A helper definition uses only its own input rules.")
        names = params
        env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
        xs = list(env.values())
        body_checks = []
        _, actual = v.encode(body, env, body_checks)
    scope, lean = v.input_conditions(env, fixed, rules)
    tests, helper_lean = [], []
    if not caller:
        formals = {p: z3.Int(f"x{i}") for i, p in enumerate(params)}
        admit, helper_lean = v.input_conditions(formals, fixed, helper_rules)
        compatible = z3.substitute(z3.And(*admit), *zip(formals.values(), terms))
        if fixed:
            tests.append((z3.And(*checks), "A call argument exceeds signed 32-bit range."))
        tests.append((compatible, "The caller does not establish the helper's input requirements."))
    bound = v.bound_claim(claim)
    if bound is None:
        spec, expected = v.encode(affine_certificate.claim_expression(claim), env, [])
        prop = actual == expected
        post = f"fun r => r = value x0 x1 x2 {spec}"
    else:
        spec, prop = v.bound_terms(bound, names, xs, actual)
        post = f"fun r => holdsBound x0 x1 x2 r ({spec})"
    if fixed:
        tests.append((z3.And(*body_checks), "An intermediate in the helper exceeds signed 32-bit range."))
    tests.append((prop, "The helper result violates the requested claim."))
    return helper, params, names, prog, lean, helper_lean, post, tests, xs, scope, actual


def domain(parts):
    formula = " ∧ ".join(f"({s})" for s in parts) or "True"
    names = " ".join(n if n in formula else "_" + n for n in ("x0", "x1", "x2"))
    return f"({names} : Int) : Prop := {formula}"


def module(raw, lang, symbol, claim, rules, helper_rules, point, prepared):
    helper, params, names, prog, lean, helper_lean, post = prepared[:7]
    root = Path(__file__).parent
    prelude = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in
                        ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "HelperCall"))
    owner, _, name = symbol.rpartition(".")
    fixed = "false" if lang == "python" else "true"
    values = " ".join(f"({n} : Int)" for n in point)
    inventory = {"AffineVC.callSound", "callerAgreement", "helperAgreement", "postAgreement", "checkedCall"}
    code = prelude + f"""
open AffineVC
def ids : Words := {[list(s.encode()) for s in names]}
def params : Words := {[list(s.encode()) for s in params]}
def rules : Words := {[list(s.encode()) for s in rules]}
def helperRules : Words := {[list(s.encode()) for s in helper_rules]}
def claimText : WordBytes := {list(claim.encode())}
def program : DirectCall := {prog}
def inputs {domain(lean)}
def accepts {domain(helper_lean)}
theorem callerAgreement : textRequires {fixed} ids rules = inputs := by rfl
theorem helperAgreement : textRequires {fixed} params helperRules = accepts := by rfl
theorem postAgreement (x0 x1 x2 : Int) :
    branchPost ids claimText x0 x1 x2 = ({post}) := by rfl
set_option maxRecDepth 2048 in
set_option linter.unusedSimpArgs false in
theorem checkedCall : callContract .{lang} {list(owner.encode())} {list(name.encode())}
    {list(helper.encode())} {list(raw)} claimText rules helperRules := by
  refine ⟨ids,params,program,rfl,?_,?_⟩
  · have h : inputs {values} := by
      unfold inputs
      {"simp only [fits, value] <;> decide" if lean else "trivial"}
    exact ⟨{point[0]}, {point[1]}, {point[2]}, h⟩
  · intro x0 x1 x2 h
    change textRequires {fixed} ids rules x0 x1 x2 at h
    rw [callerAgreement] at h
    change callExec {fixed} x0 x1 x2 program (textRequires {fixed} params helperRules)
      (branchPost ids claimText x0 x1 x2)
    rw [postAgreement, helperAgreement]
    apply callSound
    simp [inputs, accepts, callVC, branchSafe, program, value, safe, fits,
      holdsBound, limitValue, limitRelation] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


@solver_session
def prove(raw, lang, symbol, claim, rules, helper_rules, replay):
    prepared = prepare(raw, lang, symbol, claim, rules, helper_rules)
    helper, _, names, _, _, _, _, tests, xs, scope, _ = prepared
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Input domain empty or feasibility unknown.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
        for predicate, reason in tests:
            verdict = solver.check(z3.Not(predicate))
            if verdict == z3.sat:
                model = solver.model()
                return dict(status="proof_withheld", reason=reason, evidence="Z3 model only",
                            helper=helper, helper_requires=helper_rules, end_to_end="not established",
                            model_witness={n: model.eval(x, model_completion=True).as_long()
                                           for n, x in zip(names, xs)})
            require(verdict == z3.unsat, "Solver inconclusive. Proof withheld.")
    else:
        require(isinstance(replay, dict) and all(replay.get(k) == val for k, val in header.items())
                and isinstance(replay.get("proof"), dict), "Changed source, claim or domain.")
        point = replay["proof"].get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and x.bit_length() <= 512
            for x in point) and not any(point[len(xs):]), "Invalid feasibility witness.")
    caller = caller_for(raw, lang, symbol)
    if caller:
        code, inventory = helper_module(raw, lang, caller, claim, rules, point, prepared)
    else:
        code, inventory = module(raw, lang, symbol, claim, rules, helper_rules, point, prepared)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()),
                  helper=helper, helper_requires=helper_rules)
    if lang != "python":
        fields.update(machine_theorem="AffineVC.callSound", machine_semantics="signed 32-bit direct call")
    if caller:
        fields = dict(format="anyproof-lean-helper-definition-v1", parameters=names, feasible_input=point,
                      theorem_sha256=digest(code.encode()), machine_theorem="AffineVC.branchValueAgreement",
                      machine_semantics="signed 32-bit helper definition")
    if replay is not None:
        supplied = replay["proof"]
        require(all(supplied.get(k) == val for k, val in fields.items())
                and supplied.get("theorem", code) == code, "Direct call certificate mismatch.")
    axioms = kernel.check_lean_module(code, inventory)
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, direct_return=False,
                 source_check="Lean read both definitions and checked argument order and the call target",
                 contract_check="Lean checked the caller domain, helper requirements and result",
                 trusted_boundary="Restricted integer semantics, fixed bindings, compiler and runtime, Lean kernel and standard library")
    answer = dict(**header, proof=proof, end_to_end="not established",
                  scope="Direct call on exact Python integers" if lang == "python" else
                  "Direct call on signed 32-bit inputs without argument or helper overflow")
    if caller:
        proof.update(source_check="Lean read the helper and its enclosing two-function file",
                     contract_check="Lean checked the helper on its own full input domain")
        answer["scope"] = "Signed 32-bit helper under its own requirements without intermediate overflow"
    if lang == "python":
        artifact = kernel.local_obligation(raw, "module.py", symbol, [("module.py", helper, helper_rules)])
        artifact["feasible_input"] = point[:len(xs)]
        equation = claim if v.bound_claim(claim) is None else "result == " + ast.unparse(expanded(raw, lang, symbol)[1])
        answer["bytecode_proof"] = kernel.check(raw, symbol, equation, rules, artifact)
        answer["bytecode_claim"] = equation
    return answer


def helper_module(raw, lang, caller, claim, rules, point, prepared):
    helper, params, _, prog, lean, _, post = prepared[:7]
    owner, _, name = caller.rpartition(".")
    ids = parse(raw, lang, caller)[3]
    root = Path(__file__).parent
    prelude = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in
                        ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "HelperCall"))
    inventory = {"AffineVC.branchValueAgreement", "domainAgreement", "postAgreement", "checkedHelper"}
    code = prelude + f"""
open AffineVC
def ids : Words := {[list(s.encode()) for s in ids]}
def params : Words := {[list(s.encode()) for s in params]}
def rules : Words := {[list(s.encode()) for s in rules]}
def claimText : WordBytes := {list(claim.encode())}
def program : DirectCall := {prog}
def inputs {domain(lean)}
theorem domainAgreement : textRequires true params rules = inputs := by rfl
theorem postAgreement (x0 x1 x2 : Int) :
    branchPost params claimText x0 x1 x2 = ({post}) := by rfl
set_option maxRecDepth 2048 in
set_option linter.unusedSimpArgs false in
theorem checkedHelper :
    ∃ names ps p, readCall .{lang} {list(owner.encode())} {list(name.encode())}
      {list(helper.encode())} {list(raw)} = some (names,ps,p) ∧
    (∃ x y z, textRequires true ps rules x y z) ∧
    ∀ x y z, textRequires true ps rules x y z →
      branchSafe true x y z p.body ∧
      branchPost ps claimText x y z (branchValue true x y z p.body) := by
  refine ⟨ids,params,program,rfl,?_,?_⟩
  · rw [domainAgreement]
    exact ⟨{point[0]}, {point[1]}, {point[2]}, by simp only [inputs, fits, value] <;> decide⟩
  · intro x0 x1 x2 h
    rw [domainAgreement] at h
    have hs : branchSafe true x0 x1 x2 program.body := by
      simp [inputs, branchSafe, program, safe, fits, value] at * <;> omega
    refine ⟨hs, ?_⟩
    rw [branchValueAgreement hs, postAgreement]
    simp [inputs, program, value, fits, holdsBound, limitValue, limitRelation] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory
