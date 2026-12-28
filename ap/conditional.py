"""Guarded returns. Z3 proposes witnesses, Lean rereads the source and contract."""
import ast
import importlib
from pathlib import Path
import re

import z3

from . import affine_certificate, kernel, verified as v
from .native_names import check_names
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-guarded-return-v1"


def routing_bytes(raw, lang):
    """Ignore restricted documentation only for dispatch. Proofs retain the original bytes."""
    if lang == "java" and b"/**" in raw and len(raw) <= 4096:
        try:
            return documented_source(raw)
        except ValueError:
            pass
    return raw


def matches(raw, lang):
    raw = routing_bytes(raw, lang)
    if not 0 < len(raw) <= 4096 or not re.search(rb"\bif\b", raw):
        return False
    if lang != "python":
        return True
    tree = ast.parse(raw)
    return (len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef)
            and len(tree.body[0].body) == 2 and isinstance(tree.body[0].body[0], ast.If))


def documented_source(raw):
    """A single slash-free Javadoc body, with no Java Unicode escape processing."""
    match = re.fullmatch(rb"([^/]*)/[*][*][^/]*[*]/([^/]*)", raw)
    require(match and b"\\" not in raw and all(b in (9, 10, 13) or 32 <= b < 127 for b in raw),
            "Expected one plain Java documentation comment without escapes.")
    return match[1] + b" " + match[2]


def parse(raw, lang, symbol):
    require(lang in v.LANG.values() and raw.isascii() and matches(raw, lang),
            "Expected a standalone guarded integer return.")
    text = raw.decode("ascii")
    if lang == "python":
        fn = ast.parse(raw).body[0]
        first, last = fn.body
        args = fn.args
        require(fn.name == symbol and not fn.decorator_list and not args.defaults
                and not args.vararg and not args.kwarg and not args.kwonlyargs and not args.posonlyargs
                and all(isinstance(a.annotation, ast.Name) and a.annotation.id == "int" for a in args.args)
                and not first.orelse and len(first.body) == 1 and isinstance(first.body[0], ast.Return)
                and isinstance(last, ast.Return), "Expected one typed function and two returns.")
        names = [arg.arg for arg in args.args]
        test, yes, no = first.test, first.body[0].value, last.value
    else:
        from tree_sitter import Language, Parser
        parser = Parser(Language(importlib.import_module("tree_sitter_" + lang).language()))
        root = parser.parse(raw).root_node
        require(not root.has_error and root.named_child_count == 1 and not re.search(r"\+\+|--", text),
                "Invalid or ambiguous native declaration.")
        if lang == "java" and b"/**" in raw:
            text = documented_source(raw).decode("ascii")
        ident = r"[A-Za-z_][a-zA-Z0-9_]*"
        owner, _, name = symbol.rpartition(".")
        require(name and (not owner or lang == "java"), "Invalid qualified name.")
        if lang == "rust":
            pattern = rf"(?:pub\s+)?fn\s+({ident})\s*\(([^()]*)\)\s*->\s*i32\s*\{{\s*if\b([^{{}}]+)\{{([^{{}}]+)\}}\s*else\s*\{{([^{{}}]+)\}}\s*\}}"
        else:
            header = r"(?:static\s+)?"
            if lang == "java":
                cls = re.escape(owner) if owner else ident
                header = rf"(?:public\s+)?(?:final\s+)?class\s+{cls}\s*\{{\s*(?:(?:public|protected|private)\s+)?static\s+"
            pattern = header + rf"int\s+({ident})\s*\(([^()]*)\)\s*\{{\s*if\s*\(([^;{{}}]+)\)\s*(?P<block>\{{\s*)?return\b([^;{{}}]+);\s*(?(block)\}}\s*)return\b([^;{{}}]+);\s*\}}"
            if lang == "java":
                pattern += r"\s*\}"
        found = re.fullmatch(pattern, text.strip())
        require(found and found[1] == name, "Expected one comparison and two immediate returns.")
        names = []
        for field in found[2].split(","):
            arg = re.fullmatch(rf"({ident})\s*:\s*i32" if lang == "rust" else rf"int\s+({ident})", field.strip())
            require(arg, "Expected named integer parameters.")
            names.append(arg[1])
        check_names(lang, name, names)
        parts = (found[3], found[4], found[5]) if lang == "rust" else (found[3], found[5], found[6])
        require(all(re.fullmatch(r"[A-Za-z_0-9()\s+*<>=!-]+", s) for s in parts),
                "Unsupported token in conditional.")
        test, yes, no = [ast.parse("(" + s + ")", mode="eval").body for s in parts]
    require(1 <= len(names) <= 3 and len(names) == len(set(names)) and "result" not in names
            and isinstance(test, ast.Compare) and len(test.ops) == 1 and yes and no,
            "Expected one comparison over one to three integer inputs.")
    for expr in (test, yes, no):
        require(sum(1 for _ in ast.walk(expr)) <= 100, "Conditional expression too large.")
        if lang != "python":
            require(all(type(n.value) is int and 0 <= n.value <= v.HI for n in ast.walk(expr)
                        if isinstance(n, ast.Constant)), "Expected signed 32-bit integer literals.")
    return names, test, yes, no


def encode_choice(test, yes, no, env):
    require(isinstance(test, ast.Compare) and len(test.ops) == 1,
            "Use a single integer comparison in the conditional.")
    guards, positive, negative = [], [], []
    left, a = v.encode(test.left, env, guards)
    right, b = v.encode(test.comparators[0], env, guards)
    ops = {ast.Eq: ("eq", a == b), ast.NotEq: ("ne", a != b), ast.Lt: ("lt", a < b),
           ast.Gt: ("gt", a > b), ast.LtE: ("le", a <= b), ast.GtE: ("ge", a >= b)}
    require(type(test.ops[0]) in ops, "Unsupported conditional comparison.")
    op, condition = ops[type(test.ops[0])]
    t, then_value = v.encode(yes, env, positive)
    f, else_value = v.encode(no, env, negative)
    body = f"⟨⟨{left}, .{op}, {right}⟩, {t}, {f}⟩"
    actual = z3.If(condition, then_value, else_value)
    return body, actual, guards, positive, negative, condition


@solver_session
def prepare(raw, lang, symbol, claim, rules):
    names, test, yes, no = parse(raw, lang, symbol)
    require(isinstance(claim, str) and 0 < len(claim) <= 250 and claim.isascii() and claim.isprintable()
            and "#" not in claim and len(rules) <= 10 and all(isinstance(r, str) and r.isascii()
            and r.isprintable() and 0 < len(r) <= 250 and "#" not in r for r in rules),
            "Expected a short integer claim and ordered input comparisons.")
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    xs = list(env.values())
    body, actual, guards, positive, negative, condition = encode_choice(test, yes, no, env)
    safe = z3.And(*guards, z3.Implies(condition, z3.And(*positive)),
                  z3.Implies(z3.Not(condition), z3.And(*negative))) if lang != "python" else z3.BoolVal(True)
    scope, lean = v.input_conditions(env, lang != "python", rules)
    bound = v.bound_claim(claim)
    if bound is None:
        rhs = affine_certificate.claim_expression(claim)
        offset = None
        if isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Sub) and isinstance(rhs.left, ast.Call):
            offset, rhs = rhs.right, rhs.left
        if isinstance(rhs, ast.Call):
            require(isinstance(rhs.func, ast.Name) and rhs.func.id in ("min", "max")
                    and rhs.func.id not in names and len(rhs.args) == 2 and not rhs.keywords,
                    "Use min or max with two integer expressions and no shadowed operator.")
            op = rhs.func.id
            a, left = v.encode(rhs.args[0], env, [])
            b, right = v.encode(rhs.args[1], env, [])
            expected = z3.If(left >= right if op == "max" else left <= right, left, right)
            post = f"fun r => r = {op} (value x0 x1 x2 {a}) (value x0 x1 x2 {b})"
            if offset is not None:
                delta, term = v.encode(offset, env, [])
                expected = expected - term
                post += f" - value x0 x1 x2 {delta}"
        elif isinstance(rhs, ast.IfExp):
            expr, expected, *_ = encode_choice(rhs.test, rhs.body, rhs.orelse, env)
            post = f"fun r => pieceHolds x0 x1 x2 r {expr}"
        else:
            expr, expected = v.encode(rhs, env, [])
            post = f"fun r => r = value x0 x1 x2 {expr}"
        prop = actual == expected
    else:
        encoded, prop = v.bound_terms(bound, names, xs, actual)
        post = f"fun r => holdsBound x0 x1 x2 r ({encoded})"
    return names, xs, scope, safe, prop, body, lean, post, actual


def module(raw, lang, symbol, names, rules, claim, point, body, lean, post):
    root = Path(__file__).parent
    prelude = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in
                        ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch"))
    piece = post.startswith("fun r => pieceHolds ")
    if piece:
        prelude += "\n" + (root / "Piecewise.lean").read_text(encoding="utf8")
    post_def = "piecePost" if piece else "branchPost"
    contract_def = "pieceContract" if piece else "branchContract"
    if post.startswith(("fun r => r = max ", "fun r => r = min ")):
        prelude += "\n" + (root / "Extremum.lean").read_text(encoding="utf8")
        post_def, contract_def = "extremumPost", "extremumContract"
        if " - value x0 x1 x2 " in post:
            prelude += "\n" + (root / "OffsetExtremum.lean").read_text(encoding="utf8")
            post_def, contract_def = "offsetPost", "offsetContract"
    owner, _, name = symbol.rpartition(".")
    head = f"{contract_def} .{lang} {list(owner.encode())} {list(name.encode())}"
    statement = f"{head}\n    {list(raw)} claimText rules"
    decode = ""
    if lang == "java" and b"/**" in raw:
        clean = documented_source(raw)
        prelude += "\n" + (root / "DocumentedJava.lean").read_text(encoding="utf8")
        statement = f"documentedJava {list(raw)} (fun src => {head} src claimText rules)"
        decode = f"  refine ⟨{list(clean)}, rfl, ?_⟩\n"
    domain = " ∧ ".join(f"({term})" for term in lean) or "True"
    params = " ".join(x if x in domain else "_" + x for x in ("x0", "x1", "x2"))
    fixed = "false" if lang == "python" else "true"
    witness = " ".join(f"({n} : Int)" for n in point)
    inventory = {"AffineVC.branchSound", "guardedContract", "domainAgreement", "resultAgreement"}
    code = prelude + f"""
open AffineVC
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(r.encode()) for r in rules]}
def claimText : WordBytes := {list(claim.encode())}
def program : Branch := {body}
def hypotheses ({params} : Int) : Prop := {domain}
theorem domainAgreement (x0 x1 x2 : Int) :
    textRequires {fixed} ids rules x0 x1 x2 ↔ hypotheses x0 x1 x2 := by rfl
theorem resultAgreement (x0 x1 x2 : Int) :
    {post_def} ids claimText x0 x1 x2 = ({post}) := by rfl
set_option maxRecDepth 2048 in
set_option linter.unusedSimpArgs false in
theorem guardedContract : {statement} := by
{decode}  refine ⟨ids,program,rfl,?_,?_⟩
  · have h : hypotheses {witness} := by
      unfold hypotheses
      {"simp only [fits, value] <;> decide" if lean else "trivial"}
    exact ⟨{point[0]}, {point[1]}, {point[2]}, (domainAgreement _ _ _).mpr h⟩
  · intro x0 x1 x2 h
    have bounds := (domainAgreement x0 x1 x2).mp h
    clear h
    change branchExec {fixed} x0 x1 x2 program ({post_def} ids claimText x0 x1 x2)
    rw [resultAgreement]
    apply branchSound
    simp [hypotheses, branchVC, branchSafe, program, atomHolds, value,
      safe, fits, holdsBound, limitValue, limitRelation{", pieceHolds" if piece else ""}] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


def small_witness(solver, violation, names, xs):
    """Prefer a small counterexample under the same assumptions. Preserve the first model on timeout."""
    def read(model):
        return {n: model.eval(x, model_completion=True).as_long() for n, x in zip(names, xs)}

    original = read(solver.model())
    try:
        solver.set(timeout=100)
        for bound in (1, 8, 64):
            if max(map(abs, original.values()), default=0) <= bound:
                break
            if solver.check(violation, *(z3.And(-bound <= x, x <= bound) for x in xs)) == z3.sat:
                return read(solver.model())
    except z3.Z3Exception:
        pass
    return original


@solver_session
def prove(raw, lang, symbol, claim, rules, replay):
    names, xs, scope, safe, prop, body, lean, post, _ = prepare(raw, lang, symbol, claim, rules)
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Input domain empty or feasibility unknown.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
        for predicate, reason in [(safe, "An evaluated conditional expression exceeds signed 32-bit range."),
                                  (prop, "The selected return violates the requested claim.")]:
            verdict = solver.check(z3.Not(predicate))
            if verdict == z3.sat:
                return dict(status="proof_withheld", reason=reason, evidence="Z3 model only",
                            end_to_end="not established",
                            model_witness=small_witness(solver, z3.Not(predicate), names, xs))
            require(verdict == z3.unsat, "Solver inconclusive. Proof withheld.")
    else:
        require(isinstance(replay, dict) and all(replay.get(k) == val for k, val in header.items())
                and isinstance(replay.get("proof"), dict), "Changed source, claim or domain.")
        point = replay["proof"].get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and x.bit_length() <= 512
            for x in point) and not any(point[len(xs):]), "Invalid feasibility witness.")
    code, inventory = module(raw, lang, symbol, names, rules, claim, point, body, lean, post)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()))
    if lang != "python":
        fields.update(machine_theorem="AffineVC.branchSound", machine_semantics="signed 32-bit guarded return")
    if replay is not None:
        supplied = replay["proof"]
        require(all(supplied.get(k) == val for k, val in fields.items())
                and supplied.get("theorem", code) == code, "Guarded certificate mismatch.")
    axioms = kernel.check_lean_module(code, inventory)
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, direct_return=False,
                 source_check="Lean read the complete declaration, comparison and both return expressions",
                 contract_check="Lean read the claim and ordered requirements and checked domain feasibility",
                 trusted_boundary="Restricted syntax and integer semantics, fixed bindings, compiler and runtime, Lean kernel and standard library")
    answer = dict(**header, proof=proof, end_to_end="not established",
                  scope="Exact Python integers" if lang == "python" else "Signed 32-bit inputs and no overflow on the evaluated path")
    if lang == "python":
        _, test, yes, no = parse(raw, lang, symbol)
        equation = "result == (" + ast.unparse(ast.IfExp(test=test, body=yes, orelse=no)) + ")"
        answer["bytecode_proof"] = kernel.check(raw, symbol, equation, rules,
            {"format": affine_certificate.FORMAT, "feasible_input": point[:len(xs)]})
        answer["bytecode_claim"] = equation
    return answer

@solver_session
def infer(raw, lang, symbol, rules):
    """Prefer a simpler global identity, otherwise preserve the exact path split."""
    names, test, yes, no = parse(raw, lang, symbol)
    for expr in (no, yes):
        claim = "result == " + ast.unparse(expr)
        _, xs, scope, _, prop, _, _, _, actual = prepare(raw, lang, symbol, claim, rules)
        solver = z3.Solver()
        solver.set(timeout=500)
        solver.add(*scope)
        require(solver.check() == z3.sat, "An inhabited domain is required for inference.")
        if solver.check(z3.Not(prop)) == z3.unsat:
            return claim
    exact = "result == (" + ast.unparse(ast.IfExp(test=test, body=yes, orelse=no)) + ")"
    if len(exact) <= 250:
        return exact
    candidate = v.suggest_range(lang, names, xs, actual, scope)
    require(candidate, "Supply a specific guarded output claim.")
    return candidate
