"""Counted addition loops. Reconstruct the source and CPython loop in Lean."""
import ast
import importlib
from pathlib import Path
import re
import sys

import z3

from . import affine_certificate, conditional, kernel, verified as v
from .native_names import check_names
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-counted-loop-v2"
FRAME = "anyproof-lean-counted-frame-v1"
OUTCOMES = {"No side effects": "effects", "none": "effects", "no mutation, state write or I/O": "effects",
            "No exceptions for valid inputs": "raises", "None for valid inputs": "raises"}


def frame_text(claim):
    return f"loopFrameText {list(OUTCOMES[claim].encode())} {list(claim.encode())} = true"


def matches(raw, lang):
    raw = conditional.routing_bytes(raw, lang)
    if not (0 < len(raw) <= 4096 and lang in v.LANG.values()
            and re.search(rb"\bfor\b", raw) and raw.isascii()):
        return False
    if lang != "python":
        return True
    body = ast.parse(raw).body
    return (len(body) == 1 and isinstance(body[0], ast.FunctionDef) and len(body[0].body) == 3
            and isinstance(body[0].body[1], ast.For))


def parse(raw, lang, symbol):
    require(matches(raw, lang), "Expected one counted addition loop.")
    if lang == "python":
        tree = ast.parse(raw)
        require(len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef), "Expected one function.")
        fn = tree.body[0]
        args = fn.args
        require(fn.name == symbol and len(fn.body) == 3 and not fn.decorator_list
                and not args.defaults and not args.posonlyargs and not args.kwonlyargs
                and not args.vararg and not args.kwarg and all(isinstance(a.annotation, ast.Name)
                and a.annotation.id == "int" for a in args.args), "Use typed positional integer inputs.")
        names = [a.arg for a in args.args]
        init, loop, ret = fn.body
        require(isinstance(init, ast.Assign) and len(init.targets) == 1 and isinstance(init.targets[0], ast.Name)
                and isinstance(loop, ast.For) and isinstance(loop.target, ast.Name) and not loop.orelse
                and len(loop.body) == 1 and isinstance(loop.iter, ast.Call)
                and isinstance(loop.iter.func, ast.Name) and loop.iter.func.id == "range"
                and len(loop.iter.args) == 1 and not loop.iter.keywords, "Use range(limit) and one update.")
        acc, index = init.targets[0].id, loop.target.id
        update = loop.body[0]
        if isinstance(update, ast.AugAssign):
            target, op, amount = update.target, update.op, update.value
        else:
            require(isinstance(update, ast.Assign) and len(update.targets) == 1
                    and isinstance(update.value, ast.BinOp) and isinstance(update.value.left, ast.Name)
                    and update.value.left.id == acc, "Expected the accumulator on both sides.")
            target, op, amount = update.targets[0], update.value.op, update.value.right
        require(isinstance(target, ast.Name) and target.id == acc and isinstance(op, (ast.Add, ast.Sub))
                and ((isinstance(amount, ast.Constant) and type(amount.value) is int)
                     or (isinstance(op, ast.Add)
                         and isinstance(amount, ast.Name) and (amount.id in names or amount.id == index)))
                and isinstance(ret, ast.Return) and isinstance(ret.value, ast.Name)
                and ret.value.id == acc and "range" not in [symbol, acc, index, *names],
                "Use a constant update or add the counter or one immutable argument, then return the accumulator.")
        start, limit = init.value, loop.iter.args[0]
        step = (None if amount.id == index else amount.id) if isinstance(amount, ast.Name) else (
            -amount.value if isinstance(op, ast.Sub) else amount.value)
    else:
        from tree_sitter import Language, Parser
        root = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(raw).root_node
        require(not root.has_error and root.named_child_count == 1, "Invalid loop syntax.")
        owner, _, name = symbol.rpartition(".")
        require(not owner or lang == "java", "Unexpected class name.")
        ident = r"[A-Za-z_]\w*"
        text = raw.decode("ascii").strip()
        header = r"(?:static\s+)?int\s+"
        if lang == "java":
            cls = re.escape(owner) if owner else ident
            header = rf"(?:public\s+)?(?:final\s+)?class\s+{cls}\s*\{{\s*(?:(?:public|private|protected)\s+)?static\s+int\s+"
        if lang == "rust":
            pattern = rf"(?:pub\s+)?fn\s+({ident})\s*\(([^()]*)\)\s*->\s*i32\s*\{{\s*let\s+mut\s+({ident})\s*=([^;]+);\s*for\s+({ident})\s+in\s+0\.\.([^{{]+)\{{\s*\3\s*(?:([+-])=|=\s*\3\s*([+-]))\s*([0-9]+|{ident})\s*;\s*\}}\s*\3\s*\}}"
        else:
            pattern = header + rf"({ident})\s*\(([^()]*)\)\s*\{{\s*int\s+({ident})\s*=([^;]+);\s*for\s*\(\s*int\s+({ident})\s*=\s*0\s*;\s*\5\s*<([^;]+);\s*\5\s*\+\+\s*\)\s*(?P<brace>\{{\s*)?\3\s*(?:([+-])=|=\s*\3\s*([+-]))\s*([0-9]+|{ident})\s*;\s*(?(brace)\}}\s*)return\s+\3\s*;\s*\}}"
            if lang == "java":
                pattern += r"\s*\}"
        m = re.fullmatch(pattern, text)
        require(m and m[1] == name, "Expected an exclusive loop from zero with a constant update or addition of the index or input.")
        names = []
        for field in m[2].split(","):
            arg = re.fullmatch(rf"({ident})\s*:\s*i32" if lang == "rust" else rf"int\s+({ident})", field.strip())
            require(arg and not (lang == "rust" and arg[1] == "_"), "Expected named integer parameters.")
            names.append(arg[1])
        acc, index, amount = m[3], m[5], m.groups()[-1]
        if amount.isdecimal():
            step = int(amount)
        else:
            require((amount in names or (amount == index and (lang != "rust" or index != "_")))
                    and (m.groups()[-3] or m.groups()[-2]) == "+", "Add the counter or one immutable input.")
            step = None if amount == index else amount
        check_names(lang, name, [*names, acc] + ([] if lang == "rust" and index == "_" else [index]))
        if (m.groups()[-3] or m.groups()[-2]) == "-":
            step = -step
        start, limit = (ast.parse("(" + part + ")", mode="eval").body for part in (m[4], m[6]))
        require(all(type(n.value) is int and 0 <= n.value <= v.HI for expr in [start, limit]
                    for n in ast.walk(expr) if isinstance(n, ast.Constant)), "Unsupported integer literal.")
    require(1 <= len(names) <= 3 and len(set([*names, acc, index])) == len(names)+2
            and "result" not in names and (step is None or isinstance(step, str) or abs(step) <= v.HI)
            and sum(1 for e in [start, limit] for _ in ast.walk(e)) <= 96, "Unsupported loop bindings or step.")
    return names, start, limit, step


def compiled(raw, symbol, names):
    require(sys.implementation.name == "cpython" and sys.version_info[:2] in ((3, 11), (3, 12)),
            "Loop instruction checking requires CPython 3.11 or 3.12.")
    module = compile(raw, "<loop>", "exec", dont_inherit=True)
    code = kernel.definition_bindings(module, ast.parse(raw))[symbol]
    require(code.co_argcount == len(names) and list(code.co_varnames[:len(names)]) == names
            and code.co_nlocals == len(names)+2 and not code.co_exceptiontable and not code.co_cellvars
            and not code.co_freevars and code.co_names == ("range",) and len(code.co_code) <= 512,
            "Unexpected instruction layout or range binding.")
    constants = ",".join(f"some ({k} : Int)" if type(k) is int else "none" for k in code.co_consts)
    words = list(zip(code.co_code[::2], code.co_code[1::2], strict=True))
    return f"readLoopCode {sys.version_info.minor} {len(names)} [[114,97,110,103,101]] [{constants}] {words}"


@solver_session
def prepare(raw, lang, symbol, claim, rules):
    names, start, limit, step = parse(raw, lang, symbol)
    require(type(rules) is list and len(rules) <= 10 and all(type(t) is str and t.isascii()
            and t.isprintable() and 0 < len(t) <= 250 and "#" not in t for t in [claim, *rules]),
            "Use short integer contracts.")
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    checks = []
    a, base = v.encode(start, env, checks)
    b, count = v.encode(limit, env, checks)
    param = isinstance(step, str)
    trips = z3.If(count > 0, count, 0)
    actual = base + (trips * (trips - 1) / 2 if step is None else trips * (env[step] if param else step))
    xs = list(env.values())
    scope, lean = v.input_conditions(env, lang != "python", rules)
    safe = z3.And(*checks, actual >= v.LO, actual <= v.HI) if lang != "python" else z3.BoolVal(True)
    if step is None:
        from . import index_step
        body = index_step.formula(lang, names, start, limit, a, b, count, claim, claim in OUTCOMES)
        prop = z3.BoolVal(True) if body.clip else count >= 0
        return names, xs, scope, safe, prop, body, lean, None, actual
    if param:
        from . import param_loop
        if claim in OUTCOMES:
            claim = param_loop.spelling(names, ast.unparse(start), ast.unparse(limit), step, True)
        body = param_loop.formula(names, start, limit, step, a, b, claim)
        prop = z3.BoolVal(True) if body.clip else actual == base + count * env[step]
        return names, xs, scope, safe, prop, body, lean, None, actual
    if claim in OUTCOMES:
        return names, xs, scope, safe, z3.BoolVal(True), f"⟨{a}, {b}, {step}⟩", lean, "fun _ => True", actual
    bound = v.bound_claim(claim)
    if bound is None:
        rhs = affine_certificate.claim_expression(claim)
        if isinstance(rhs, ast.IfExp):
            expr, expected, *_ = conditional.encode_choice(rhs.test, rhs.body, rhs.orelse, env)
            post = f"fun r => pieceHolds x0 x1 x2 r {expr}"
        else:
            expr, expected = v.encode(rhs, env, [])
            post = f"fun r => r = value x0 x1 x2 {expr}"
        prop = actual == expected
    else:
        expr, prop = v.bound_terms(bound, names, xs, actual)
        post = f"fun r => holdsBound x0 x1 x2 r ({expr})"
    return names, xs, scope, safe, prop, f"⟨{a}, {b}, {step}⟩", lean, post, actual


@solver_session
def infer(raw, lang, symbol, rules):
    names, start, limit, step = parse(raw, lang, symbol)
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    scope, _ = v.input_conditions(env, lang != "python", rules)
    _, count = v.encode(limit, env, [])
    solver = z3.Solver()
    solver.set(timeout=350)
    solver.add(*scope)
    initial, stop = ast.unparse(start), ast.unparse(limit)
    if step is None:
        from . import index_step
        return index_step.spelling(names, initial, stop, solver.check(count < 0) != z3.unsat)
    if isinstance(step, str):
        from . import param_loop
        return param_loop.spelling(names, initial, stop, step, solver.check(count < 0) != z3.unsat)
    total = f"({stop}) * {step}" if step >= 0 else f"0 - ({stop}) * {-step}"
    if initial != "0":
        total = f"({initial}) + {total}"
    if solver.check(count < 0) != z3.unsat:
        total = f"({initial} if {stop} <= 0 else {total})"
    return "result == " + total


def module(raw, lang, symbol, names, rules, claim, point, body, lean, post):
    root = Path(__file__).parent
    parts = ["Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "CountedLoop", "LoopRun"]
    frame = claim in OUTCOMES
    if frame:
        parts.extend(["ParamLoop", "LoopFrame"])
    extended = b"+=" not in raw
    if extended:
        parts.append("LoopUpdates")
    piece = post.startswith("fun r => pieceHolds ")
    if piece:
        parts.append("Piecewise")
    if lang == "python":
        parts.append("LoopCode")
        if extended:
            parts.append("UpdateCode")
    code = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in parts)
    owner, _, name = symbol.rpartition(".")
    domain = " ∧ ".join(f"({term})" for term in lean) or "True"
    params = " ".join(x if x in domain else "_" + x for x in ("x0", "x1", "x2"))
    fixed = "false" if lang == "python" else "true"
    witness = " ".join(f"({n} : Int)" for n in point)
    post_def = "piecePost" if piece else "branchPost"
    inventory = {"AffineVC.guardedSound", "AffineVC.guardCorrespondence", "AffineVC.traceUnique",
                  "checkedLoop", "domainAgreement", "resultAgreement"}
    result = f"guardedExecution {fixed} x y z p ({post_def} ns claimText x y z)"
    bridge = "rw [resultAgreement]"
    binding = f"""theorem resultAgreement (x0 x1 x2 : Int) :
    {post_def} ids claimText x0 x1 x2 = ({post}) := by rfl"""
    if frame:
        inventory.update({"AffineVC.loopObservation", "AffineVC.loopFrameSound"})
        binding = f"theorem resultAgreement : loopFrameText {list(OUTCOMES[claim].encode())} claimText = true := by rfl"
        result = f"loopFrame {fixed} x y z p"
        bridge = "apply loopFrameSound (post := fun _ => True)"
    code += f"""
open AffineVC
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(r.encode()) for r in rules]}
def claimText : WordBytes := {list(claim.encode())}
def program : CountedLoop := {body}
def hypotheses ({params} : Int) : Prop := {domain}
theorem domainAgreement : textRequires {fixed} ids rules = hypotheses := by rfl
{binding}
"""
    extra = ""
    if lang == "python":
        extra = f"({compiled(raw, symbol, names)} = some p) ∧"
    reader = "readUpdatedLoop" if extended else "readLoop"
    if extended:
        extra = extra.replace("readLoopCode ", "readUpdatedCode ")
        inventory.add("AffineVC.subtractionSound")
    agreement = f"(∀ k : Int, 0 ≤ k → k ≤ 2147483647 → subtractionAgreement {fixed} k) ∧" if extended else ""
    addition = f"subtractionSound {fixed}," if extended else ""
    if frame:
        agreement += f"(loopFrameText {list(OUTCOMES[claim].encode())} claimText = true) ∧"
        addition += "resultAgreement,"
    code += f"""
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem checkedLoop :
    ∃ ns p, {reader} .{lang} {list(owner.encode())} {list(name.encode())} {list(raw)} = some (ns,p) ∧
    {extra}{agreement}
    (∃ x y z, textRequires {fixed} ns rules x y z) ∧
    ∀ x y z, textRequires {fixed} ns rules x y z →
      {result} := by
  refine ⟨ids,program,rfl,{"rfl," if extra else ""}{addition}?_,?_⟩
  · have h : hypotheses {witness} := by
      unfold hypotheses
      {"simp only [fits, value] <;> decide" if lean else "trivial"}
    rw [domainAgreement]
    exact ⟨{point[0]}, {point[1]}, {point[2]}, h⟩
  · intro x0 x1 x2 h
    rw [domainAgreement] at h
    {bridge}
    apply guardedSound
    simp [hypotheses, loopVC, program, branchSafe, safe, plusStep, value, fits,
      holdsBound, limitValue, limitRelation{", pieceHolds, atomHolds" if piece else ""}] at * <;>
      repeat' first | constructor | (intro) | omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


@solver_session
def prove(raw, lang, symbol, claim, rules, replay):
    from . import index_step
    names, xs, scope, safe, prop, body, lean, post, actual = prepare(raw, lang, symbol, claim, rules)
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Input domain empty or feasibility unknown.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
        for predicate, reason in [(safe, "Loop initialization, limit or accumulation exceeds signed 32-bit range."),
                                  (prop, "The loop result violates the requested claim.")]:
            verdict = solver.check(z3.Not(predicate))
            if verdict == z3.sat:
                model = solver.model()
                if predicate is safe and isinstance(body, index_step.Index):
                    expected = model.eval(actual, model_completion=True).as_long()
                    if expected > v.HI:
                        witness = [model.eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
                        return index_step.failure(raw, lang, symbol, names, rules, claim, witness, body, lean, expected)
                return dict(status="proof_withheld", reason=reason, evidence="Z3 model only",
                            end_to_end="not established", model_witness={
                                n: model.eval(x, model_completion=True).as_long() for n, x in zip(names, xs)})
            require(verdict == z3.unsat, "Solver inconclusive. Proof withheld.")
    else:
        require(isinstance(replay, dict) and all(replay.get(k) == val for k, val in header.items())
                and isinstance(replay.get("proof"), dict), "Changed source, claim or domain.")
        point = replay["proof"].get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and x.bit_length() <= 512
            for x in point) and not any(point[len(xs):]), "Invalid feasibility witness.")
    bounds = None
    if isinstance(body, index_step.Index):
        from .param_loop import interval
        cap = 0
        if lang != "python":
            cap = max(0, interval(scope, body.count)[1]) if replay is None else replay["proof"].get("limit_cap")
            require(type(cap) is int and 0 <= cap <= v.HI, "Invalid index sum limit.")
        code, inventory = index_step.module(raw, lang, symbol, names, rules, claim, point, body, lean, cap)
    elif isinstance(body, str):
        code, inventory = module(raw, lang, symbol, names, rules, claim, point, body, lean, post)
    else:
        from . import param_loop
        if lang != "python":
            bounds = (param_loop.interval(scope, xs[names.index(body.step)]) if replay is None
                      else replay["proof"].get("step_bounds"))
            require(type(bounds) is list and len(bounds) == 2
                    and all(type(k) is int and v.LO <= k <= v.HI for k in bounds)
                    and bounds[0] <= bounds[1], "Invalid amount bounds.")
        code, inventory = param_loop.module(raw, lang, symbol, names, rules, claim, point, body, lean, bounds)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()))
    if lang != "python":
        fields.update(machine_theorem="AffineVC.guardedSound", machine_semantics="signed 32-bit counted loop")
    if isinstance(body, index_step.Index):
        fields.update(format=index_step.FORMAT, machine_theorem="AffineVC.indexSound")
        if lang != "python":
            fields["limit_cap"] = cap
    elif not isinstance(body, str):
        fields["format"] = "anyproof-lean-parameter-loop-v1"
        if bounds is not None:
            fields.update(step_bounds=bounds, machine_theorem="AffineVC.paramSound")
    if claim in OUTCOMES:
        fields["format"] = FRAME
        if not isinstance(body, index_step.Index):
            fields["machine_theorem"] = "AffineVC.loopFrameSound" if isinstance(body, str) else "AffineVC.paramFrameSound"
    if replay is not None:
        supplied = replay["proof"]
        require(all(supplied.get(k) == val for k, val in fields.items())
                and supplied.get("theorem", code) == code, "Loop certificate mismatch.")
    axioms = kernel.check_lean_module(code, inventory)
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, direct_return=False,
                 source_check="Lean checked the complete source and proved that testing the guard gives the counted result",
                 contract_check="Lean read the output claim and checked feasibility and every loop prefix",
                 trusted_boundary="Restricted integer semantics, fixed bindings, compiler and runtime, Lean kernel and standard library")
    answer = dict(**header, proof=proof, end_to_end="not established",
                  scope="Exact Python integers and built-in range with sufficient resources" if lang == "python"
                  else "Signed 32-bit counted loop without counter or accumulator overflow")
    if claim in OUTCOMES:
        proof["contract_check"] = "Lean checked normal termination, unchanged external state and no emitted events."
        answer["scope"] += (". Closed local operations only. Excludes resource exhaustion, instrumentation, "
                            "external interruption and runtime initialization.")
        proof["trusted_boundary"] += ". " + answer["scope"]
    if lang == "python":
        answer["bytecode_proof"] = dict(prover="Lean 4", theorem_sha256=fields["theorem_sha256"],
            statement="The raw CPython loop and source decode to the same counted loop under fixed built-in range.")
        answer["bytecode_claim"] = claim
    return answer


def unsupported_reason(raw, lang, symbol):
    """Explain rejected syntax only. Never use this diagnostic to accept a proof."""
    if not 0 < len(raw) <= 4096 or not re.search(rb"\b(for|while|loop|do)\b", raw):
        return None
    try:
        parse(raw, lang, symbol)
        return None
    except (SyntaxError, ValueError, TypeError, OverflowError, RecursionError):
        pass
    if lang == "python":
        tree = ast.parse(raw)
        if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef) or tree.body[0].name != symbol:
            return None
        loops = [n for n in ast.walk(tree) if isinstance(n, (ast.For, ast.While, ast.AsyncFor))]
        if not loops:
            return None
        if len(loops) > 1:
            return "Multiple or nested loops"
        node = loops[0]
        if not isinstance(node, ast.For):
            return "A while or asynchronous loop"
        if any(isinstance(n, (ast.Break, ast.Continue, ast.Return)) for n in ast.walk(node)):
            return "Early exit or continue"
        r = node.iter
        if not (isinstance(r, ast.Call) and isinstance(r.func, ast.Name)
                and r.func.id == "range" and len(r.args) == 1 and not r.keywords):
            return "Iteration other than range(limit)"
        if len(node.body) != 1 or node.orelse:
            return "Multiple updates or a loop else clause"
        change = node.body[0]
        if not (isinstance(change, ast.AugAssign) and isinstance(change.op, ast.Add)
                and isinstance(change.value, ast.Constant) and type(change.value.value) is int):
            return "Unsupported update. Use a literal update or add the counter or an immutable integer argument"
        return "Loop outside the supported single-accumulator form"
    from tree_sitter import Language, Parser
    root = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(raw).root_node
    if root.has_error:
        return None
    nodes = [root]
    functions = []
    counts = {}
    while nodes:
        node = nodes.pop()
        if node.type in ("function_definition", "method_declaration", "function_item"):
            functions.append(node)
        counts[node.type] = counts.get(node.type, 0) + 1
        nodes.extend(node.named_children)
    if len(functions) != 1:
        return None
    fn = functions[0]
    if lang in ("c", "cpp"):
        fn = fn.child_by_field_name("declarator")
        name = fn.child_by_field_name("declarator") if fn else None
    else:
        name = fn.child_by_field_name("name")
    if not name or name.text != symbol.rsplit(".", 1)[-1].encode():
        return None
    kinds = ("for_statement", "for_expression", "enhanced_for_statement", "for_range_loop",
             "while_statement", "do_statement", "while_expression", "loop_expression")
    if sum(counts.get(k, 0) for k in kinds) == 0:
        return None
    if sum(counts.get(k, 0) for k in kinds) > 1:
        return "Multiple or nested loops"
    if any(k in counts for k in ("while_statement", "do_statement", "while_expression", "loop_expression")):
        return "Loop without a supported counted for header"
    if any(k in counts for k in ("break_statement", "break_expression", "continue_statement", "continue_expression")):
        return "Early exit or continue"
    return "Loop outside the supported zero-based, exclusive, single-update form"
