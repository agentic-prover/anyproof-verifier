"""Two native early returns, comparing and selecting signed 32-bit arguments."""
import ast
import importlib
from pathlib import Path
import re

import z3

from . import affine_certificate, conditional, kernel, native_frame, verified
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-two-guards-v1"
FRAME_FORMAT = "anyproof-lean-two-guards-frame-v1"
ID = r"[A-Za-z_][A-Za-z_0-9]*"
TEST = rf"({ID}\s*(?:<=|>=|==|!=|<|>)\s*{ID})"


def matches(raw, lang):
    return lang in ("c", "cpp", "rust") and len(raw) <= 4096 and len(re.findall(rb"\bif\b", raw)) >= 2


def native_body(raw, lang):
    """Keep a single documented declaration. Never splice a delimiter."""
    require(b"??/" not in raw or lang == "rust", "Unsupported C trigraph.")
    head = raw.lstrip(b" \t\n")
    if lang not in ("c", "cpp") or not head.startswith(b"/*"):
        return raw
    comment, close, body = head[2:].partition(b"*/")
    require(close and len(comment) <= 1024 and b"/*" not in comment and b"??" not in comment
            and all(b in (9, 10) or 32 <= b < 127 for b in comment)
            and not body.lstrip().startswith(b"/"), "Expected a single leading documentation block.")
    for i, byte in enumerate(comment):
        if byte == 92:
            require(i > 0 and comment[i-1:i+3] == bytes([32, 92, 10, 32]), "Ambiguous line splice.")
    return body


def parse(raw, lang, symbol):
    from tree_sitter import Language, Parser
    require(matches(raw, lang) and raw.isascii(), "Expected two native guards.")
    raw = native_body(raw, lang)
    require(b"\\" not in raw, "Unsupported source escape.")
    clean = re.sub(rb"\A(?:[ \t\r\n]*//[^\r\n]*\n){1,8}", b"", raw)
    tree = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(clean)
    require(not tree.root_node.has_error and tree.root_node.named_child_count == 1,
            "Expected a single valid integer function.")
    if lang == "rust":
        arg = rf"({ID})\s*:\s*i32"
        head = rf"(?:pub\s+)?fn\s+({ID})\s*\(\s*{arg}\s*,\s*{arg}\s*,\s*{arg}\s*\)\s*->\s*i32"
        arm = rf"if\s+{TEST}\s*\{{\s*return\s+({ID})\s*;\s*\}}\s*"
        body = arm + arm + rf"({ID})"
    else:
        arg = rf"int\s+({ID})"
        head = rf"(?:static\s+)?int\s+({ID})\s*\(\s*{arg}\s*,\s*{arg}\s*,\s*{arg}\s*\)"
        arm = rf"if\s*\(\s*{TEST}\s*\)\s*(?:\{{\s*)?return\s+({ID})\s*;\s*(?:\}}\s*)?"
        body = arm + arm + rf"return\s+({ID})\s*;"
    m = re.fullmatch(rf"\s*{head}\s*\{{\s*{body}\s*\}}\s*", clean.decode("ascii"))
    require(m and m[1] == symbol, "Expected three arguments, two guarded returns and a final argument.")
    names = list(m.group(2, 3, 4))
    require(len(set(names)) == 3 and not set(names) & {"result", "and", "or", "if", "else", "_"},
            "Ambiguous argument name.")
    first, early, second, later, last = m.group(5, 6, 7, 8, 9)
    return names, f"result == ({early} if {first} else ({later} if {second} else {last}))"


def encode(equation, env):
    node = affine_certificate.claim_expression(equation)
    require(isinstance(node, ast.IfExp) and isinstance(node.orelse, ast.IfExp), "Use a nested conditional.")
    tail = node.orelse
    for test in (node.test, tail.test):
        require(isinstance(test, ast.Compare) and len(test.ops) == 1, "Expected one comparison per guard.")
    terms = (node.test.left, node.test.comparators[0], node.body, tail.test.left,
             tail.test.comparators[0], tail.body, tail.orelse)
    require(all(isinstance(t, ast.Name) and t.id in env for t in terms), "Use only argument values.")
    back, fallback, *_ = conditional.encode_choice(tail.test, tail.body, tail.orelse, env)
    front, _, *_, test = conditional.encode_choice(node.test, node.body, tail.orelse, env)
    return f"⟨({front} : Branch).test, ({front} : Branch).yes, {back}⟩", z3.If(test, env[node.body.id], fallback)


@solver_session
def prepare(raw, lang, symbol, claim, rules):
    names, equation = parse(raw, lang, symbol)
    require(len(rules) <= 10 and all(isinstance(t, str) and t.isascii() and t.isprintable()
            and 0 < len(t) <= 250 and "#" not in t for t in [claim, *rules]), "Invalid contract text.")
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    xs = list(env.values())
    scope, lean = verified.input_conditions(env, True, rules)
    body, r = encode(equation, env)
    a,b,c = names
    x,y,z = xs
    forms = {
        f"{b} <= result": (y <= r, "x1 ≤ r"),
        f"result <= {c}": (r <= z, "r ≤ x2"),
        f"{b} <= result <= {c}": (z3.And(y <= r, r <= z), "x1 ≤ r ∧ r ≤ x2"),
        f"{b} <= result and result <= {c}": (z3.And(y <= r, r <= z), "x1 ≤ r ∧ r ≤ x2"),
        f"{a} >= {b} or result == {b}": (z3.Or(x >= y, r == y), "x0 ≥ x1 ∨ r = x1"),
        f"{a} <= {c} or result == {c}": (z3.Or(x <= z, r == z), "x0 ≤ x2 ∨ r = x2"),
        f"{a} < {b} or {a} > {c} or result == {a}":
            (z3.Or(x < y, x > z, r == x), "x0 < x1 ∨ x0 > x2 ∨ r = x0"),
    }
    if claim in forms:
        prop, post = forms[claim]
    else:
        expected, spec = encode(claim, env)
        prop, post = r == spec, f"twoHolds x0 x1 x2 r {expected}"
    return names, xs, scope, prop, body, lean, post


def module(raw, lang, symbol, names, rules, equation, point, body, lean, post, frame):
    root = Path(__file__).parent
    code = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in
                     ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32",
                      "Branch", "Piecewise", "NativeFrame", "TwoGuards"))
    domain = " ∧ ".join(f"({t})" for t in lean)
    parts = re.findall(r"[a-zA-Z_0-9]+|[=!<>]=|[^\s]", equation)
    clean = native_body(raw, lang)
    head = f".{lang} {list(symbol.encode())} {list(clean)}"
    inventory = {"AffineVC.twoSound", "AffineVC.branchSound", "twoDomain", "twoMeaning", "checkedTwo"}
    code += f"""
open AffineVC
set_option maxRecDepth 4096
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(t.encode()) for t in rules]}
def tokens : Words := {[list(t.encode()) for t in parts]}
def equation : WordBytes := {list(equation.encode())}
def program : TwoGuards := {body}
def assumptions (x0 x1 x2 : Int) : Prop := {domain}
theorem twoDomain : textRequires true ids rules = assumptions := by rfl
theorem twoMeaning (x0 x1 x2 : Int) : twoPost ids tokens x0 x1 x2 = (fun r => {post}) := by rfl
set_option linter.unusedSimpArgs false in
theorem checkedTwo : twoContract {head} equation rules := by
  refine ⟨ids,program,tokens,rfl,rfl,?_,?_⟩
  · refine ⟨{point[0]}, {point[1]}, {point[2]}, ?_⟩
    rw [twoDomain]
    simp only [assumptions, fits, value] <;> decide
  · intro x0 x1 x2 h
    rw [twoDomain] at h
    rw [twoMeaning]
    apply twoSound
    simp [assumptions, fits, program, twoVC, branchVC, branchSafe, twoHolds,
          pieceHolds, atomHolds, safe, value] at * <;> omega
"""
    if frame is not None:
        code += f"""
theorem checkedTwoFrame : twoFrame {head}
    {list(native_frame.KINDS[frame].encode())} {list(frame.encode())} rules := by
  exact twoFrameSound (by decide) checkedTwo
"""
        inventory.update({"AffineVC.twoReturns", "AffineVC.twoFrameSound", "checkedTwoFrame"})
    if clean != raw:
        code += "\n" + (root / "NativeDoc.lean").read_text(encoding="utf8")
        conclusion = f"twoContract {head} equation rules"
        theorem = "checkedTwo"
        if frame is not None:
            conclusion = f"twoFrame {head} {list(native_frame.KINDS[frame].encode())} {list(frame.encode())} rules"
            theorem = "checkedTwoFrame"
        code += f"""
theorem documentedTwo :
    nativeDoc {list(raw)} = some {list(clean)} ∧ {conclusion} := ⟨rfl, {theorem}⟩
"""
        inventory.add("documentedTwo")
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


@solver_session
def prove(raw, lang, symbol, claim, rules, replay=None, *, frame=False):
    equation = claim
    if frame:
        require(claim in native_frame.KINDS, "Unsupported frame wording.")
        equation = parse(raw, lang, symbol)[1]
    names, xs, scope, prop, body, lean, post = prepare(raw, lang, symbol, equation, rules)
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Empty or unknown input domain.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs]
        status = solver.check(z3.Not(prop))
        if status == z3.sat:
            return dict(status="proof_withheld", reason="The selected return violates the requested claim.",
                        evidence="Z3 model only", end_to_end="not established",
                        model_witness=conditional.small_witness(solver, z3.Not(prop), names, xs))
        require(status == z3.unsat, "Solver inconclusive.")
    else:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k,v in header.items())
                and isinstance(replay.get("proof"), dict), "Changed claim or source.")
        point = replay["proof"].get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and verified.LO <= x <= verified.HI
            for x in point), "Invalid input witness.")
    code, inventory = module(raw, lang, symbol, names, rules, equation, point, body, lean, post,
                             claim if frame else None)
    fields = dict(format=FRAME_FORMAT if frame else FORMAT, parameters=names, feasible_input=point,
                  theorem_sha256=digest(code.encode()), machine_theorem="AffineVC.twoSound",
                  machine_semantics="signed 32-bit consecutive guarded returns")
    if replay is not None:
        require(all(replay["proof"].get(k) == v for k,v in fields.items())
                and replay["proof"].get("theorem", code) == code, "Changed two-guard proof.")
    axioms = kernel.check_lean_module(code, inventory)
    scope = ("Signed 32-bit arguments, unmodified preprocessing and fixed bindings. Assumes compiler and "
             "runtime fidelity, Lean kernel and standard library. Function body only, excluding instrumentation, "
             "interrupts, startup and resource exhaustion.")
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, trusted_boundary=scope,
                 source_check="Lean read both conditions and all three returns.",
                 contract_check="Exact claim, ordered assumptions and a nonempty domain.")
    return dict(**header, proof=proof, scope=scope, end_to_end="not established")
