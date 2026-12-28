"""Re-check verdicts in Lean: the start of the kernel-checked chain.

For a function in the scalar, loop-free fragment of AIR this module writes the
function as a term of ``lean/AnyProof/IR.lean`` and a theorem over that file's
``run``: for every input in the parameter types that meets the requires
clauses, the function returns (no trap) and every ensures clause holds. Lean's
kernel checks the proof; Z3 and the verification-condition generator are not
trusted for a theorem that checks.

What stays trusted: the source parser and the lowering to AIR, this exporter,
the Lean definition of the semantics, and Lean's kernel. A function outside
the fragment, or one whose proof script fails, is reported as not re-checked;
that is never a refutation.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

from . import procs, api

IR_FILE = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                       "lean", "AnyProof", "IR.lean")
BINARY = {"add", "sub", "mul", "fdiv", "fmod", "tdiv", "trem", "eq", "ne", "lt", "le", "gt", "ge", "and", "or",
          "implies"}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
SCRIPT = """  simp [run, exec, eval, holds, Env.set, intOp, cmpOp, boolOp, eqOp, wrapInt, tdiv_two, %s] at *
  all_goals (try (repeat' split))
  all_goals (try simp_all)
  all_goals (try omega)"""


class Outside(Exception):
    """The function is not in the fragment the Lean semantics covers."""


def find_lean():
    for c in (os.environ.get("ANYPROOF_LEAN"), os.path.join(sys.prefix, "anyproof-lean", "bin", "lean"),
              shutil.which("lean")):
        if c and os.path.exists(c):
            return c
    return None


def expr(e, ids):
    k = e[0]
    if k == "const":
        if isinstance(e[1], bool):
            return ".tt" if e[1] else ".ff"
        if not isinstance(e[1], int):
            raise Outside("a constant that is not an integer")
        return "(.const (%d))" % e[1]
    if k == "var":
        if e[1] not in ids:
            raise Outside("variable %s" % e[1])
        return "(.var %d)" % ids[e[1]]
    if k in BINARY:
        return "(.%s %s %s)" % (k, expr(e[1], ids), expr(e[2], ids))
    if k in ("neg", "not"):
        return "(.%s %s)" % (k, expr(e[1], ids))
    if k == "wrap":
        return "(.wrap %d %s %s)" % (e[1], "true" if e[2] else "false", expr(e[3], ids))
    if k == "ite":
        return "(.ite %s %s %s)" % (expr(e[1], ids), expr(e[2], ids), expr(e[3], ids))
    raise Outside("operation %s" % k)


def scalar(ty):
    return ty.kind in ("int", "bv", "bool")


def acyclic(fn):
    state = {}

    def visit(label):
        if state.get(label) == 1:
            raise Outside("a loop")
        if state.get(label) == 2:
            return
        state[label] = 1
        term = fn.blocks[label][1]
        for nxt in ([term[1]] if term[0] == "goto" else list(term[2:4]) if term[0] == "br" else []):
            visit(nxt)
        state[label] = 2
    visit(fn.entry)
    return len(state)


def program(fn, tag):
    """The function as a Lean term: (source rows, variable numbers, names, blocks on the longest path)."""
    if fn.opaque:
        raise Outside("an unmodelled operation")
    for name, ty in fn.vars.items():
        if not scalar(ty):
            raise Outside("variable %s of type %s" % (name, ty))
    if fn.ret.kind != "void" and not scalar(fn.ret):
        raise Outside("result type %s" % fn.ret)
    reached = acyclic(fn)
    names = [p for p, _ in fn.params] + sorted(v for v in fn.vars if v not in dict(fn.params))
    ids = {n: i for i, n in enumerate(names)}
    ids["$result"] = len(names)
    labels = {fn.entry: 0}
    for label in fn.blocks:
        labels.setdefault(label, len(labels))
    rows = ["def %s_prog : Program" % tag]
    for label, (stmts, term) in fn.blocks.items():
        body = []
        for st in stmts:
            if st[0] != "assign":
                raise Outside("statement %s" % st[0])
            body.append(".assign %d %s" % (ids[st[1]], expr(st[2], ids)))
        if term[0] == "goto":
            t = ".goto %d" % labels[term[1]]
        elif term[0] == "br":
            t = ".br %s %d %d" % (expr(term[1], ids), labels[term[2]], labels[term[3]])
        elif term[0] == "ret":
            t = ".ret none" if term[1] is None else ".ret (some %s)" % expr(term[1], ids)
        else:
            t = ".trap %s %d" % ('"' + str(term[1]).replace('"', "'") + '"', term[2] or 0)
        rows.append("  | %d => some ⟨[%s], %s⟩" % (labels[label], ", ".join(body), t))
    rows.append("  | _ => none")
    return rows, ids, names, reached


def concrete_run(fn, tag, args):
    """A Lean command that prints the outcome of the function on concrete arguments."""
    cells = ["if v = %d then %s" % (i, (".bool %s" % str(bool(a)).lower()) if ty.kind == "bool" else ".int (%d)" % a)
             for i, ((_, ty), a) in enumerate(zip(fn.params, args))]
    _, ids, names, reached = program(fn, tag)
    cells += ["if v = %d then .bool false" % ids[n] for n in names[len(fn.params):] if fn.vars[n].kind == "bool"]
    return "#eval run %s_prog %d 0 (fun v => %s)" % (tag, reached + 1, " else ".join(cells + [".int 0"]))


def theorem(fn, spec, tag):
    """Lean source for one function and its theorem, or Outside."""
    if spec.raises:
        raise Outside("a raises clause")
    rows, ids, names, reached = program(fn, tag)
    binders, hyps, cells = [], [], []
    for i, (p, ty) in enumerate(fn.params):
        if ty.kind == "bool":
            binders.append("(x%d : Bool)" % i)
            cells.append("if v = %d then .bool x%d" % (i, i))
        else:
            binders.append("(x%d : Int)" % i)
            cells.append("if v = %d then .int x%d" % (i, i))
            if ty.kind == "bv":
                hyps.append("(%d) ≤ x%d ∧ x%d ≤ (%d)" % (ty.lo, i, i, ty.hi))
    for n in names[len(fn.params):]:
        if fn.vars[n].kind == "bool":
            cells.append("if v = %d then .bool false" % ids[n])
    env = "(fun v => %s)" % " else ".join(cells + [".int 0"])
    rows.append("def %s_env %s : Env := %s" % (tag, " ".join(binders), env))
    app = "(%s_env %s)" % (tag, " ".join("x%d" % i for i in range(len(fn.params))))
    hyps += ["holds %s %s" % (app, expr(e, ids)) for _, e in spec.requires]
    start = "run %s_prog %d 0 %s" % (tag, reached + 1, app)
    if fn.ret.kind == "void":
        if spec.ensures:
            raise Outside("an ensures clause on a function without a result")
        goal = "%s = .ret none" % start
    else:
        ctor = ".bool" if fn.ret.kind == "bool" else ".int"
        post = ["holds (%s.set %d (%s r)) %s" % (app, ids["$result"], ctor, expr(e, ids)) for _, e in spec.ensures]
        if fn.ret.kind == "bv":
            post.append("(%d) ≤ r ∧ r ≤ (%d)" % (fn.ret.lo, fn.ret.hi))
        goal = "∃ r, %s" % " ∧ ".join(["%s = .ret (some (%s r))" % (start, ctor)] + post)
    rows.append("theorem %s_checked %s%s :\n    %s := by" % (
        tag, " ".join(binders), "".join("\n    (h%d : %s)" % (i, h) for i, h in enumerate(hyps)), goal))
    rows.append(SCRIPT % ("%s_prog, %s_env" % (tag, tag)))
    rows.append("#print axioms %s_checked" % tag)
    return "\n".join(rows) + "\n"


def recheck(text, lang, specs=None, timeout=120):
    """{function: {"lean": "kernel_checked" | "not_rechecked", "reason": ...}} for every
    function of the source. Only a function the engine itself proves is worth asking about;
    the caller decides that."""
    lean = find_lean()
    module, unsupported, order = api.lower_module(text, lang)
    with open(IR_FILE, encoding="utf-8") as fh:
        out, parts, spans = {}, [fh.read(), "open AnyProof\n"], []
    line = sum(p.count("\n") for p in parts)
    for k, name in enumerate(order):
        if name not in module:
            out[name] = {"lean": "not_rechecked", "reason": "the function is not lowered"}
            continue
        try:
            src = theorem(module[name], api.build_spec(module[name], (specs or {}).get(name)), "f%d" % k)
        except Outside as e:
            out[name] = {"lean": "not_rechecked", "reason": "outside the Lean fragment: %s" % e}
            continue
        except Exception as e:      # a clause that does not parse, for one
            out[name] = {"lean": "not_rechecked", "reason": str(e)}
            continue
        spans.append((name, "f%d" % k, line + 1, line + src.count("\n")))
        parts.append(src)
        line += src.count("\n")
    if not spans:
        return out
    if not lean:
        for name, _, _, _ in spans:
            out[name] = {"lean": "not_rechecked", "reason": "Lean is not installed"}
        return out
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Check.lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write("".join(parts))
        try:
            r = procs.call([lean, path], capture_output=True, text=True, timeout=timeout)
            log = r.stdout + r.stderr
        except (OSError, subprocess.TimeoutExpired) as e:
            for name, _, _, _ in spans:
                out[name] = {"lean": "not_rechecked", "reason": "Lean did not finish: %s" % type(e).__name__}
            return out
    errors = [int(n) for n in re.findall(r"Check\.lean:(\d+):\d+: error", log)]
    for name, tag, lo, hi in spans:
        m = re.search(r"'%s_checked' depends on axioms: \[([^\]]*)\]" % tag, log)
        plain = re.search(r"'%s_checked' does not depend on any axioms" % tag, log)
        axioms = set(a.strip() for a in m.group(1).split(",")) if m else set()
        if any(lo <= n <= hi for n in errors) or not (m or plain) or not axioms <= ALLOWED_AXIOMS:
            out[name] = {"lean": "not_rechecked", "reason": "Lean did not accept the proof script"}
        else:
            out[name] = {"lean": "kernel_checked", "axioms": sorted(axioms),
                         "claim": "for every input in the parameter types that meets the requires clauses, the "
                                  "lowered function returns without a trap and every ensures clause holds",
                         "trusted": "the source parser, the lowering to AIR, the Lean export, the Lean "
                                    "definition of AIR and Lean's kernel"}
    return out
