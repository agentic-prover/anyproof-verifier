"""KeY: deductive proof of one Java method against its written contract.

The contract is printed as a JML `normal_behavior` contract above the method in a copy of the file
and KeY is run in batch mode on that one contract. What is fixed here, each point settled by
experiment with KeY 3.0.0:

* Integers. KeY's default (`intRules:arithmeticSemanticsIgnoringOF`) treats `int` as unbounded and
  proves `x + 1 > x`; a proof under it says nothing about Java. The problem file selects
  `intRules:javaSemantics` (operations wrap as in Java), and the saved proof is read back to
  confirm that this is the option the proof was made under. Clause arithmetic is mathematical:
  every integer term of a clause is cast to JML's `\\bigint`.
* No assumption beyond `requires`, except that array arguments are not null (AnyProof's meaning
  for Java, written into the contract as `requires a != null`). Every type in the file is marked
  `nullable_by_default`, so KeY adds no non-null assumption of its own about fields. A file that already has
  JML is refused: its invariants and contracts would be assumed without having been proved.
* Calls and loops are expanded (`METHOD_EXPAND`, `LOOP_EXPAND`): no contract of another method and
  no loop invariant is ever used, and KeY's statistics are read to confirm zero applications of
  either. A loop without a constant bound therefore stays open, and so does a call into the
  library, whose methods have no bodies here.
* `normal_behavior` is total correctness: the method returns, throws nothing, and every ensures
  clause holds. A contract with `raises` clauses is not stated.
* An index in an ensures clause must be in range where the clause evaluates it; that is added
  as its own ensures clause, since KeY gives an out-of-range element an arbitrary value.

A closed proof is `tool_proved`. Anything else (open goals, time limit, a file KeY cannot load)
is `inconclusive`: in batch mode KeY gives no counterexample.
"""
import ast
import glob
import os
import re
import shutil
import subprocess
import tempfile

from .. import procs, backends
from .. import langtest

INT_TYPES = {"int": 32, "long": 64, "short": 16, "byte": 8}
JML_MARK = re.compile(r"(?://|/\*)(?:[+-]\w+)*@")
SETTINGS = r"""\settings {
    "Choice" : {
        "JavaCard" : "JavaCard:off",
        "Strings" : "Strings:on",
        "assertions" : "assertions:safe",
        "bigint" : "bigint:on",
        "finalFields" : "finalFields:immutable",
        "floatRules" : "floatRules:strictfpOnly",
        "initialisation" : "initialisation:disableStaticInitialisation",
        "intRules" : "intRules:javaSemantics",
        "integerSimplificationRules" : "integerSimplificationRules:full",
        "javaLoopTreatment" : "javaLoopTreatment:efficient",
        "mergeGenerateIsWeakeningGoal" : "mergeGenerateIsWeakeningGoal:off",
        "methodExpansion" : "methodExpansion:modularOnly",
        "modelFields" : "modelFields:treatAsAxiom",
        "moreSeqRules" : "moreSeqRules:off",
        "permissions" : "permissions:off",
        "programRules" : "programRules:Java",
        "reach" : "reach:on",
        "runtimeExceptions" : "runtimeExceptions:ban",
        "sequences" : "sequences:on",
        "soundDefaultContracts" : "soundDefaultContracts:on"
    },
    "Strategy" : {
        "ActiveStrategy" : "Modular JavaDL Strategy",
        "MaximumNumberOfAutomaticApplications" : %d,
        "Timeout" : %d,
        "options" : {
            "AUTO_INDUCTION_OPTIONS_KEY" : "AUTO_INDUCTION_OFF",
            "BLOCK_OPTIONS_KEY" : "BLOCK_EXPAND",
            "CLASS_AXIOM_OPTIONS_KEY" : "CLASS_AXIOM_FREE",
            "DEP_OPTIONS_KEY" : "DEP_OFF",
            "LOOP_OPTIONS_KEY" : "LOOP_EXPAND",
            "METHOD_OPTIONS_KEY" : "METHOD_EXPAND",
            "MPS_OPTIONS_KEY" : "MPS_MERGE",
            "NON_LIN_ARITH_OPTIONS_KEY" : "NON_LIN_ARITH_DEF_OPS",
            "OSS_OPTIONS_KEY" : "OSS_ON",
            "QUANTIFIERS_OPTIONS_KEY" : "QUANTIFIERS_NON_SPLITTING_WITH_PROGS",
            "QUERYAXIOM_OPTIONS_KEY" : "QUERYAXIOM_ON",
            "QUERY_NEW_OPTIONS_KEY" : "QUERY_OFF",
            "SPLITTING_OPTIONS_KEY" : "SPLITTING_DELAYED",
            "STOPMODE_OPTIONS_KEY" : "STOPMODE_DEFAULT",
            "USER_TACLETS_OPTIONS_KEY1" : "USER_TACLETS_OFF",
            "USER_TACLETS_OPTIONS_KEY2" : "USER_TACLETS_OFF",
            "USER_TACLETS_OPTIONS_KEY3" : "USER_TACLETS_OFF",
            "VBT_PHASE" : "VBT_SYM_EX"
        }
    }
}
"""
# statistics KeY writes for the proof: each of these must be zero in a proof that is reported
ZERO = ("open goals", "Interactive steps", "SMT solver apps", "Dependency Contract apps",
        "Operation Contract apps", "Block/Loop Contract apps", "Loop invariant apps")


class Unstated(Exception):
    """The contract, or the method, cannot be put to KeY exactly."""


def kind_of(type_text):
    """int, bool, list:int or list:bool for a declared Java type, else None."""
    t = re.sub(r"\s+", "", type_text or "")
    if t == "boolean":
        return "bool"
    if t in INT_TYPES:
        return "int"
    if t.endswith("[]") and "[" not in t[:-2]:
        inner = kind_of(t[:-2])
        return "list:" + inner if inner in ("int", "bool") else None
    return None


def layout(text):
    """The methods of a Java source: name -> list of {node facts}; plus package, the top-level type
    declarations and whether a static initialiser or a computed static field is present."""
    from .. import front_ts
    raw = text.encode()
    root = front_ts.parser("java").parse(raw).root_node
    info = {"package": "", "methods": {}, "tops": [], "static_code": False, "error": root.has_error, "words": []}
    types = ("class_declaration", "interface_declaration", "enum_declaration", "record_declaration")

    def mods(node):
        m = next((c for c in node.children if c.type == "modifiers"), None)
        return m.text.decode() if m is not None else ""

    def walk(node, chain):
        for c in node.children:
            if c.type == "package_declaration":
                info["package"] = "".join(x.text.decode() for x in c.children
                                          if x.type in ("scoped_identifier", "identifier"))
            if c.type in types:
                name = c.child_by_field_name("name").text.decode()
                word = next((x for x in c.children if x.type in ("class", "interface", "enum")), None)
                info["words"].append(word.start_byte if word is not None else None)
                if not chain:
                    info["tops"].append({"name": name, "start": c.start_byte, "kind": c.type,
                                         "public": bool(re.search(r"\bpublic\b", mods(c)))})
                walk(c, chain + [(name, c.type, c.child_by_field_name("type_parameters") is not None)])
                continue
            if c.type == "static_initializer":
                info["static_code"] = True
            if c.type == "field_declaration" and re.search(r"\bstatic\b", mods(c)):
                for d in c.children:
                    v = d.child_by_field_name("value") if d.type == "variable_declarator" else None
                    if v is not None and not re.fullmatch(r"-?\s*[\w.]+|\"(?:[^\"\\]|\\.)*\"|'(?:[^'\\]|\\.)'",
                                                          v.text.decode().strip()):
                        info["static_code"] = True      # an initialiser that runs code
            if c.type == "method_declaration" and chain:
                params, plain = [], True
                for p in c.child_by_field_name("parameters").children:
                    if p.type == "formal_parameter":
                        ty = p.child_by_field_name("type").text.decode()
                        dims = p.child_by_field_name("dimensions")
                        params.append((p.child_by_field_name("name").text.decode(),
                                       ty + (dims.text.decode() if dims is not None else "")))
                    elif p.type not in ("(", ")", ",", "line_comment", "block_comment"):
                        plain = False       # varargs, a receiver parameter
                info["methods"].setdefault(c.child_by_field_name("name").text.decode(), []).append({
                    "chain": chain, "start": c.start_byte, "mods": mods(c), "params": params,
                    "plain": plain and c.child_by_field_name("type_parameters") is None
                    and c.child_by_field_name("dimensions") is None,
                    "ret": c.child_by_field_name("type").text.decode(),
                    "body": c.child_by_field_name("body") is not None})
            walk(c, chain)
    walk(root, [])
    return raw, info


class Jml:
    """Prints a clause of the contract language as a JML expression with the same meaning.
    Integer terms are `\\bigint` terms. `guards` collects, for every array element the clause
    reads, the condition that the index is in range at that point of the evaluation."""

    def __init__(self, kinds, ret, post):
        self.kinds, self.ret, self.post = kinds, ret, post
        self.guards = []

    def clause(self, text):
        t, k = self.go(langtest.clause_tree(text), (), (), False)
        if k != "bool":
            raise Unstated("a clause that is not a condition")
        return t

    def guard(self, cond, ctx, old):
        """Record that `cond` must hold wherever the clause gets as far as evaluating this point.
        A context entry made inside old() is a condition on the entry state."""
        if old:
            cond = "\\old(%s)" % cond
        for c in reversed(ctx):
            was = (lambda t: "\\old(%s)" % t) if c[-1] else (lambda t: t)
            cond = "(%s ==> %s)" % (was(c[1]), cond) if c[0] == "if" else \
                "(\\forall \\bigint %s; %s <= %s && %s < %s; %s)" % (c[1], was(c[2]), c[1], c[1], was(c[3]), cond)
        self.guards.append(cond)

    def want(self, n, kind, bound, ctx, old):
        t, k = self.go(n, bound, ctx, old)
        if k != kind:
            raise Unstated("a term of the wrong kind")
        return t

    def array(self, n, old):
        """(JML text of an array-valued term, element kind)"""
        if isinstance(n, ast.Name) and n.id == "result" and self.post and not old \
                and (self.ret or "").startswith("list:"):
            return "\\result", self.ret[5:]
        if isinstance(n, ast.Name) and self.kinds.get(n.id, "").startswith("list:"):
            return n.id, self.kinds[n.id][5:]
        raise Unstated("an array that is not a parameter or the result")

    def go(self, n, bound, ctx, old=False):
        # old: inside old(), where an element is read in the entry state
        go = lambda x, c=ctx: self.go(x, bound, c, old)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false"), "bool"
            if type(n.value) is int and 0 <= n.value < 2 ** 63:
                return "((\\bigint)%dL)" % n.value, "int"
            raise Unstated("a constant that is not a boolean or an integer below 2**63")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return n.id, "int"
            if n.id == "result":
                if not self.post or old or self.ret not in ("int", "bool"):
                    raise Unstated("result used where it has no value")
                return ("((\\bigint)\\result)" if self.ret == "int" else "\\result"), self.ret
            k = self.kinds.get(n.id)
            if k == "int":
                return "((\\bigint)%s)" % n.id, "int"     # a parameter in a clause is its entry value
            if k == "bool":
                return n.id, "bool"
            raise Unstated("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            conj, parts, inner = isinstance(n.op, ast.And), [], ctx
            for v in n.values:       # evaluated left to right, stopping early
                t = self.want(v, "bool", bound, inner, old)
                parts.append(t)
                inner = inner + (("if", t if conj else "(!%s)" % t, old),)
            return "(%s)" % (" && " if conj else " || ").join(parts), "bool"
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.want(n.operand, "bool", bound, ctx, old), "bool"
            if isinstance(n.op, ast.USub):
                return "(-%s)" % self.want(n.operand, "int", bound, ctx, old), "int"
            raise Unstated("an operator")
        if isinstance(n, ast.BinOp):
            if type(n.op) not in (ast.Add, ast.Sub, ast.Mult):
                raise Unstated("division and remainder are not printed for KeY")
            a, b = self.want(n.left, "int", bound, ctx, old), self.want(n.right, "int", bound, ctx, old)
            return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b), "int"
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for op, (a, ka), (b, kb) in zip(n.ops, terms, terms[1:]):
                if type(op) not in ops or ka != kb or ka not in ("int", "bool") \
                        or (ka == "bool" and type(op) not in (ast.Eq, ast.NotEq)):
                    raise Unstated("a comparison")
                parts.append("(%s %s %s)" % (a, ops[type(op)], b))
            return "(%s)" % " && ".join(parts), "bool"
        if isinstance(n, ast.Subscript):
            arr, elem = self.array(n.value, old)
            i = self.want(n.slice, "int", bound, ctx, old)
            if arr == "\\result":
                self.guard("(\\result != null)", ctx, old)
            self.guard("(((\\bigint)0L) <= %s && %s < ((\\bigint)%s.length))" % (i, i, arr), ctx, old)
            t = "%s[%s]" % (arr, i)
            return ("((\\bigint)%s)" % t if elem == "int" else t), elem
        if isinstance(n, ast.IfExp):
            c = self.want(n.test, "bool", bound, ctx, old)
            (a, ka), (b, kb) = self.go(n.body, bound, ctx + (("if", c, old),), old), \
                self.go(n.orelse, bound, ctx + (("if", "(!%s)" % c, old),), old)
            if ka != kb or ka not in ("int", "bool"):
                raise Unstated("branches of different kinds")
            return "(%s ? %s : %s)" % (c, a, b), ka
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                arr, _ = self.array(a[0], old)
                if arr == "\\result":
                    self.guard("(\\result != null)", ctx, old)
                return "((\\bigint)%s.length)" % arr, "int"
            if f == "old" and len(a) == 1:
                if not self.post or old:
                    raise Unstated("old() outside an ensures clause")
                if any(isinstance(x, ast.Name) and x.id == "result" for x in ast.walk(a[0])):
                    raise Unstated("old(result)")
                t, k = self.go(a[0], bound, ctx, True)
                return "\\old(%s)" % t, k
            if f == "implies" and len(a) == 2:
                p = self.want(a[0], "bool", bound, ctx, old)
                return "(%s ==> %s)" % (p, self.go(a[1], bound, ctx + (("if", p, old),), old)[0]), "bool"
            if f in ("abs", "min", "max") and len(a) == (1 if f == "abs" else 2):
                x = [self.want(v, "int", bound, ctx, old) for v in a]
                if f == "abs":
                    return "(%s < ((\\bigint)0L) ? (-%s) : %s)" % (x[0], x[0], x[0]), "int"
                return "(%s %s %s ? %s : %s)" % (x[0], "<=" if f == "min" else ">=", x[1], x[0], x[1]), "int"
            quant = None
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                quant = (a[0].id, a[1], a[2], a[3], f == "forall")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) \
                    and len(a[0].generators) == 1 and not a[0].generators[0].ifs \
                    and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" \
                        and len(g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = g.iter.args[0] if len(g.iter.args) == 2 else ast.Constant(0)
                    quant = (g.target.id, lo, g.iter.args[-1], a[0].elt, f == "all")
            if quant:
                var, lo, hi, body, every = quant
                if var in bound or var in self.kinds or var == "result" or not re.fullmatch(r"[A-Za-z_]\w*", var):
                    raise Unstated("the bound variable %s" % var)
                lo, hi = self.want(lo, "int", bound, ctx, old), self.want(hi, "int", bound, ctx, old)
                cond, k = self.go(body, bound + (var,), ctx + (("all", var, lo, hi, old),), old)
                if k != "bool":
                    raise Unstated("a quantifier over something that is not a condition")
                span = "%s <= %s && %s < %s" % (lo, var, var, hi)
                if every:
                    return "(\\forall \\bigint %s; %s; %s)" % (var, span, cond), "bool"
                return "(\\exists \\bigint %s; %s && %s)" % (var, span, cond), "bool"
        raise Unstated("the form %s" % type(n).__name__)


def contract(spec, method):
    """The JML contract for a method, as text, or Unstated."""
    if set(k for k, v in spec.items() if v) - {"requires", "ensures"}:
        raise Unstated("only requires and ensures clauses are stated for KeY")
    kinds = {}
    for name, ty in method["params"]:
        kinds[name] = kind_of(ty)
        if kinds[name] is None:
            raise Unstated("the parameter %s of type %s" % (name, ty))
    ret = "void" if method["ret"].strip() == "void" else kind_of(method["ret"])
    if ret is None:
        raise Unstated("the result type %s" % method["ret"])
    arrays = [n for n, k in kinds.items() if k.startswith("list:")]
    rows = ["%s != null" % a for a in arrays]
    try:
        for c in spec.get("requires", []):
            m = re.match(r"^\s*separate\((.*)\)\s*$", c)
            if m:
                names = [x.strip() for x in m.group(1).split(",")]
                if len(names) < 2 or any(x not in arrays for x in names) or len(set(names)) != len(names):
                    raise Unstated("separate() of something that is not a pair of array parameters")
                rows += ["%s != %s" % (x, y) for i, x in enumerate(names) for y in names[i + 1:]]
                continue
            rows.append(Jml(kinds, ret, False).clause(c))
        out = []
        for c in spec.get("ensures", []):
            j = Jml(kinds, ret, True)
            t = j.clause(c)
            out += j.guards + [t]
        out = list(dict.fromkeys(out))
    except langtest.Unreadable as e:
        raise Unstated(str(e))
    text = "/*@ public normal_behavior\n"
    text += "".join("  @ requires %s;\n" % r for r in rows)
    text += "".join("  @ ensures %s;\n" % e for e in out)
    return text + "  @*/\n", arrays


class Key(backends.Backend):
    name, langs, method, adapter = "key", ("java",), backends.DEDUCTIVE, True
    trust = ("KeY's model of Java (JavaDL calculus, its taclets and its Java and JML front ends) with Java "
             "integer semantics; the contract as printed in JML by AnyProof, clause arithmetic in \\bigint; "
             "array arguments assumed not null; static initialisers are not modelled (files that have one "
             "are refused); the class is loaded alone, without the rest of its project")
    install = "the key-<version>-exe.jar release from key-project.org under ~/.anyproof/tools/key (needs Java 21+)"
    STEPS = 30000

    def jar(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"),
                                  os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            hits = sorted(glob.glob(os.path.join(base, "key", "key-*-exe.jar")))
            if hits:
                return hits[-1]
        return None

    def detect(self):
        jar = self.jar()
        if not jar or not shutil.which("java"):
            return None
        m = re.search(r"key-(.+)-exe\.jar$", os.path.basename(jar))
        return "KeY %s" % m.group(1)

    def prepare(self, text, func, spec):
        """(annotated source, package, file name, contract name, array parameters), or Unstated."""
        if JML_MARK.search(text):
            raise Unstated("the file already has JML: it would be assumed, not proved")
        raw, info = layout(text)
        found = info["methods"].get(func, [])
        if info["error"] or len(found) != 1:
            raise Unstated("the method is overloaded, missing, or the file does not parse")
        m = found[0]
        if info["static_code"]:
            raise Unstated("a static initialiser, which KeY does not model here")
        if not m["plain"] or not m["body"] or re.search(r"\b(?:abstract|native|synchronized)\b", m["mods"]):
            raise Unstated("not a plain method with a body")
        if re.search(r"\b(?:byte|short|char)\b", text) and re.search(r"[\w\])]\s*(?:\+\+|--)", text):
            raise Unstated("x++ or x-- in a file with byte, short or char, which KeY does not cut to the width")
        if not re.search(r"\bstatic\b", m["mods"]):
            raise Unstated("an instance method: its object's state is not part of the written contract")
        if any(kind != "class_declaration" or generic for _, kind, generic in m["chain"]):
            raise Unstated("a method of an interface, enum, record or generic class")
        jml, arrays = contract(spec, m)
        if None in info["words"]:
            raise Unstated("a record or another type declaration KeY is not given here")
        # nullable_by_default on every type: KeY then assumes nothing about a reference that the
        # contract does not say. It must stand directly before the word `class`: KeY 3.0.0 ignores
        # it without a message when it stands before `public`.
        cuts = [(m["start"], jml)] + [(at, "/*@ nullable_by_default @*/ ") for at in info["words"]]
        for at, add in sorted(cuts, reverse=True):
            raw = raw[:at] + add.encode() + raw[at:]
        top = next((t for t in info["tops"] if t["public"]), info["tops"][0])
        cls = ".".join(([info["package"]] if info["package"] else []) + [c[0] for c in m["chain"]])
        code = {"int": "I", "long": "J", "short": "S", "byte": "B", "boolean": "Z"}
        sig = ",".join("[" + code[t[:-2]] if t.endswith("[]") else t
                       for t in (re.sub(r"\s+", "", t) for _, t in m["params"]))
        name = "%s[%s::%s(%s)].JML normal_behavior operation contract.0" % (cls, cls, func, sig)
        return raw, info["package"], top["name"] + ".java", name, arrays, jml

    def run(self, source, package, file, name, seconds, d):
        src = os.path.join(d, "src", *(package.split(".") if package else []))
        os.makedirs(src)
        os.makedirs(os.path.join(d, "home"))
        with open(os.path.join(src, file), "wb") as fh:
            fh.write(source)
        problem = os.path.join(d, "problem.key")
        with open(problem, "w", encoding="utf-8") as fh:
            fh.write(SETTINGS % (self.STEPS, seconds * 1000))
            fh.write('\\javaSource "src";\n\\chooseContract "%s";\n' % name)
        # its own home folder: the user's stored KeY settings are neither read nor written
        cmd = ["java", "-Djava.awt.headless=true", "-Duser.home=" + os.path.join(d, "home"), "-jar", self.jar(),
               "--auto", "--timeout=%d" % (seconds * 1000), problem]
        r = procs.call(cmd, capture_output=True, text=True, timeout=seconds + 90, cwd=d,
                           stdin=subprocess.DEVNULL)
        stats, proof = {}, ""
        for path in glob.glob(os.path.join(glob.escape(d), "*.csv")):
            with open(path, encoding="utf-8", errors="replace") as fh:
                for row in fh:
                    k, _, v = row.strip().partition(";")
                    stats[k] = v
        saved = os.path.join(d, "problem.auto.proof")
        if os.path.isfile(saved):
            with open(saved, encoding="utf-8", errors="replace") as fh:
                proof = fh.read()
        return r, stats, proof

    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            source, package, file, name, arrays, jml = self.prepare(text, func, spec)
        except (Unstated, langtest.Unreadable, KeyError, AttributeError, ValueError, SyntaxError, IndexError):
            return None          # never check a different claim from the one written
        seconds = int(options.get("timeout", 60))
        with tempfile.TemporaryDirectory() as d:
            try:
                r, stats, proof = self.run(source, package, file, name, seconds, d)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "KeY timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "KeY could not run: %s" % e}
        out = re.sub(r"\x1b\[[0-9;]*m", "", r.stdout + r.stderr)
        m = re.search(r"Number of goals remaining open: (\d+)", out)
        if r.returncode != 0 or m is None:
            why = re.search(r"Proof loading failed\S*\s*(.*)", out)
            tail = (why.group(1) if why and why.group(1).strip() else
                    next((x for x in out.split("\n") if "ERROR" in x or "Exception" in x), "")).strip()
            return {"status": "inconclusive", "translated_contract": jml,
                    "reason": "KeY could not load this file or the contract printed for it: %s" % tail[:200]}
        if int(m.group(1)) != 0 or stats.get("open goals") != "0":
            return {"status": "inconclusive", "translated_contract": jml, "reason":
                    "KeY left %s goals open after %s rule applications (limits: %d applications, %d s); it gives no "
                    "counterexample in batch mode. Loops are unwound and calls expanded, never replaced by an "
                    "invariant or a contract, so a loop without a constant bound stays open"
                    % (m.group(1), stats.get("Total rule apps", "?"), self.STEPS, seconds)}
        # A closed proof counts only if it was made the way this adapter asked for.
        used = [k for k in ZERO if stats.get(k) != "0"]
        if used or '"intRules" : "intRules:javaSemantics"' not in proof or '"contract" : "%s"' % name not in proof \
                or "Proved" not in out:
            return {"status": "inconclusive", "translated_contract": jml, "reason":
                    "KeY closed a proof, but not one this adapter accepts (%s)"
                    % (", ".join("%s = %s" % (k, stats.get(k)) for k in used) or
                       "the saved proof does not name Java integer semantics and this contract")}
        return {"status": "tool_proved", "terminates": True, "translated_contract": jml, "reason":
                "KeY closed the proof of the contract as printed in JML: the method returns without an exception "
                "and every ensures clause holds, for all inputs that meet the requires clauses%s; Java integer "
                "semantics (intRules:javaSemantics), calls and loops expanded, no contract or invariant used "
                "(%s rule applications)"
                % (", provided no array argument is null" if arrays else "", stats.get("Total rule apps", "?"))}


BACKEND = Key()
