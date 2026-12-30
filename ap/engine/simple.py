"""Contracts that name a second, simple version of the function: `# ensures: result == simple(xs)`.

The clause is turned into a function of its own, in a copy of the file:

    def f__compared(xs):
        given = list(xs)
        result = f(xs)
        try:
            agrees = result == simple(list(xs))
        except Exception:
            agrees = False
        assert agrees
        return result

which every method reads like any other function, with the rest of f's contract. Its answer is the answer for f: it runs the real
f on the same inputs. An error inside the simple version is a disagreement, never a refused input. Each version gets
its own copy of what can be changed. The simple version is trusted to say what is wanted, as every contract is.
"""
import ast
import builtins
import copy
import hashlib
import os
import re
import tempfile

KNOWN = set(dir(builtins)) | {"old", "forall", "exists", "implies", "result"}
FIXED = {"int", "bool", "str", "float", "bytes", "complex", "None", "Fraction", "Decimal", "Literal", "date", "datetime", "timedelta"}
LISTS, DICTS, SETS = {"list", "List"}, {"dict", "Dict"}, {"set", "Set"}
CAUGHT = {"AssertionError", "Exception", "BaseException"}


class No(Exception):
    """Why a clause is not compared."""


def arrows(text):
    """`a ==> b` as Python; it binds loosest and to the right."""
    depth, quote = 0, None
    for i, c in enumerate(text):
        if quote:
            quote = None if c == quote else quote
        elif c in "\"'":
            quote = c
        elif c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif not depth and text.startswith("==>", i):
            return "((not (%s)) or (%s))" % (text[:i], arrows(text[i + 3:]))
    return text


def tree_of(clause):
    try:
        return ast.parse(arrows(clause).strip(), mode="eval").body
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None


def called(clause, defs):
    """The functions of the file that a clause calls."""
    t = tree_of(clause)
    return [] if t is None else sorted({n.func.id for n in ast.walk(t) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                                        and n.func.id in defs and n.func.id not in KNOWN})


def reached(name, defs):
    """The functions of the file that a function uses, itself included."""
    seen, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo += [x.id for x in ast.walk(defs[n]) if isinstance(x, ast.Name) and x.id in defs]
    return seen


def head(node):
    return node.id if isinstance(node, ast.Name) else node.attr if isinstance(node, ast.Attribute) else str(node.value) if isinstance(node, ast.Constant) else None


def fixed(t):
    """Whether no value of this type can be changed."""
    if isinstance(t, ast.BinOp) and isinstance(t.op, ast.BitOr):
        return fixed(t.left) and fixed(t.right)
    if isinstance(t, ast.Subscript):
        inner = t.slice.elts if isinstance(t.slice, ast.Tuple) else [t.slice]
        return head(t.value) == "Literal" or head(t.value) in ("tuple", "Tuple", "Optional", "Union", "frozenset", "FrozenSet") and all(
            isinstance(x, ast.Constant) and x.value is Ellipsis or fixed(x) for x in inner)
    return head(t) in FIXED


def copied(t, e, depth=0):
    """An expression for a copy of `e`, a value of type `t`, that shares nothing that can be changed."""
    if t is not None and fixed(t):
        return e
    if isinstance(t, ast.Subscript):
        kind, inner, v = head(t.value), t.slice.elts if isinstance(t.slice, ast.Tuple) else [t.slice], "v%d" % depth
        if kind in LISTS and len(inner) == 1:
            return "list(%s)" % e if fixed(inner[0]) else "[%s for %s in %s]" % (copied(inner[0], v, depth + 1), v, e)
        if kind in SETS and len(inner) == 1 and fixed(inner[0]):
            return "set(%s)" % e
        if kind in DICTS and len(inner) == 2 and fixed(inner[0]):
            return "dict(%s)" % e if fixed(inner[1]) else "{k%d: %s for k%d, %s in %s.items()}" % (depth, copied(inner[1], v, depth + 1), depth, v, e)
        if kind in ("tuple", "Tuple") and not any(isinstance(x, ast.Constant) and x.value is Ellipsis for x in inner):
            return "(%s,)" % ", ".join(copied(x, "%s[%d]" % (e, i), depth + 1) for i, x in enumerate(inner))
    return "_copied(%s)" % e


class Written(ast.NodeTransformer):
    """The clause over the variables of the comparing function."""

    def __init__(self, params, returns, defs):
        self.params, self.returns, self.defs, self.inside, self.bound = params, returns, defs, 0, set()

    def visit_Call(self, n):
        name = n.func.id if isinstance(n.func, ast.Name) else None
        if name == "old" and len(n.args) == 1:
            return self.renamed(n.args[0])
        if name == "implies" and len(n.args) == 2:
            a, b = map(self.visit, n.args)
            return ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), a), b])
        if name in ("forall", "exists"):
            raise No("%s(...) beside a second version; write all(...) or any(...)" % name)
        if name in self.defs and name not in KNOWN:
            if n.keywords or any(isinstance(a, ast.Starred) for a in n.args):
                raise No("the call of %s names its arguments" % name)
            self.inside += 1
            out = ast.Call(n.func, [self.visit(a) for a in n.args], [])
            self.inside -= 1
            return out
        return self.generic_visit(n)

    def renamed(self, e):
        """old(e): the values before the call."""
        kept, self.old = getattr(self, "old", False), True
        out = self.visit(e)
        self.old = kept
        return out

    def visit_Name(self, n):
        if n.id in self.bound or n.id not in self.params and n.id != "result":
            return n
        if n.id == "result":
            if getattr(self, "old", False):
                raise No("old(...) of the result")
            return ast.parse(copied(self.returns, "result"), mode="eval").body if self.inside else n
        t = self.params[n.id]
        name = "given_" + n.id if getattr(self, "old", False) and not fixed(t) else n.id
        return ast.parse(copied(t, name), mode="eval").body if self.inside else ast.Name(name, ast.Load())

    def comprehension(self, n):
        mine = {x.id for g in n.generators for x in ast.walk(g.target) if isinstance(x, ast.Name)}
        if mine & (set(self.params) | {"result"}):
            raise No("a loop variable of the clause has the name of a parameter")
        kept, self.bound = self.bound, self.bound | mine
        out = self.generic_visit(n)
        self.bound = kept
        return out

    visit_ListComp = visit_SetComp = visit_GeneratorExp = visit_DictComp = comprehension

    def visit_Lambda(self, n):
        raise No("a lambda in the clause")

    visit_NamedExpr = visit_Await = visit_Yield = visit_YieldFrom = visit_Lambda


def compared(tree, defs, name, spec, clauses, new):
    """The source of the comparing function."""
    f = defs[name]
    a = f.args
    if isinstance(f, ast.AsyncFunctionDef) or a.vararg or a.kwarg or a.kwonlyargs or any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in ast.walk(f)):
        raise No("%s is not a plain function with a fixed list of parameters" % name)
    if f.decorator_list:
        raise No("%s has a decorator" % name)
    params = {x.arg: x.annotation for x in a.posonlyargs + a.args}
    if any(t is None for t in params.values()):
        raise No("a parameter of %s has no declared type" % name)
    if set(params) & set(defs):
        raise No("a parameter of %s has the name of a function" % name)
    if set(params) & {"result", "agrees"} or any(p.startswith("given_") for p in params):
        raise No("a parameter of %s has a name that the comparison uses itself" % name)
    if {k.split(":", 1)[-1] for k in (spec.get("raises") or {})} & CAUGHT:
        raise No("the contract allows an AssertionError, which is how a difference is reported")
    body = []
    for g in sorted({g for c in clauses for g in called(c, defs)}):
        if name in reached(g, defs):
            raise No("%s itself uses %s, so comparing them would say nothing" % (g, name) if g != name else "it compares %s with itself" % name)
        if isinstance(defs[g], ast.AsyncFunctionDef) or any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in ast.walk(defs[g])):
            raise No("%s is not a plain function" % g)
    for n in {n for g in reached(name, defs) | {x for c in clauses for x in called(c, defs)} for n in reached(g, defs)}:
        for x in ast.walk(defs[n]):
            if isinstance(x, ast.Raise) and x.exc is not None and head(x.exc.func if isinstance(x.exc, ast.Call) else x.exc) in CAUGHT:
                raise No("%s raises %s on purpose, which cannot be told from a difference" % (n, ast.unparse(x.exc)[:60]))
    writer = Written(params, f.returns, defs)
    texts = [ast.unparse(writer.visit(copy.deepcopy(tree_of(c)))) for c in clauses]
    if f.returns is not None and head(f.returns) == "float":        # NaN is not equal to itself, but two versions that both give it agree
        for i, c in enumerate(clauses):
            t = tree_of(c)
            if isinstance(t, ast.Compare) and len(t.ops) == 1 and isinstance(t.ops[0], ast.Eq):
                a, b = (ast.unparse(writer.visit(copy.deepcopy(x))) for x in (t.left, t.comparators[0]))
                texts[i] = "%s or (%s != %s and %s != %s)" % (texts[i], a, a, b, b)
    for p, t in params.items():
        if any(re.search(r"\bgiven_%s\b" % re.escape(p), x) for x in texts):
            body.append("given_%s = %s" % (p, copied(t, p)))
    body.append("result = %s(%s)" % (name, ", ".join(params)))
    for x in texts:
        body += ["try:", "    agrees = " + x, "except Exception:", "    agrees = False", "assert agrees"]
    body.append("return result")
    shape = copy.deepcopy(f)
    shape.name, shape.decorator_list = new, []
    shape.body = ast.parse("def x():\n" + "\n".join("    " + b for b in body)).body[0].body
    doc = ast.get_docstring(f) or ""        # its examples are good inputs
    told = [re.sub(r"\b%s\(" % re.escape(name), new + "(", x) for x in re.findall(r"^\s*(>>> .*)$", doc, re.M)] + sorted(
        {a or b for a, b in re.findall(r"(\"[^\"\n]{1,60}\")|('[^'\n]{1,60}')", doc)})
    if told:
        shape.body.insert(0, ast.Expr(ast.Constant("Examples.\n\n" + "\n".join(told) + "\n")))
    return ast.unparse(shape)


def digest(name, defs):
    """What the simple version is, for the contract lock: changing it changes the contract."""
    return hashlib.sha256("\n".join(ast.dump(defs[n]) for n in sorted(reached(name, defs))).encode()).hexdigest()[:12]


class Plan:
    def __init__(self):
        self.text, self.specs, self.made, self.refused, self.notes, self.sources, self.meant = None, {}, {}, {}, {}, {}, {}


def plan(text, specs, path):
    """What to check in place of the file, or None when no contract calls a function of the file."""
    if not any("(" in c for s in specs.values() for c in s.get("ensures", [])):
        return None
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    found = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    defs = {n.name: n for n in found}
    out, added = Plan(), []
    for name, spec in specs.items():
        mine = [c for c in spec.get("ensures", []) if called(c, defs)]
        if not mine or name not in defs:
            continue
        out.sources[name] = {g: digest(g, defs) for c in mine for g in called(c, defs)}
        try:
            if len(found) != len(defs):
                raise No("the file defines a function twice")
            from . import universal
            if universal.local_imports(tree, path):
                raise No("the file imports other files of the project")
            new = name + "__compared"
            while new in text:
                new += "_"
            added.append(compared(tree, defs, name, spec, mine, new))
        except No as e:
            out.refused[name] = (mine, str(e))
            continue
        except RecursionError:
            out.refused[name] = (mine, "the clause is nested too deep")
            continue
        rest = [c for c in spec["ensures"] if c not in mine]
        out.specs[name] = dict(spec, ensures=rest)
        # a contract without an ensures clause is reported as "nothing about the result was checked"
        out.specs[new] = dict(spec, ensures=rest or ["1 == 1"])
        if not spec.get("raises"):
            # what the function raises on purpose is no difference, as without the comparison; errors by accident are found where the function is checked alone
            meant = {head(x.exc.func if isinstance(x.exc, ast.Call) else x.exc) for x in ast.walk(defs[name]) if isinstance(x, ast.Raise) and x.exc is not None} - {None}
            if meant:
                out.specs[new]["raises"] = {"raise:" + k: "True" for k in sorted(meant)}
                out.meant[name] = ", ".join(sorted(meant))
        out.made[name] = (new, mine, head(defs[name].returns) == "float" if defs[name].returns is not None else False)
        used = {g for c in mine for g in called(c, defs)}
        if used & reached(name, defs):
            out.notes[name] = "%s calls %s itself, so this comparison says little" % (name, " and ".join(sorted(used & reached(name, defs))))
        elif any([ast.dump(x) for x in plain(defs[g])] == [ast.dump(x) for x in plain(defs[name])] for g in used):
            out.notes[name] = "the simple version is the same code, so this comparison says little"
        else:
            both = sorted((reached(name, defs) & {h for g in used for h in reached(g, defs)}) - {name})
            if both:
                out.notes[name] = "both versions use %s, so a fault in there is not seen by the comparison" % " and ".join(both)
    if not out.made and not out.refused:
        return None
    if added:
        more = "\n\nfrom copy import deepcopy as _copied\n" if any("_copied(" in x for x in added) else "\n"
        out.text = struck(text, tree, defs, out.made).rstrip("\n") + "\n" + more + "\n\n" + "\n\n\n".join(added) + "\n"
    return out


def struck(text, tree, defs, names):
    """The text without the clauses that are compared, on the same lines: a proof of a caller must not lean on them."""
    from . import project, unread
    lines, inside = text.split("\n"), unread.docstrings(text)
    for name in names:
        at, rows = defs[name].lineno, []
        i = at - 2
        while i >= 0 and project.LEAD.match(lines[i]):
            rows.append(i)
            i -= 1
        for i in rows + [k - 1 for k, _ in inside.get(at, ())]:
            left = []
            for k, part in enumerate(unread.pieces(lines[i])):
                if re.search(r"\bensures\s*:", part, re.I) and any(re.search(r"\b%s\s*\(" % re.escape(g), part) for g in defs):
                    # the first part keeps its comment sign, a later one goes, and a docstring keeps its end
                    part = re.sub(r"(?i)\bensures\s*:", "compared -", part, count=1) if not k else "".join(re.findall(r"(?:\"\"\"|\'\'\')\s*$", part))
                left.append(part)
            lines[i] = " ".join(x for x in left if x)
    return "\n".join(lines)


def plain(f):
    b = f.body
    return b[1:] if len(b) > 1 and isinstance(b[0], ast.Expr) and isinstance(b[0].value, ast.Constant) else b


def renamed(x, new, name):
    if isinstance(x, str):
        return x.replace(new, name)
    if isinstance(x, dict):
        return {k: renamed(v, new, name) for k, v in x.items()}
    return [renamed(v, new, name) for v in x] if isinstance(x, (list, tuple)) else x


def returned(text, name, inputs):
    """What a function does on one input, in words, or None."""
    from . import testing
    got = testing.confirm(text, "python", name, {"ensures": ["1 == 2"]}, inputs)
    return got["outcome"] if got else None


def explained(text, name, mine, item):
    """A failure of the comparing function, told about the two functions a person wrote."""
    item = {k: v for k, v in item.items() if k != "line"}
    if "AssertionError" not in str(item.get("outcome")) or not isinstance(item.get("inputs"), dict):
        return item
    tree = ast.parse(text)
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    real = returned(text, name, item["inputs"])
    if real is not None and not str(real).startswith("returns"):
        return dict(item, outcome=real)             # the function failed by itself
    said, params, open_ = [], {a.arg for a in defs[name].args.posonlyargs + defs[name].args.args}, real is None
    for c in mine:
        for call in ast.walk(tree_of(c)):
            if isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id in called(c, defs):
                shape = copy.deepcopy(defs[name])
                shape.name, shape.returns = "peek__", None
                free = {n.id for n in ast.walk(ast.Tuple(call.args, ast.Load())) if isinstance(n, ast.Name)} - {"old"}
                if not free <= params:
                    continue
                shape.body = [ast.Return(Written({p: ast.Name("int") for p in params}, None, {}).visit(copy.deepcopy(call)))]
                other = returned(text + "\n\n" + ast.unparse(ast.fix_missing_locations(shape)) + "\n", "peek__", item["inputs"])
                open_ = open_ or other is None
                if other is not None:
                    said.append("%s %s" % (call.func.id, other if str(other).startswith("returns") else "fails with " + str(other)))
    return dict(item, open=open_, outcome="%s%s" % (real or "gives another result", "; " + ", ".join(sorted(set(said))) if said else ""), clause=" and ".join(mine))


def merged(report, p, text):
    """The report about the file as it was written."""
    by = {f["name"]: f for f in report.get("functions", [])}
    hidden = {new for new, _, _ in p.made.values()}
    last, out = text.count("\n") + 1, []
    for f in report.get("functions", []):
        if f["name"] in hidden:
            continue
        if f["name"] in p.made:
            new, mine, nan = p.made[f["name"]]
            f = answer(f, by.get(new), new, mine, nan, text, last)
            if f["name"] in p.meant and isinstance(f.get("reason"), str):
                f["reason"] = f["reason"].replace("Each declared exception is raised only under its stated condition", "Exceptions the source raises on purpose are its stated behaviour, not failures: " + p.meant[f["name"]])
        if f["name"] in p.notes:
            f["contract_note"] = "; ".join(filter(None, [f.get("contract_note"), p.notes[f["name"]]]))
        out.append(f)
    report["functions"] = out
    return report


def answer(own, both, new, mine, nan, text, last):
    name, said = own["name"], " and ".join("'%s'" % c for c in mine)
    if own["status"] in ("counterexample_confirmed", "invalid_specification", "vacuous"):
        return own
    if both is None or both["status"] in ("unsupported", "inconclusive"):
        why = renamed((both or {}).get("reason") or "no answer", new, name)
        proved = own["status"] in ("paths_proved", "tool_proved", "bounded_proof", "partly_proved")
        return dict(own, status="partly_proved" if proved else "inconclusive", status_without_it=own["status"],
                    unchecked_clauses=list(own.get("unchecked_clauses") or []) + ["ensures: " + c for c in mine],
                    reason="%s was not decided (%s). Without it: %s" % (said, why[:300].rstrip("."), own.get("reason") or own["status"]))
    f = dict(renamed(both, new, name), name=name, line=own.get("line"), compared=mine)
    u = f["universal"] = dict(f.get("universal") or {})
    u.pop("weak_contract", None)            # said about a function whose body no longer compares anything
    u.pop("cases", None)
    if (own.get("universal") or {}).get("cases") and f["status"] == "paths_proved":
        u["cases"] = own["universal"]["cases"]
    if u.get("failures"):
        u["failures"] = [explained(text, name, mine, x) for x in u["failures"]]
        if f["status"] == "counterexample_confirmed" and all(x.pop("open", False) for x in u["failures"]):
            f["status"] = u["status"] = "potential_counterexample"      # one of the two gave no answer when it was run by itself
            f["reason"] = "the comparison failed, but the two versions could not be run one by one on that input to show it"
    for x in (f.get("backend") or {}).get("failures") or []:
        if isinstance(x, dict) and (x.get("line") or 0) > last:
            x.pop("line")
            x["what"] = "%s may be false" % said if "assert" in str(x.get("what")).lower() else x.get("what")
    if f["status"] != "counterexample_confirmed":
        f["reason"] = "%s. This includes %s: the real function and the simple version were both run or read, on the same inputs%s" % ((f.get("reason") or "").rstrip("."), said, "; not-a-number counts as equal to itself" if nan else "")
    return f


def check(ask, name, p, text):
    """`ask` checks a file of a folder. The copy lies in a folder of its own, under the same file name."""
    with tempfile.TemporaryDirectory(prefix="anyproof-") as d:
        d = os.path.realpath(d)
        file = os.path.basename(name)
        with open(os.path.join(d, file), "w", encoding="utf-8", newline="") as fh:
            fh.write(p.text)
        return merged(renamed(ask(d, file, p.specs), d + os.sep, ""), p, text)
