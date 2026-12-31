"""VerCors: a deductive proof of a C function or a static Java method, modular and with written loop invariants.

VerCors turns the program and its annotations into Viper's language and proves them with Silicon and Z3. The
plug-in prints the annotations from the AnyProof contract: `requires` and `ensures` in front of the function and
at each loop a `loop_invariant` taken from the `// invariant:` comments directly above it. An invariant is
checked by VerCors, never assumed. Clause terms are VerCors's integers, which are mathematical, with `/` and `%`
that truncate; the contract's floor division is printed with those.

C. VerCors is run with `--check-integer-bounds --target x86_64-linux-gnu`: signed operations are checked to stay in
range (but not a negation, which is sent as `0 - x`, and not a remainder, which needs a positive constant divisor), unsigned ones wrap, conversions are those of C, and a conversion to a signed type that could lose the value
is refused by VerCors itself. Only the function and the functions it calls are sent, without any comment of the
file, because VerCors believes an annotation such as `//@ assume false;`. A function that is called needs a contract
written in the file and is proved in the same run.

Java. VerCors 2.4.0 has no such check for Java: it proves `result > x` for `x + 1`, and `result == x` for
`(short) x`. The method is therefore not sent as it stands. It is written out again from its syntax tree with every
`+ - * /`, negation, ++, compound assignment and narrowing cast as a call of a small pure function whose
`requires` says that the exact result fits the type. VerCors has to prove that at every use, so in a proof no
operation wraps and the mathematical value is Java's value. A method that relies on wrap-around is not proved. A
`throw` becomes an assertion that it is never reached.

Refused (None): anything outside a small list of constructs: other types than fixed-width integers and bool, arrays
and pointers, globals and fields, shifts and bitwise operators, assignments inside expressions, backward goto,
C locals without an initial value, do loops, calls of code that is not in the file, and in Java any call.

Termination. The first attempt adds `decreases` with a measure read off each loop's condition; VerCors checks it.
When only the attempt without it succeeds, the proof covers the calls that return.

Not vacuous. The requires clauses must have a solution (found with the z3 module), and VerCors must report that
`ensures false` fails for the function and for each function it calls.
A failed proof is `inconclusive`, never a counterexample.
"""
import os
import re
import signal
import subprocess
import tempfile
import threading

from .. import procs, backends, translate
from . import saw, ultimate, verifast

SECONDS = 120       # wall-clock limit of one VerCors run (a small function takes about 10)
TARGET = ["--check-integer-bounds", "--target", "x86_64-linux-gnu"]
No = translate.Untranslatable

# words of VerCors's annotation language: a variable of that name would mean something else in a clause
WORDS = set("""inline assert package class kernel barrier invariant constructor run vec par and parallel sequential block
lock unlock wait notify fork join this null current_thread global local unfolding in new id resource process frac zfrac ref
rational seq set bag pointer map option either tuple type any nothing pure thread_local with then given yields axiom model adt
modifies accessible requires ensures context_everywhere context loop_invariant kernel_invariant lock_invariant signals
decreases apply fold unfold open close assume inhale exhale label refute witness ghost send to recv from transfer
csl_subject spec_ignore action atomic Reducible AddsTo APerm ArrayPerm Contribution held HPerm idle perm Perm PointsTo
running Some Left Right Value none None write read empty result old forall exists let sum product length instanceof typeof
unique polarity trigger string char integer cache extract frame main bool_t string_t Unit""".split())

BITS = {"byte": 8, "short": 16, "int": 32, "long": 64}
C_TYPES = re.compile(r"(?:(?:u?int(?:16|32|64)_t)|bool|(?:(?:signed|unsigned|short|long|int)\s*)+)\Z")
C_NODES = set("""compound_statement declaration init_declarator identifier number_literal true false if_statement else_clause
while_statement for_statement return_statement break_statement continue_statement expression_statement binary_expression
unary_expression parenthesized_expression cast_expression type_descriptor conditional_expression assignment_expression
update_expression call_expression argument_list switch_statement case_statement goto_statement labeled_statement
statement_identifier primitive_type sized_type_specifier type_identifier function_definition function_declarator
parameter_list parameter_declaration storage_class_specifier type_qualifier""".split())
C_OPS = set("+ - * / % < <= > >= == != && || !".split())


def span(bits):
    return -2 ** (bits - 1), 2 ** (bits - 1) - 1


def fits(term, bits):
    low, high = span(bits)
    return "(%d) <= %s && %s <= %d" % (low, term, term, high)


class Clause(verifast.Ghost):
    def boolvar(self, n): return r"\result" if n == "result" else n
    def intvar(self, n): return r"\result" if n == "result" else n
    def integer(self, v): return "(%d)" % v
    def implies(self, a, b): return "(!%s || %s)" % (a, b)


class Invariant(verifast.Invariant):
    integer = Clause.integer


# ------------------------------------------------------------------------------------------------ Java

HELPERS = "".join("""
  /*@ requires %s; ensures \\result == a + b; decreases; @*/
  static /*@ pure @*/ {t} apAdd{n}({t} a, {t} b) {{ return a + b; }}
  /*@ requires %s; ensures \\result == a - b; decreases; @*/
  static /*@ pure @*/ {t} apSub{n}({t} a, {t} b) {{ return a - b; }}
  /*@ requires %s; ensures \\result == a * b; decreases; @*/
  static /*@ pure @*/ {t} apMul{n}({t} a, {t} b) {{ return a * b; }}
  /*@ requires b != 0; requires %s; ensures \\result == a / b; decreases; @*/
  static /*@ pure @*/ {t} apDiv{n}({t} a, {t} b) {{ return a / b; }}
  /*@ requires b != 0; ensures \\result == a %% b; decreases; @*/
  static /*@ pure @*/ {t} apRem{n}({t} a, {t} b) {{ return a %% b; }}""".format(t=t, n=n) % tuple(
    fits(e, n) for e in ("a + b", "a - b", "a * b", "a / b")) for t, n in (("int", 32), ("long", 64))) + "".join("""
  /*@ requires %s; ensures \\result == a; decreases; @*/
  static /*@ pure @*/ %s apTo%d(long a) { return a; }""" % (fits("a", n), t, n) for t, n in BITS.items() if n < 64)


class Java:
    """One static method written out again with checked arithmetic. Raises Untranslatable for the rest."""

    def __init__(self, node, f, clauses, invariants, terminates, false):
        self.f, self.invariants, self.terminates = f, invariants, terminates
        self.text = lambda n: n.text.decode()
        self.words = set(re.findall(r"[A-Za-z_]\w*", self.text(node)))
        self.bools, self.olds = set(), set()
        env = {}
        for (name, ty) in f["params"]:
            env[name] = "boolean" if ty.kind == "bool" else translate.Java.jtype(ty)
        self.ret = "void" if f["ret"].kind == "void" else translate.Java.jtype(f["ret"])
        self.params = dict(env)
        body = self.block(node.child_by_field_name("body"), env)
        req, ens = clauses
        rows = ["  /*@ requires %s; @*/" % fits(n, BITS[t]) for n, t in self.params.items() if t in BITS]
        rows += ["  /*@ requires %s; @*/" % c for c in req]
        rows += ["  /*@ ensures %s; @*/" % c for c in (["false"] if false else ens)]
        rows += ["  /*@ decreases; @*/"] if terminates else []
        rows.append("  static %s %s(%s) {" % (self.ret, f["name"], ", ".join("%s %s" % (t, n) for n, t in self.params.items())))
        rows += ["%s ap_old_%s = %s;" % (self.params[n], n, n) for n in sorted(self.olds)]
        self.program = "class ApUnit {%s\n%s\n%s\n  }\n}\n" % (HELPERS, "\n".join(rows), body)

    # --- expressions: (text, type)
    def expr(self, n, env):
        kind, kids = n.type, [c for c in n.named_children if "comment" not in c.type]
        if kind == "parenthesized_expression":
            return self.expr(kids[0], env)
        if kind in ("true", "false"):
            return kind, "boolean"
        if kind == "identifier":
            if self.text(n) not in env:
                raise No("the name %s, which is not a local variable" % self.text(n))
            return self.text(n), env[self.text(n)]
        if kind.endswith("integer_literal"):
            return self.literal(self.text(n), False)
        if kind == "unary_expression":
            op, arg = self.text(n.child_by_field_name("operator")), n.child_by_field_name("operand")
            if op == "-" and arg.type == "decimal_integer_literal":
                return self.literal(self.text(arg), True)
            a, t = self.expr(arg, env)
            if op == "!" and t == "boolean":
                return "(!%s)" % a, t
            if op in "+-" and t in BITS:
                t = "long" if t == "long" else "int"
                return ("apSub%d(0, %s)" % (BITS[t], a) if op == "-" else a), t
        if kind == "binary_expression":
            op = self.text(n.child_by_field_name("operator"))
            (a, ta), (b, tb) = self.expr(n.child_by_field_name("left"), env), self.expr(n.child_by_field_name("right"), env)
            if ta in BITS and tb in BITS:
                if op in ("<", "<=", ">", ">=", "==", "!="):
                    return "(%s %s %s)" % (a, op, b), "boolean"
                return self.operate(op, a, ta, b, tb)
            if ta == tb == "boolean" and op in ("&&", "||", "==", "!="):
                return "(%s %s %s)" % (a, op, b), "boolean"
        if kind == "ternary_expression":
            (c, tc), (a, ta), (b, tb) = [self.expr(n.child_by_field_name(x), env) for x in ("condition", "consequence", "alternative")]
            if tc == "boolean" and (ta == tb == "boolean" or ta in BITS and tb in BITS):
                return "(%s ? %s : %s)" % (c, a, b), "boolean" if ta == "boolean" else "long" if "long" in (ta, tb) else "int"
        if kind == "cast_expression":
            to = self.text(n.child_by_field_name("type"))
            a, t = self.expr(n.child_by_field_name("value"), env)
            if to in BITS and t in BITS:
                return self.into(to, a, t), to
        raise No("the Java expression %s" % self.text(n)[:40])

    def literal(self, s, minus):
        t = "long" if s[-1] in "lL" else "int"
        s = s.rstrip("lL").replace("_", "").lower()
        if s[:2] in ("0x", "0b") or (s[0] == "0" and len(s) > 1):
            v = int(s, 16) if s[:2] == "0x" else int(s, 2) if s[:2] == "0b" else int(s, 8)
            if v >= 2 ** BITS[t]:
                raise No("a literal that is too large")
            v -= 2 ** BITS[t] if v >= 2 ** (BITS[t] - 1) else 0
        else:
            v = -int(s) if minus else int(s)
        if not span(BITS[t])[0] <= v <= span(BITS[t])[1]:
            raise No("a literal that is too large")
        return "(%d)" % v, t

    def operate(self, op, a, ta, b, tb):
        t = "long" if "long" in (ta, tb) else "int"
        name = {"+": "Add", "-": "Sub", "*": "Mul", "/": "Div", "%": "Rem"}.get(op)
        if not name or ta not in BITS or tb not in BITS:
            raise No("the Java operator %s" % op)
        return "ap%s%d(%s, %s)" % (name, BITS[t], a, b), t

    def into(self, to, a, t):
        """The value as type `to`: checked to fit when the type is narrower."""
        if to == t:
            return a
        if to not in BITS or t not in BITS:
            raise No("a conversion from %s to %s" % (t, to))
        return a if BITS[t] <= BITS[to] else "apTo%d(%s)" % (BITS[to], a)

    # --- statements
    def simple(self, n, env):
        """An assignment, ++ or --, or a declaration, without the semicolon."""
        if n.type == "local_variable_declaration":
            t = self.text(n.child_by_field_name("type"))
            if t not in BITS and t != "boolean":
                raise No("a local variable of type %s" % t)
            out = []
            for d in n.children_by_field_name("declarator"):
                name, value = self.text(d.child_by_field_name("name")), d.child_by_field_name("value")
                if name in env or d.child_by_field_name("dimensions") is not None:
                    raise No("the declaration of %s" % name)
                out.append("%s %s" % (t, name) + (" = %s" % self.into(t, *self.expr(value, env)) if value is not None else ""))
                env[name] = t
                if t == "boolean":
                    self.bools.add(name)
            return "; ".join(out)
        if n.type == "assignment_expression":
            left, op = n.child_by_field_name("left"), self.text(n.child_by_field_name("operator"))
            value, t = self.expr(n.child_by_field_name("right"), env)
        elif n.type == "update_expression":
            left, op, value, t = n.named_children[0], "", "1", "int"
            op = "+=" if any(c.type == "++" for c in n.children) else "-="
        else:
            raise No("the Java statement %s" % self.text(n)[:40])
        name = self.text(left)
        if left.type != "identifier" or name not in env:
            raise No("an assignment to %s" % name[:40])
        if op != "=":
            value, t = self.operate(op[:-1], name, env[name], value, t)
        return "%s = %s" % (name, self.into(env[name], value, t))

    def block(self, n, env):
        if n.type != "block":
            return self.statement(n, dict(env))
        inner = dict(env)
        return "{ %s }" % "\n".join(self.statement(c, inner) for c in n.named_children)

    def loop(self, n, env, cond):
        """The annotations of a loop: the written invariants and that every variable is in the range of its type."""
        rows = [fits(x, BITS[t]) for x, t in env.items() if t in BITS]
        target = Invariant(dict(self.f["params"]), self.f["ret"], self.words, self.bools)
        for c in self.invariants.get(n.start_point[0] + 1, []):
            try:
                rows.append(target.clause(c))
            except (No, SyntaxError, ValueError):
                pass                        # a hint that is left out can only lose the proof
        self.olds |= target.olds
        size = verifast.measure(cond) if self.terminates else None
        return "/*@ %s %s @*/ " % (" ".join("loop_invariant %s;" % r for r in rows), "decreases %s;" % size if size else "")

    def condition(self, n, env):
        text, t = self.expr(n, env)
        if t != "boolean":
            raise No("a condition that is not a boolean")
        return text

    def statement(self, n, env):
        kind = n.type
        if "comment" in kind or kind == ";":
            return ""
        if kind == "block":
            return self.block(n, env)
        if kind == "local_variable_declaration":
            return self.simple(n, env) + ";"
        if kind == "expression_statement":
            return self.simple(n.named_children[0], env) + ";"
        if kind == "if_statement":
            other = n.child_by_field_name("alternative")
            return "if (%s) { %s }%s" % (self.condition(n.child_by_field_name("condition"), env),
                                         self.block(n.child_by_field_name("consequence"), env),
                                         " else { %s }" % self.block(other, env) if other is not None else "")
        if kind == "while_statement":
            cond = n.child_by_field_name("condition")
            return "%swhile (%s) { %s }" % (self.loop(n, env, self.text(cond)[1:-1]), self.condition(cond, env),
                                            self.block(n.child_by_field_name("body"), env))
        if kind == "for_statement":             # written as a while loop: no continue may skip the update
            if any(c.type == "continue_statement" for c in walk(n)):
                raise No("continue in a for loop")
            inner = dict(env)
            first = "; ".join(self.simple(c, inner) for c in n.children_by_field_name("init"))
            cond = n.child_by_field_name("condition")
            after = " ".join(self.simple(c, dict(inner)) + ";" for c in n.children_by_field_name("update"))
            return "{ %s\n%swhile (%s) { %s %s } }" % (
                first + ";" if first else "", self.loop(n, inner, self.text(cond) if cond is not None else ""),
                self.condition(cond, inner) if cond is not None else "true",
                self.block(n.child_by_field_name("body"), inner), after)
        if kind == "return_statement":
            if not n.named_children:
                return "return;"
            return "return %s;" % self.into(self.ret, *self.expr(n.named_children[0], env))
        if kind in ("break_statement", "continue_statement") and not n.named_children:
            return self.text(n)
        if kind == "throw_statement":
            return "/*@ assert false; @*/"
        raise No("the Java statement %s" % self.text(n)[:40])


def walk(n):
    todo = [n]
    while todo:
        x = todo.pop()
        yield x
        todo += x.children


class VerCors(backends.Backend):
    name, langs, method, adapter = "vercors", ("java", "c"), backends.DEDUCTIVE, True
    own_list = ('c', 'java')          # a full list of constructs of its own, see fence.py
    trust = ("VerCors's C and Java frontends, its translation to Viper, Silicon and Z3; for C the x86-64 Linux data model "
             "(LP64); for Java the method written out again by AnyProof with every operation checked to stay in range; "
             "the contract as translated to VerCors's annotations by AnyProof")
    install = ("official release from github.com/utwente-fmt/vercors/releases (vercors-*-unix.tar.xz), unpacked, with its "
               "script `vercors` linked into the tools' bin folder (needs Java 17 or later)")

    def tool(self):
        return backends.find_tool("vercors")

    def env(self, d=None):
        env = dict(os.environ)
        home = env.get("JAVA_HOME")
        if home and os.path.isdir(os.path.join(home, "bin")):
            env["PATH"] = os.path.join(home, "bin") + os.pathsep + env.get("PATH", "")
        env["JAVA_TOOL_OPTIONS"] = "-XX:ActiveProcessorCount=2" + (" -Djava.io.tmpdir=" + d if d else "")
        return env

    def detect(self):
        if not hasattr(self, "_version"):
            self._version = None
            if self.tool():
                try:
                    r = procs.call([self.tool(), "--version"], capture_output=True, text=True, timeout=60, env=self.env())
                    m = re.search(r"^VerCors \d[\w.\-]*", r.stdout, re.M)
                    self._version = m and m.group(0)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        return self._version

    def run(self, d, lang, program):
        """("proved" | "failed" | "error", what VerCors says)."""
        path = os.path.join(d, "ApUnit." + lang)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(program)
        p = procs.Popen([self.tool()] + (TARGET if lang == "c" else []) + [path], cwd=d, env=self.env(d), text=True,
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)

        def stop():
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
        clock, rows, done = threading.Timer(SECONDS, stop), [], False
        clock.start()
        try:
            for row in p.stdout:
                rows.append(row)
                if row.startswith("[INFO] Done: VerCors"):      # 2.4.0 sometimes does not exit after this line
                    done = True
                    break
        finally:
            clock.cancel()
            stop()
            p.wait()
            p.stdout.close()
        out = "".join(rows)
        if not done:
            return "error", "no answer within %d seconds" % SECONDS
        failed = re.findall(r"^(.*)\(https://utwente\.nl/vercors#([\w:]+)\)", out, re.M)
        if failed:
            return "failed", "%s (%s)" % (failed[0][0].strip()[:160], failed[0][1])
        if re.search(r"^\[INFO\] Verification completed successfully\.$", out, re.M) and "[ERROR]" not in out and "=====" not in out:
            return "proved", ""
        table = re.search(r"^ApUnit\.\w+:\d+-?:?\d*\s+(\S.*)$", out, re.M)
        if table:
            return "failed", table.group(1)[:160]
        said = [r.strip() for r in rows if r.strip() and not re.match(r"[=\-\[]|\s*\d*\s*$|Picked up|At ", r)]
        return "error", (said[-1] if said else "no verdict")[:200]

    # ------------------------------------------------------------------------------------------------ C

    def gather(self, text, func):
        """(includes, {name: signature}, {name: syntax tree}, the function and those it calls) for a C file, after the
        preprocessor and without comments. Untranslatable for anything that is not on the list of constructs."""
        from .. import api, front_ts
        blank = ultimate._blank(text)
        if (saw.RESERVED.search(blank) or saw.CONDITIONAL.search(blank.replace("\\\n", ""))
                or re.search(r"[@\"'`$\\]|%:|<%|<:|\?\?", re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S))):
            raise No("names, literals or directives this adapter does not hand on")
        includes = [x.strip() for x in blank.split("\n") if re.match(r"\s*#\s*include\b", x)]
        if any(not verifast.HEADERS.fullmatch(x) for x in includes):
            raise No("a header other than limits.h, stdint.h, stdbool.h, stddef.h")
        funcs = {}
        for g in api.parse_source(text, "c"):
            if g["name"] in funcs:
                raise No("a function defined twice")
            funcs[g["name"]] = g
        if func not in funcs:
            raise No("function not found")
        rows, origin = ultimate.Ultimate.preprocess(blank)      # without the file's comments
        own = [""] * len(text.split("\n"))
        for row, at in zip(rows.split("\n"), origin):
            if at and at <= len(own):
                own[at - 1] += row + " "
        code = re.sub(r"\b_Bool\b", "bool", "\n".join(own))
        if "#" in code:
            raise No("a directive")
        after = {g["name"]: (g["params"], g["ret"]) for g in api.parse_source(code, "c")}
        if after != {name: (g["params"], g["ret"]) for name, g in funcs.items()}:
            raise No("a macro that changes the type or the name of a function or parameter")
        nodes = {}
        for n in front_ts.parser("c").parse(code.encode()).root_node.children:
            if n.type == "function_definition":
                d = n.child_by_field_name("declarator")
                name = d.child_by_field_name("declarator").text.decode() if d is not None and d.type == "function_declarator" else ""
                if name in nodes:
                    raise No("a function defined twice")
                nodes[name] = n
        reach, todo = [], [func]
        while todo:
            name = todo.pop()
            if name in reach:
                continue
            if name not in nodes or name not in funcs or len(reach) > 3:
                raise No("a call of %s" % name)
            if any(t is None for _, t in funcs[name]["params"]) or funcs[name]["ret"] is None:
                raise No("a parameter or result that is not an integer or a bool")
            reach.append(name)
            todo += self.look(nodes[name], name)
        return sorted(set(includes)), funcs, nodes, sorted(reach, key=lambda x: nodes[x].start_byte)

    def c(self, text, func, spec):
        """((terminates, name of a function to give `ensures false`) -> program, function, requires, ensures, callees)"""
        from .. import project, universal
        includes, funcs, nodes, reach = self.gather(text, func)
        written = project.source_specs(text, "c")
        parts = []
        for name in reach:
            g, n = funcs[name], nodes[name]
            own_spec = spec if name == func else written.get(name)
            if not own_spec or own_spec.get("raises"):
                raise No("%s is called and has no contract" % name)
            translate.contract(own_spec, dict(g["params"]), g["ret"], translate.C)      # refuses 8-bit types
            clauses = translate.contract(own_spec, dict(g["params"]), g["ret"], Clause)
            source = n.text.decode()
            words, bools = set(re.findall(r"[A-Za-z_]\w*", source)), set(re.findall(r"\bbool\s+([A-Za-z_]\w*)", source))
            target = Invariant(dict(g["params"]), g["ret"], words, bools)
            loops = []
            hints = {at: [universal.c_ops(c) for c in rows] for at, rows in universal.loop_invariants(text, g, "c").items()}
            for x in walk(n):
                if x.type in ("while_statement", "for_statement"):
                    inv = []
                    for c in hints.get(x.start_point[0] + 1, []):
                        try:
                            inv.append(target.clause(c))
                        except (No, SyntaxError, ValueError):
                            pass
                    cond = x.child_by_field_name("condition")
                    cond = "" if cond is None else cond.text.decode()
                    size = verifast.measure(cond[1:-1] if x.type == "while_statement" else cond)
                    loops.append((x.start_byte - n.start_byte, inv or ["true"], size))
            minus = [x for x in walk(n) if x.type == "unary_expression" and x.child_by_field_name("operator").text == b"-"
                     and x.child_by_field_name("argument").type != "number_literal"]
            minus = [p for x in minus for p in ((x.start_byte - n.start_byte, "(0 "), (x.end_byte - n.start_byte, ")"))]
            start = n.child_by_field_name("body").start_byte - n.start_byte + 1
            entry = " ".join("%s ap_old_%s = %s;" % (translate.C.ctype(t).replace("_Bool", "bool"), p, p)
                             for p, t in g["params"] if p in target.olds)
            parts.append((name, n.text, clauses, loops, start, entry, minus))

        def program(terminates, false=None):
            out = ["#include <stdbool.h>"] + [x for x in includes if x != "#include <stdbool.h>"]
            for name, source, (req, ens), loops, start, entry, minus in parts:
                puts = [(at, "/*@ %s %s @*/ " % (" ".join("loop_invariant %s;" % c for c in inv),
                                                "decreases %s;" % size if size and terminates else ""))
                        for at, inv, size in loops] + [(start, " " + entry + " ")] + minus
                for at, what in sorted(puts, reverse=True):
                    source = source[:at] + what.encode() + source[at:]
                out += ["/*@ requires %s; @*/" % c for c in req]
                out += ["/*@ ensures %s; @*/" % c for c in (["false"] if name == false else ens)]
                out += ["/*@ decreases; @*/"] if terminates else []
                out.append(source.decode())
            return "\n".join(out) + "\n"
        req, ens = next(c for name, _, c, _, _, _, _ in parts if name == func)
        return program, funcs[func], req, ens, [x for x in reach if x != func]

    @staticmethod
    def look(node, func):
        """The names of the functions that are called; Untranslatable for a construct that is not on the list."""
        calls, labels = set(), {}
        bools = set()
        for n in walk(node):
            if n.type in ("declaration", "parameter_declaration") and n.child_by_field_name("type").text.decode() in ("_Bool", "bool"):
                for d in n.children_by_field_name("declarator"):
                    bools.add((d.child_by_field_name("declarator") or d).text.decode())
        for n in walk(node):
            if not n.is_named:
                continue
            text, up = n.text.decode(), n.parent
            if n.type not in C_NODES or n.is_missing:
                raise No("the C construct %s" % n.type)
            if n.type in ("primitive_type", "sized_type_specifier", "type_identifier") and not (
                    C_TYPES.match(text) or text == "void" and up == node):
                if not (text == "void" and up.type == "parameter_declaration"):
                    raise No("the type %s" % text)
            if n.type == "number_literal" and not re.fullmatch(r"(?:0[xX][0-9a-fA-F]+|\d+)[uUlL]*", text):
                raise No("floating point (VerCors computes with exact numbers)")
            if n.type == "storage_class_specifier" and (up != node or text not in ("static", "inline")):
                raise No("a %s variable" % text)
            if n.type == "type_qualifier" and text != "const":
                raise No("the qualifier %s" % text)
            if n.type in ("identifier", "statement_identifier") and (text in WORDS or text.startswith("ap_") or text.startswith("__")):
                raise No("the name %s" % text)
            if n.type == "declaration" and any(c.type != "init_declarator" for c in n.children_by_field_name("declarator")):
                raise No("a local variable without an initial value")
            if n.type in ("binary_expression", "unary_expression") and n.child_by_field_name("operator").text.decode() not in C_OPS:
                raise No("the C operator %s" % n.child_by_field_name("operator").text.decode())
            if n.type in ("binary_expression", "assignment_expression") and n.child_by_field_name("operator").text in (b"%", b"%="):
                by = n.child_by_field_name("right")
                if by.type != "number_literal" or not re.search("[1-9a-fA-F]", by.text.decode()):      # smallest int % -1 is not checked by VerCors
                    raise No("a remainder by something that is not a positive constant")
            if n.type == "assignment_expression" and n.child_by_field_name("operator").text.decode() not in ("=", "+=", "-=", "*=", "/=", "%="):
                raise No("the C operator %s" % n.child_by_field_name("operator").text.decode())
            if n.type in ("assignment_expression", "update_expression"):
                target = n.child_by_field_name("left") or n.child_by_field_name("argument")
                if target.type != "identifier" or not (up.type == "expression_statement" or up.type == "for_statement"):
                    raise No("an assignment inside an expression")
                if target.text.decode() in bools and (n.type == "update_expression" or n.child_by_field_name("operator").text.decode() != "="):
                    raise No("arithmetic on a bool variable")      # b++ makes a bool 1; VerCors adds one
            if n.type == "call_expression":
                called = n.child_by_field_name("function")
                if called.type != "identifier":
                    raise No("a call through a pointer")
                calls.add(called.text.decode())
            if n.type == "labeled_statement":
                labels[n.child_by_field_name("label").text.decode()] = n.start_byte
        for n in walk(node):
            if n.type == "goto_statement" and labels.get(n.child_by_field_name("label").text.decode(), -1) < n.start_byte:
                raise No("a goto that goes back")
        return calls

    # ------------------------------------------------------------------------------------------------ Java

    def java(self, text, func, spec):
        from .. import api, front_ts, universal
        funcs = [f for f in api.parse_source(text, "java") if f["name"] == func]
        if len(funcs) != 1:
            raise No("the method is overloaded or was not found")
        f = funcs[0]
        found = []
        for n in walk(front_ts.parser("java").parse(text.encode()).root_node):
            if n.type == "method_declaration" and n.child_by_field_name("name").text.decode() == func:
                found.append(n)
        if len(found) != 1 or found[0].has_error:
            raise No("the method is overloaded or was not found")
        node = found[0]
        mods = [c for c in node.children if c.type == "modifiers"]
        words = mods[0].text.decode().split() if mods else []
        if "static" not in words or set(words) - {"static", "public", "private", "protected", "final"}:
            raise No("not a plain static method")
        kinds = lambda n: n.child_by_field_name("type").text.decode()
        params = [c for c in node.child_by_field_name("parameters").named_children if "comment" not in c.type]
        if any(c.type != "formal_parameter" or kinds(c) not in list(BITS) + ["boolean"] or c.child_by_field_name("dimensions") is not None
               for c in params) or kinds(node) not in list(BITS) + ["boolean", "void"] or node.child_by_field_name("dimensions") is not None:
            raise No("a parameter or result that is not an integer or a boolean")
        if any(t is None for _, t in f["params"]) or f["ret"] is None or [n for n, _ in f["params"]] != [
                c.child_by_field_name("name").text.decode() for c in params]:
            raise No("the parameters were not read the same way twice")
        names = {n.text.decode() for n in walk(node.child_by_field_name("body")) if n.type == "identifier"} | {n for n, _ in f["params"]} | {func}
        if any(n in WORDS or re.match(r"ap[A-Z_]|ApUnit$", n) or not n.isascii() for n in names) or "\\u" in text:
            raise No("a name this adapter or VerCors uses itself")
        clauses = translate.contract(spec, dict(f["params"]), f["ret"], Clause)
        hints = {at: [universal.c_ops(c) for c in rows] for at, rows in universal.loop_invariants(text, f, "java").items()}

        def program(terminates, false=None):
            return Java(node, f, clauses, hints, terminates, false == func).program
        program(True)
        return program, f, clauses[0], clauses[1], []

    # ------------------------------------------------------------------------------------------------ the adapter

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises") or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, f, req, ens, callees = (self.java if lang == "java" else self.c)(text, func, spec)
        except (No, KeyError, SyntaxError, ValueError, AttributeError, TypeError, IndexError):
            return None          # never check a different claim from the one written
        except (OSError, subprocess.TimeoutExpired) as e:
            return {"status": "inconclusive", "reason": "the C preprocessor could not run: %s" % e}
        some = verifast.solvable(f, spec.get("requires", []))
        if not some:
            return {"status": "inconclusive", "reason": "no input meets the requires clauses, so a proof would say nothing"
                    if some is False else "no input that meets the requires clauses was found"}
        with tempfile.TemporaryDirectory() as d:
            try:
                for name in [func] + callees:           # first: a program VerCors cannot read ends here
                    got, said = self.run(d, lang, program(False, name))
                    if got == "proved":
                        return {"status": "inconclusive", "reason": "VerCors proves any result of %s: it never returns, so "
                                "a proof would say nothing" % ("this function" if name == func else name)}
                    if got != "failed":
                        return {"status": "inconclusive", "reason": "VerCors gave no verdict: %s" % said}
                    if "postFailed" not in said:
                        return {"status": "inconclusive", "reason": "VerCors did not accept a proof, which is not a "
                                "counterexample: %s" % said}
                for ends in (True, False):
                    got, said = self.run(d, lang, program(ends))
                    if got == "proved":
                        break
                else:
                    return {"status": "inconclusive", "reason": "VerCors did not accept a proof, which is not a "
                            "counterexample: %s" % said}
            except OSError as e:
                return {"status": "inconclusive", "reason": "VerCors could not run: %s" % e}
        res = {"status": "tool_proved", "translated_contract": {"requires": req, "ensures": ens},
               "reason": "VerCors proved the contract as translated to its annotations for %s, with every signed operation "
                         "in range and no division by zero%s%s; %s"
                         % ("inputs that meet the requires clauses" if req else "all inputs",
                            " (the method was written out again with checked arithmetic)" if lang == "java" else "",
                            "; it also proved the contracts of %s, which the proof uses" % ", ".join(callees) if callees else "",
                            "it also proved that every such call returns" if ends else "it did not prove that every call returns")}
        if ends:
            res["terminates"] = True
        return res


BACKEND = VerCors()
