"""Translate a small typed Python fragment directly to Lean, independently of Z3.

Only fixed constructors and bounded integer literals cross the process boundary.
Never run a project-supplied Lean file, tactic, package, or executable.
"""
import ast
import dis
from contextvars import ContextVar
from functools import wraps
import inspect
import os
import types
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from .core import digest, python_source, require

LEAN = Path(sys.prefix) / "anyproof-lean" / "bin" / "lean"
COMPILATION_CHECK = ("Compared syntax trees and serialized code objects from the original bytes and "
                     "decoded syntax tree in the same CPython interpreter")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}
RELS = {ast.Eq: "=", ast.NotEq: "≠", ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥"}
BATCH = "For nonnegative totals and positive sizes, return the smallest number of batches that fits all items"


def expression(node, env, call=None):
    text = render_expr(node, env, call)
    require(len(text) <= 6000, "Expanded integer expression too large.")
    return text


def render_expr(node, env, call):
    if call is not None and isinstance(node, ast.Call):
        return call(node)
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value.bit_length() <= 192:
        return f"({node.value} : Int)"
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(-{expression(node.operand, env, call)})"
    if isinstance(node, ast.BinOp) and type(node.op) in OPS:
        return f"({expression(node.left, env, call)} {OPS[type(node.op)]} {expression(node.right, env, call)})"
    if isinstance(node, ast.IfExp):
        return (f"(if {condition(node.test, env, call)} then {expression(node.body, env, call)} "
                f"else {expression(node.orelse, env, call)})")
    raise ValueError("Unsupported source expression for Lean checking.")


def condition(node, env, call=None):
    if isinstance(node, ast.BoolOp) and isinstance(node.op, (ast.And, ast.Or)):
        op = " ∧ " if isinstance(node.op, ast.And) else " ∨ "
        return "(" + op.join(condition(v, env, call) for v in node.values) + ")"
    if isinstance(node, ast.Compare) and all(type(op) in RELS for op in node.ops):
        values = [expression(v, env, call) for v in [node.left, *node.comparators]]
        return "(" + " ∧ ".join(f"{x} {RELS[type(op)]} {y}"
                               for x, op, y in zip(values, node.ops, values[1:])) + ")"
    raise ValueError("Unsupported Lean input condition.")


def module_functions(module):
    """Allow inert top-level definitions only. Function bodies are never run."""
    functions = {}
    for node in module.body:
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and type(node.value.value) is str:
            continue
        if (isinstance(node, ast.ImportFrom) and node.module == "__future__" and not node.level
                and len(node.names) == 1 and node.names[0].name == "annotations" and not node.names[0].asname):
            continue
        require(isinstance(node, ast.FunctionDef) and node.name not in functions
                and node.name not in ("int", "__builtins__", "__annotations__", "annotations")
                and not node.decorator_list and not getattr(node, "type_params", ()),
                "Lean checking requires distinct static functions without decorators or module setup.")
        args = node.args
        annotations = [node.returns] + [p.annotation for p in ast.walk(args) if isinstance(p, ast.arg)]
        require(all(a is None or isinstance(a, ast.Name) and a.id in ("int", "str", "float", "bool", "bytes")
                    or isinstance(a, ast.Constant) for a in annotations)
                and all(x is None or isinstance(x, ast.Constant) for x in args.defaults + args.kw_defaults),
                "Executable annotations or defaults prevent static binding.")
        functions[node.name] = node
    return functions


def signature(fn):
    args = fn.args
    params = args.posonlyargs + args.args + args.kwonlyargs
    names = [p.arg for p in params]
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    require(not args.vararg and not args.kwarg and not args.defaults and not any(args.kw_defaults)
            and (fn.returns is None or isinstance(fn.returns, ast.Name) and fn.returns.id == "int")
            and 1 <= len(names) <= 3 and "result" not in names and len(names) == len(set(names))
            and all(isinstance(p.annotation, ast.Name) and p.annotation.id == "int" for p in params)
            and 1 <= len(body) <= 12 and isinstance(body[-1], ast.Return),
            "Lean checking requires exact integer parameters, fresh local bindings and a final return.")
    return names, body


def inline_body(functions, symbol, values, active=(), budget=None):
    """Expand direct calls for the formula. Compiled call instructions are checked separately."""
    if budget is None:
        budget = [32]
    budget[0] -= 1
    require(budget[0] >= 0 and len(active) < 8 and symbol not in active and symbol in functions,
            "Missing, recursive or oversized helper call.")
    fn = functions[symbol]
    names, body = signature(fn)
    require(len(values) == len(names) and not (active and fn.args.kwonlyargs),
            "Local helpers require exact positional argument binding.")
    env = dict(zip(names, values))

    def call(node):
        require(isinstance(node.func, ast.Name) and node.func.id not in env and not node.keywords,
                "Only direct positional calls to local helpers are supported.")
        actual = [expression(arg, env, call) for arg in node.args]
        return inline_body(functions, node.func.id, actual, active + (symbol,), budget)

    returns = []
    for stmt in body[:-1]:
        if (isinstance(stmt, ast.If) and not stmt.orelse and len(stmt.body) == 1
                and isinstance(stmt.body[0], ast.Return)):
            returns.append((condition(stmt.test, env), expression(stmt.body[0].value, env, call)))
            continue
        require(isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name) and stmt.targets[0].id not in env
                and stmt.targets[0].id not in functions, "Expected a fresh local variable.")
        env[stmt.targets[0].id] = expression(stmt.value, env, call)
    result = expression(body[-1].value, env, call)
    for guard, value in reversed(returns):
        result = f"(if {guard} then {value} else {result})"
        require(len(result) <= 6000, "Expanded guarded returns too large.")
    return result


def bytecode(code, names, variables):
    return lift(code, names, variables, {}, (), [512])


LOCAL_FORMAT = "anyproof-decoded-calls-v1"


# A JSON certificate cannot populate this key. Rebuild bindings from source
# for each proof, and again for the independent instruction check.
_LINKS = object()


def import_bindings(tree, entry=""):
    """Resolve named imports from the caller package without consulting the runtime loader."""
    from .finite_certificate import resolve_import
    bindings = {}
    for stmt in tree.body:
        if not isinstance(stmt, ast.ImportFrom) or stmt.module == "__future__":
            continue
        require(stmt.module and len(stmt.names) == 1 and stmt.level < len(entry.split("/")),
                "Expected one named helper and a valid package level per import statement.")
        item, = stmt.names
        local = item.asname or item.name
        require(item.name != "*" and local not in bindings and local.isascii()
                and local not in ("int", "str", "bool", "float", "bytes", "annotations")
                and not local.startswith("__"), "Ambiguous or unsupported imported helper.")
        bindings[local] = (resolve_import(entry, stmt), item.name)
    return bindings


def linked_functions(tree, links, entry):
    if not links:
        return module_functions(tree)
    require(all(k in links and links[k][:2] == pair for k, pair in import_bindings(tree, entry).items()),
            "Changed import bindings.")
    body = [s for s in tree.body if not isinstance(s, ast.ImportFrom) or s.module == "__future__"]
    functions = module_functions(ast.Module(body=body, type_ignores=[]))
    require(not functions.keys() & links.keys(), "A definition rebinds an imported helper.")
    functions.update({local: link[2] for local, link in links.items()})
    return functions


def definition_bindings(module, tree):
    """Match each top-level function code constant to its actual named store."""
    op = dis.opmap
    words = list(zip(module.co_code[::2], module.co_code[1::2], strict=True))
    require(all(w != op["EXTENDED_ARG"] for w, _ in words), "Extended module operand.")
    bindings = {}
    for i, (word, _) in enumerate(words):
        if word != op["MAKE_FUNCTION"]:
            continue
        require(i > 0 and i + 1 < len(words) and words[i-1][0] == op["LOAD_CONST"]
                and words[i+1][0] == op["STORE_NAME"], "Unsupported compiled function binding.")
        target = module.co_consts[words[i-1][1]]
        local = module.co_names[words[i+1][1]]
        require(isinstance(target, types.CodeType) and target.co_name == local and local not in bindings,
                "Compiled function stored under a different name.")
        bindings[local] = target
    require(bindings.keys() == {fn.name for fn in tree.body if isinstance(fn, ast.FunctionDef)},
            "Compiled definitions disagree with the module.")
    return bindings


def selected_definition(tree, compiled, remote):
    """Select one self-contained definition, without assuming module initialization ran."""
    from .composition import standard_bindings
    matches = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == remote]
    require(len(matches) == 1 and standard_bindings(tree, remote),
            "Missing, duplicate or rebound imported definition.")
    fn, = matches
    module_functions(ast.Module(body=[fn], type_ignores=[]))
    names, _ = signature(fn)
    ops = list(dis.get_instructions(compiled))
    stores = [i for i, op in enumerate(ops) if op.argval == remote and op.opname in
              ("STORE_NAME", "STORE_GLOBAL", "DELETE_NAME", "DELETE_GLOBAL")]
    require(len(stores) == 1, "The imported name must have exactly one module store.")
    i, = stores
    require(i >= 2 and ops[i].opname == "STORE_NAME" and ops[i-1].opname == "MAKE_FUNCTION"
            and ops[i-2].opname == "LOAD_CONST", "Missing direct compiled helper binding.")
    target = ops[i-2].argval
    require(isinstance(target, types.CodeType) and target.co_name == target.co_qualname == remote
            and target.co_firstlineno == fn.lineno and not target.co_freevars and not target.co_cellvars
            and target.co_argcount + target.co_kwonlyargcount == len(names)
            and list(target.co_varnames[:len(names)]) == names
            and not target.co_flags & (inspect.CO_GENERATOR | inspect.CO_COROUTINE | inspect.CO_ASYNC_GENERATOR),
            "The compiled helper does not match its top-level definition.")
    return fn, target


def link_modules(raw, entry, sources, *, definitions_only=False):
    """Check reachable import instructions and retain each helper's original code object."""
    from .affine_certificate import checked_compilation
    require(sys.implementation.name == "cpython" and sys.version_info[:2] in ((3, 11), (3, 12)),
            "Imported helper checking requires CPython 3.11 or 3.12.")
    tree, module = checked_compilation(raw, "<caller>")
    from . import transitive
    require(1 < len(sources) <= 8 and sources.get(entry) == raw, "Imported helper files do not match the source.")
    scope = static_scope(tree, module, entry)
    require(scope[0], "Missing named imports.")
    return transitive.bind(entry, sources, scope, definitions_only)


def static_scope(tree, module, entry):
    """Check direct import and definition stores in this module's own namespace."""
    codes = definition_bindings(module, tree)
    bindings = import_bindings(tree, entry)
    body = [s for s in tree.body if not isinstance(s, ast.ImportFrom) or s.module == "__future__"]
    functions = module_functions(ast.Module(body=body, type_ignores=[]))
    require(not functions.keys() & bindings.keys(), "A definition rebinds an imported helper.")
    # Match the physical module-level import operations without executing them.
    words = list(zip(module.co_code[::2], module.co_code[1::2], strict=True))
    op = dis.opmap
    observed = {}
    declarations = {s.names[0].asname or s.names[0].name: (s.level, s.module)
                    for s in tree.body if isinstance(s, ast.ImportFrom) and len(s.names) == 1}
    for i, (word, arg) in enumerate(words):
        if word != op["IMPORT_NAME"]:
            continue
        require(i >= 2 and i + 3 < len(words) and
                [w for w, _ in words[i-2:i+4]] == [op[n] for n in
                 ("LOAD_CONST", "LOAD_CONST", "IMPORT_NAME", "IMPORT_FROM", "STORE_NAME", "POP_TOP")],
                "Unsupported compiled import sequence.")
        name = module.co_names[arg]
        remote = module.co_names[words[i+1][1]]
        local = module.co_names[words[i+2][1]]
        level = module.co_consts[words[i-2][1]]
        require(type(level) is int and declarations.get(local) == (level, name)
                and module.co_consts[words[i-1][1]] == (remote,)
                and sum(w == op["STORE_NAME"] and module.co_names[a] == local for w, a in words) == 1,
                "Ambiguous compiled import binding.")
        if name != "__future__":
            # Independently reconstruct the physical target from the import
            # level operand and the caller directory, without the AST resolver.
            base = Path(entry).parent
            require(0 <= level <= len(base.parts), "Compiled import escapes the caller package.")
            prefix = base.parents[level-2] if level > 1 else base if level else Path()
            observed[local] = ((prefix / name.replace(".", "/")).as_posix() + ".py", remote)
    require(observed == bindings, "Compiled imports disagree with source bindings.")
    return bindings, functions, codes


def local_obligation(raw, path, symbol, requirements, sources=None, *, definitions_only=False):
    """Build proof inputs from current code and declarations, never a solver verdict."""
    sources = {path: raw} if sources is None else sources
    links = link_modules(raw, path, sources, definitions_only=definitions_only) if len(sources) > 1 else {}
    functions = linked_functions(ast.parse(python_source(raw)), links, path)
    declared = {(source, name): list(rules) for source, name, rules in requirements}
    calls = {}
    pending = [symbol]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        require(name in functions and len(seen) <= 25, "Missing or unsupported helper.")
        _, body = signature(functions[name])
        for stmt in body:
            for node in ast.walk(stmt):
                if not isinstance(node, ast.Call):
                    continue
                require(isinstance(node.func, ast.Name) and node.func.id in functions and not node.keywords,
                        "Expected a direct helper with current requirements.")
                helper = node.func.id
                key = links[helper][:2] if helper in links else (path, helper)
                require(key in declared, "Missing declared helper requirements.")
                calls[":".join(key)] = dict(requires=declared[key])
                pending.append(helper)
    require(calls, "Expected at least one direct call.")
    return dict(format=LOCAL_FORMAT, entry=path, files={k: digest(v) for k, v in sources.items()}, calls=calls,
                scope="All exact built-in integers satisfying the stated inputs, including requirements "
                      "at every reached local call. Fixed bindings and no module initialization.")


def helper_guard(artifact, target, args, body, local=None):
    """Only a call with all declared input predicates satisfied can produce a result."""
    from . import finite_certificate as finite
    require(artifact and artifact.get("format") in (finite.LINEAR_FORMAT, finite.CALL_FORMAT, LOCAL_FORMAT)
            and (set(artifact["files"]) == {artifact["entry"]} or artifact.get(_LINKS)),
            "Calls require replayed source bindings and call evidence.")
    link = artifact.get(_LINKS, {}).get(local)
    key = ":".join(link[:2]) if link else artifact["entry"] + ":" + target.co_name
    require(key in artifact["calls"], "Missing helper requirements for " + target.co_name)
    requirements = artifact["calls"][key]["requires"]
    require(type(requirements) in (list, tuple) and len(requirements) <= 40,
            "Unsupported helper requirement list.")
    result = f"run {body} []"
    if artifact["format"] == finite.CALL_FORMAT and artifact["calls"][key]["count"] == 0:
        # Do not trust a zero count as a reachability proof. Require Lean to
        # establish that a deliberately failing helper cannot affect the result.
        result = f"(if False then {result} else none)"
    for text in reversed(requirements):
        require(type(text) is str and text.isascii() and text.isprintable() and "#" not in text,
                "Unsupported helper requirement.")
        code = compile("1 if (" + text + ") else 0", "<helper input>", "eval",
                       dont_inherit=True, optimize=0)
        condition_code = bytecode(code, list(target.co_varnames[:len(args)]), args)
        result = f"(if run {condition_code} [] = some 1 then {result} else none)"
        require(len(result) <= 24000, "Helper condition program too large.")
    return result


def bind_stream(code, names, variables, program, helpers):
    """Require structural agreement with an independent Lean traversal of raw control flow."""
    raw = code.co_code
    require(len(raw) <= 512, "Control-flow stream too large for independent decoding.")
    env = dict(zip(names, variables, strict=True))

    def table(items):
        return "[" + ",".join("none" if value is None else f"some ({value} : Int)"
                              for value in items) + "]"

    constants = table(x if type(x) is int and x.bit_length() <= 512 else None for x in code.co_consts)
    fast = table(env.get(name) for name in code.co_varnames[:len(names)])
    lookup = table(env.get(name) for name in code.co_names)
    stream = ",".join(f"({op},{arg})" for op, arg in zip(raw[::2], raw[1::2], strict=True))
    slots = []
    bindings = []
    for name in code.co_names:
        if name not in helpers:
            slots.append("none")
            continue
        local, arity, definition = helpers[name]
        constructor = ("one", "two", "three")[arity-1]
        slots.append(f"some (.{constructor} {local})")
        bindings.append(f"let {local} := {definition}; ")
    return (f"({''.join(bindings)}checkedProgram {sys.version_info.minor} {constants} {fast} {lookup} "
            f"[{','.join(slots)}] [{stream}] {program} (by rfl))")


def lift(code, names, variables, functions, active, budget, artifact=None):
    """Lift acyclic CPython instructions independently of the AST emitter."""
    require(code.co_name not in active and len(active) < 8, "Recursive compiled helper.")
    require(sys.implementation.name == "cpython", "The stack checker requires CPython.")
    instructions = list(dis.get_instructions(code))
    # Validate the instruction inventory against unquickened two-byte code
    # units. Zero is CACHE. Refuse new encodings until the specification is updated.
    require(sys.version_info[:2] in ((3, 11), (3, 12)),
            "Instruction certification requires CPython 3.11 or 3.12.")
    raw = code.co_code
    physical = [(i, raw[i]) for i in range(0, len(raw), 2) if raw[i] != 0]
    require(physical == [(ins.offset, dis.opmap.get(ins.opname)) for ins in instructions]
            and all(ins.opname != "EXTENDED_ARG" and (ins.arg is None or ins.arg == raw[ins.offset+1])
                    and ((raw[ins.offset] == 122) == (ins.opname == "BINARY_OP"))
                    for ins in instructions), "Disassembly disagrees with raw bytecode or uses extended operands.")
    offsets = {ins.offset: i for i, ins in enumerate(instructions)}
    require(len(instructions) <= 240 and not getattr(code, "co_exceptiontable", b""),
            "Unsupported instruction count or exception handler.")

    helpers = {}

    def emit(i, pending=(), locals_=()):
        budget[0] -= 1
        require(budget[0] >= 0 and i < len(instructions), "Stack program too large or incomplete.")

        def advance(index):
            return emit(index, pending, locals_)

        ins = instructions[i]
        op = ins.opname
        if op in ("RESUME", "NOP"):
            return advance(i + 1)
        if op in ("RETURN_VALUE", "RETURN_CONST"):
            require(not pending, "Incomplete call on the operand stack.")
        if op == "RETURN_VALUE":
            return ".ret"
        if op in ("LOAD_CONST", "RETURN_CONST"):
            value = ins.argval
            require(type(value) is int and value.bit_length() <= 512, "Unsupported bytecode constant.")
            tail = ".ret" if op == "RETURN_CONST" else advance(i + 1)
            return f"(.push ({value} : Int) {tail})"
        if op == "LOAD_GLOBAL":
            require(ins.argval in functions and len(pending) < 8 and sys.version_info >= (3, 11)
                    and ins.arg & 1, "Expected a statically bound compiled helper.")
            return emit(i + 1, pending + (ins.argval,), locals_)
        if op == "PRECALL":
            require(pending and instructions[i+1].opname == "CALL" and instructions[i+1].arg == ins.arg,
                    "Unexpected compiled call prefix.")
            return advance(i + 1)
        if op == "CALL":
            require(pending and 1 <= ins.arg <= 3, "Unsupported compiled call arity.")
            target = functions[pending[-1]]
            require(target.co_argcount == ins.arg and target.co_kwonlyargcount == 0
                    and not target.co_flags & (inspect.CO_VARARGS | inspect.CO_VARKEYWORDS),
                    "Compiled arguments do not match the helper signature.")
            slot = code.co_names.index(pending[-1])
            local = f"h{len(active)}_{slot}"
            if pending[-1] not in helpers:
                args = [f"a{len(active)}_{j}" for j in range(ins.arg)]
                body = lift(target, list(target.co_varnames[:ins.arg]), args,
                            functions, active + (code.co_name,), budget, artifact)
                checked = helper_guard(artifact, target, args, body, pending[-1])
                helpers[pending[-1]] = (local, ins.arg, f"fun ({' '.join(args)} : Int) => {checked}")
            call = ("callOne", "callTwo", "callThree")[ins.arg - 1]
            tail = emit(i + 1, pending[:-1], locals_)
            return f"(.{call} {slot} {local} {tail})"
        if op == "STORE_FAST":
            require(not pending and ins.arg == len(names) + len(locals_)
                    and ins.argval == code.co_varnames[ins.arg], "Expected a fresh compiled local.")
            name = f"t{len(active)}_{ins.arg}"
            tail = emit(i + 1, pending, locals_ + (name,))
            return f"(.bindLocal (fun {name} => {tail}))"
        if op == "LOAD_FAST" and ins.arg >= len(names):
            require(ins.arg < len(names) + len(locals_) and ins.argval == code.co_varnames[ins.arg],
                    "Read before local assignment.")
            return f"(.push {locals_[ins.arg - len(names)]} {advance(i+1)})"
        if op in ("LOAD_FAST", "LOAD_NAME"):
            require(ins.argval in names, "Unbound name in compiled expression.")
            index = names.index(ins.argval)
            require(op != "LOAD_FAST" or ins.arg == index, "Compiled argument order changed.")
            return f"(.push {variables[index]} {advance(i+1)})"
        if op == "JUMP_FORWARD":
            require(raw[ins.offset] == 110 and ins.argval == ins.offset + 2 + 2 * raw[ins.offset+1]
                    and offsets[ins.argval] > i, "Invalid physical forward jump target.")
            return advance(offsets[ins.argval])
        if op == "COMPARE_OP":
            jump = instructions[i+1]
            require(jump.opname in ("POP_JUMP_IF_FALSE", "POP_JUMP_IF_TRUE",
                                     "POP_JUMP_FORWARD_IF_FALSE", "POP_JUMP_FORWARD_IF_TRUE"),
                    "Comparison must feed a direct branch.")
            pc = jump.offset
            delta = raw[pc+1]
            require(raw[ins.offset] == 107 and raw[pc] in (114, 115)
                    and pc == ins.offset + (4 if sys.version_info.minor == 12 else 6)
                    and jump.argval == pc + 2 + 2 * delta and instructions[i+2].offset == pc + 2,
                    "Invalid physical comparison or jump target.")
            target = offsets[jump.argval]
            require(target > i+1, "Loops are outside the stack checker.")
            on_true = "true" if jump.opname.endswith("TRUE") else "false"
            relation = {"==":"eq", "!=":"ne", "<":"lt", "<=":"le", ">":"gt", ">=":"ge"}.get(ins.argval)
            require(relation, "Unsupported comparison instruction.")
            return (f"(checkedBranch {sys.version_info.minor} {raw[ins.offset+1]} {raw[pc]} "
                    f"{pc} {delta} {instructions[target].offset} {instructions[i+2].offset} "
                    f".{relation} {on_true} (by decide) {advance(target)} {advance(i+2)})")
        if op == "BINARY_OP":
            tag = raw[ins.offset + 1]
            step = {"+": ".add addCorrect", "-": ".sub subCorrect",
                    "*": ".mul mulCorrect", "//": ".quotient divCorrect"}.get(ins.argrepr)
            require(step, "Unsupported compiled arithmetic.")
            return f"(checkedBinary {tag} {step} {advance(i+1)})"
        elif op == "COPY" and ins.arg == 2:
            action = "copySecond"
        elif op == "SWAP" and ins.arg == 2:
            action = "swap"
        else:
            action = {"UNARY_NEGATIVE":"neg", "POP_TOP":"drop"}.get(op)
        require(action, "Unsupported compiled instruction: " + op)
        return f"(.{action} {advance(i+1)})"
    return bind_stream(code, names, variables, emit(0), helpers)


def correspondence(raw, symbol, claim, requires, names, actual, expected, bounds, batch=False, point=None, artifact=None):
    """Join the checked formula to independently lifted source and contract instructions."""
    module = compile(raw, "<source>", "exec", dont_inherit=True, optimize=0)
    found = [c for c in module.co_consts if isinstance(c, types.CodeType) and c.co_name == symbol]
    require(len(found) == 1 and list(found[0].co_varnames[:len(names)]) == names
            and found[0].co_argcount + found[0].co_kwonlyargcount == len(names),
            "Unexpected compiled function.")
    variables = ["n", "d"] if batch else [f"x{i}" for i in range(len(names))]
    args = " ".join(variables)
    params = f"({args} : Int)"
    if found[0].co_names or found[0].co_nlocals > len(names):
        bodies = [c for c in module.co_consts if isinstance(c, types.CodeType)]
        functions = {c.co_name: c for c in bodies}
        require(len(functions) == len(bodies), "Ambiguous compiled function binding.")
        functions.update({k: v[3] for k, v in (artifact or {}).get(_LINKS, {}).items()})
        src = lift(found[0], names, variables, functions, (), [512], artifact)
    else:
        src = bytecode(found[0], names, variables)
    pieces = [f"def sourceProgram {params} : Program := {src}"]

    def predicate_program(text, result=False):
        predicate = compile("1 if (" + text + ") else 0", "<contract>", "eval",
                            dont_inherit=True, optimize=0)
        return bytecode(predicate, names + (["result"] if result else []),
                        variables + (["r"] if result else []))

    premises, intro, facts = [], [], []
    for i, (rule, bound) in enumerate(zip(requires, bounds, strict=True)):
        program = predicate_program(rule)
        pieces.append(f"""def input{i} {params} : Program := {program}
theorem input{i}Correspondence {params} :
    run (input{i} {args}) [] = some 1 ↔ {bound} := by
  simp [input{i}, run] <;> grind
#print axioms input{i}Correspondence""")
        premises.append(f" (p{i} : run (input{i} {args}) [] = some 1)")
        intro.append(f"  have a{i} := (input{i}Correspondence {args}).mp p{i}\n")
        facts.append(f"a{i}")
    if requires:
        witness = "(0 : Int), (1 : Int)" if batch else point
        conditions = " ∧ ".join(f"run (input{i} {args}) [] = some 1" for i in range(len(requires)))
        pieces.append(f"""theorem verifiedDomain : ∃ {params}, {conditions} := by
  exact ⟨{witness}, by decide⟩
#print axioms verifiedDomain""")
    if batch:
        n, d = names
        nonnegative = claim == "result >= 0"
        if claim == BATCH:
            claim = f"(result - 1) * {d} < {n} <= result * {d}"
        property_text = "0 ≤ r" if nonnegative else "((r - 1) * d < n ∧ n ≤ r * d)"
        proof = "data.2.2" if nonnegative else "⟨data.1, data.2.1⟩"
        hd = facts[requires.index(f"{d} > 0")]
        facts = [facts[requires.index(f"{n} >= 0")], hd]
    else:
        property_text = f"r = {expected}"
        proof = "data"
    program = predicate_program(claim, True)
    call_bounds = bool(artifact and artifact.get("calls") and requires)
    src_assumptions = "".join(f" (h{i} : {b})" for i, b in enumerate(bounds)) if call_bounds else ""
    src_facts = " " + " ".join(facts) if call_bounds else ""
    pieces.append(f"""def claimProgram {params} (r : Int) : Program := {program}
theorem claimCorrespondence {params} (r : Int) :
    run (claimProgram {args} r) [] = some 1 ↔ {property_text} := by
  simp [claimProgram, run] <;> grind
#print axioms claimCorrespondence
theorem sourceCorrespondence {params}{src_assumptions}{' (hd : d > 0)' if batch else ''} :
    run (sourceProgram {args}) [] = some ({actual}) := by
  simp [sourceProgram, run{', hd' if batch else ''}] <;> grind
#print axioms sourceCorrespondence
theorem verifiedReturn {params}{''.join(premises)} :
    ∃ r : Int, run (sourceProgram {args}) [] = some r ∧ run (claimProgram {args} r) [] = some 1 := by
{''.join(intro)}  have data := anyproof {args} {' '.join(facts)}
  exact ⟨_, sourceCorrespondence {args}{src_facts}{' ' + hd if batch else ''}, (claimCorrespondence {args} _).mpr {proof}⟩
#print axioms verifiedReturn
""")
    return "\n".join(pieces)


def domain_candidate(names, requires):
    """Suggest a point for an unconditional identity. Lean checks both domain encodings."""
    from .affine_certificate import witness_value
    from itertools import islice, product
    rules = [ast.parse(text, mode="eval").body for text in requires]
    candidates = {0: None, 1: None, -1: None}
    for rule in rules:
        for node in ast.walk(rule):
            if isinstance(node, ast.Constant) and type(node.value) is int:
                for bound in (node.value, -node.value):
                    for value in (bound, bound + 1, bound - 1):
                        if value.bit_length() <= 512:
                            candidates[value] = None
    for point in islice(product(candidates, repeat=len(names)), 512):
        env = dict(zip(names, point, strict=True))
        if all(witness_value(rule, env) is True for rule in rules):
            return list(point)
    return None


def statement(raw, symbol, claim, requires, artifact):
    prelude = Path(__file__).with_name("Stack.lean").read_text(encoding="utf8") + "\n"
    module = ast.parse(python_source(raw))
    functions = linked_functions(module, artifact.get(_LINKS, {}), artifact.get("entry", ""))
    require(symbol in functions and symbol not in artifact.get(_LINKS, {}), "Missing top-level function.")
    names, body = signature(functions[symbol])
    node = body[-1].value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
        require(len(names) == 2 and len(body) == 1, "Expected a direct two-argument ceiling division.")
        n, d = names
        require(sorted(requires) == sorted([f"{n} >= 0", f"{d} > 0"])
                and claim in (BATCH, "result >= 0", f"(result - 1) * {d} < {n} <= result * {d}")
                and isinstance(node.right, ast.Name) and node.right.id == d,
                "Only positive-divisor ceiling division is supported.")
        numerator = expression(node.left, {n: "n", d: "d"})
        proof = f"""
theorem anyproof (n d : Int) (hn : n ≥ 0) (hd : d > 0) :
    let k := {numerator} / d
    (k - 1) * d < n ∧ n ≤ k * d ∧ 0 ≤ k := by
  have numerator_eq : {numerator} = n + d - 1 := by omega
  rw [numerator_eq]
  dsimp
  have h := Int.mul_ediv_add_emod (n + d - 1) d
  have lo := Int.emod_nonneg (n + d - 1) (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos (n + d - 1) hd
  have nn := Int.ediv_nonneg (by omega : 0 ≤ n + d - 1) (by omega : 0 ≤ d)
  rw [Int.mul_comm] at h
  rw [Int.sub_mul, Int.one_mul]
  omega
#print axioms anyproof
"""
        bounds = ["n ≥ 0" if r == f"{n} >= 0" else "d > 0" for r in requires]
        return prelude + proof + correspondence(raw, symbol, claim, requires, names,
                                                numerator + " / d", None, bounds, batch=True)
    env = {name: f"x{i}" for i, name in enumerate(names)}
    rule = ast.parse(claim, mode="eval").body
    require(isinstance(rule, ast.Compare) and len(rule.ops) == 1 and isinstance(rule.ops[0], ast.Eq)
            and isinstance(rule.left, ast.Name) and rule.left.id == "result", "Expected an integer equality.")
    actual = inline_body(functions, symbol, list(env.values()))
    expected = expression(rule.comparators[0], env)
    bounds = [condition(ast.parse(r, mode="eval").body, env) for r in requires]
    params = "(" + " ".join(env.values()) + " : Int)"
    assumptions = "".join(f" (h{i} : {b})" for i, b in enumerate(bounds))
    feasible = ""
    values = None
    if bounds:
        # Prove the domain inhabited separately, using the replayed point as a candidate.
        from .affine_certificate import BRANCH, FORMAT
        point = artifact.get("feasible_input")
        if artifact.get("format") == "anyproof-finite-calls-v2":
            from .finite_certificate import domain
            point = [r.start for r in domain(names, requires)]
        elif artifact.get("format") in (FORMAT, BRANCH, LOCAL_FORMAT) and "feasible_input" not in artifact:
            point = domain_candidate(names, requires)
        require(type(point) is list and len(point) == len(names)
                and all(type(x) is int and x.bit_length() <= 512 for x in point), "Missing feasibility witness.")
        values = ", ".join(f"({x} : Int)" for x in point)
        feasible = (f"theorem inhabitedDomain : ∃ {params}, " + " ∧ ".join(bounds)
                    + f" := by\n  exact ⟨{values}, by decide⟩\n#print axioms inhabitedDomain\n")
    proof = (feasible + f"theorem anyproof {params}{assumptions} : {actual} = {expected} := by\n"
            "  first | omega | grind\n#print axioms anyproof\n")
    return prelude + proof + correspondence(raw, symbol, claim, requires, names, actual, expected, bounds, point=values, artifact=artifact)


def guard_correspondence(index, rule, bindings, stream):
    """Bind a helper's physical predicate to its independently parsed comparison bytes."""
    require(type(rule) is str and rule.isascii() and rule.isprintable() and len(rule) <= 250
            and "#" not in rule and 1 <= len(bindings) <= 3, "Unsupported helper guard text.")
    tree = ast.parse(rule, mode="eval").body
    require(isinstance(tree, ast.Compare) and len(tree.ops) <= 4 and all(type(op) in RELS for op in tree.ops),
            "Helper guard certification requires an integer comparison or chain.")
    operands = [expression(node, bindings) for node in [tree.left, *tree.comparators]]
    atoms = [f"{a} {RELS[type(op)]} {b}" for a, op, b in zip(operands, tree.ops, operands[1:])]
    decision = "some (1 : Int)"
    for atom in reversed(atoms):
        decision = f"(if {atom} then {decision} else some 0)"
    formal = " ".join(bindings.values())
    args = " ".join([*bindings.values(), *(["0"] * (3 - len(bindings)))])
    names = [list(n.encode("ascii")) for n in bindings]
    raw = list(rule.encode("ascii"))
    return f"""def physicalGuard{index} ({formal} : Int) : Option Int := {stream}
set_option maxRecDepth 4096 in
theorem guardParsed{index} : (AffineVC.readGuard {names} {raw}).isSome = true := by rfl
set_option maxRecDepth 4096 in
theorem guardAgreement{index} ({formal} : Int) :
    physicalGuard{index} {formal} = some 1 ↔ AffineVC.textRequires false {names} [{raw}] {args} := by
  change {decision} = some 1 ↔ ({" ∧ ".join(atoms)})
  grind
#print axioms guardParsed{index}
#print axioms guardAgreement{index}"""


def check_streams(raw, symbol, claim, requires, artifact, theorem, *, guard_log=None):
    """Recompile the original inputs and check the emitted instructions, constants and operand bindings.

    This checks our fixed serialization, not arbitrary Lean source. It never
    calls dis, lift, bind_stream or the formula translator.
    """
    from .affine_certificate import checked_compilation
    tree, module = checked_compilation(raw, "<binding>")
    functions = {c.co_name: c for c in module.co_consts if isinstance(c, types.CodeType)}
    links = artifact.get(_LINKS, {})
    functions.update({k: v[3] for k, v in links.items()})
    expected = []
    headers = []
    entry = functions[symbol]
    params = entry.co_varnames[:entry.co_argcount + entry.co_kwonlyargcount]
    # Only the ceiling-division template has named Lean variables.
    node = next(f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == symbol)
    result = node.body[-1].value
    batch = isinstance(result, ast.BinOp) and isinstance(result.op, ast.FloorDiv)
    variables = ["n", "d"] if batch else [f"x{i}" for i in range(len(params))]
    env = dict(zip(params, variables, strict=True))

    def table(values):
        return ",".join("none" if value is None else f"some ({value} : Int)" for value in values)

    direct = False
    guard_defs = []
    guard_slots = {}

    def record(code, args, lookup, slots):
        constants = table(v if type(v) is int and v.bit_length() <= 512 else None for v in code.co_consts)
        stream = ",".join(f"({code.co_code[i]},{code.co_code[i+1]})"
                          for i in range(0, len(code.co_code), 2))
        expected.append((str(sys.version_info.minor), constants, table(args),
                         table(lookup), ",".join(slots), stream))

        version, const, fast, names, helpers, raw_stream = expected[-1]
        if direct:
            return (f"(executeWords {version} [{const}] [{names}] [{helpers}] [{raw_stream}] "
                    f"{len(code.co_code) // 2} 0 [{fast}] [] [])")
        return (f"((decodeAt {version} [{const}] [{names}] [{helpers}] "
                f"{len(code.co_code) // 2} [{fast}] [] [{raw_stream}]).getD .invalid)")

    def predicate(text, bindings):
        code = compile(f"1 if ({text}) else 0", "<binding>", "eval", dont_inherit=True, optimize=0)
        return record(code, [], [bindings[name] for name in code.co_names], ["none"] * len(code.co_names))

    def visit(name, stack, args):
        require(name in functions and name not in stack and len(stack) < 8,
                "Missing or recursive function during instruction binding.")
        fn = functions[name]
        depth = len(stack)
        slots = []
        definitions = []
        for index, helper in enumerate(fn.co_names):
            target = functions[helper]
            arity = target.co_argcount
            require(1 <= arity <= 3 and not target.co_kwonlyargcount, "Unsupported helper binding.")
            local = f"h{depth}_{index}"
            formals = [f"a{depth}_{i}" for i in range(arity)]
            headers.append(f"let {local} := fun ({' '.join(formals)} : Int) =>")
            constructor = {1: "one", 2: "two", 3: "three"}[arity]
            slots.append(f"some (.{constructor} {local})")
            bindings = dict(zip(target.co_varnames[:arity], formals, strict=True))
            key = ":".join(links[helper][:2]) if helper in links else artifact["entry"] + ":" + helper
            evidence = artifact["calls"][key]
            guards = []
            for position, rule in enumerate(evidence["requires"]):
                guard = predicate(rule, bindings)
                if direct:
                    slot = (key, position)
                    if slot not in guard_slots:
                        index = len(guard_defs)
                        guard_slots[slot] = index
                        guard_defs.append(guard_correspondence(index, rule, bindings, guard))
                        if guard_log is not None:
                            guard_log.append(dict(helper=key, position=position, requirement=rule, parameters=list(bindings),
                                                  theorem=f"guardAgreement{index}"))
                    guard = f"(physicalGuard{guard_slots[slot]} {' '.join(formals)})"
                guards.append(guard)
            child = visit(helper, stack + (name,), formals)
            # A failed decode, an unmet requirement or a claimed zero-visit
            # helper cannot yield a return value in the independently decoded model.
            result = child if direct else f"run {child} []"
            if artifact["format"] == "anyproof-finite-calls-v2" and evidence["count"] == 0:
                result = "none"
            for guard in reversed(guards):
                condition = guard if direct else f"run {guard} []"
                result = f"(if {condition} = some 1 then {result} else none)"
            definitions.append(f"let {local} := fun ({' '.join(formals)} : Int) => {result}; ")
        body = record(fn, args, [None] * len(fn.co_names), slots)
        return "(" + "".join(definitions) + body + ")" if definitions else body

    source = visit(symbol, (), variables)
    inputs = [predicate(rule, env) for rule in requires]
    if claim == BATCH:
        n, d = params
        claim = f"(result - 1) * {d} < {n} <= result * {d}"
    output = predicate(claim, {**env, "result": "r"})
    prelude = Path(__file__).with_name("Stack.lean").read_text(encoding="utf8") + "\n"
    require(theorem.startswith(prelude), "Unexpected proof prelude.")
    theorem = theorem[len(prelude):]
    # A correctly ordered table can still receive the wrong values if the
    # emitted function or its final application permutes its parameters.
    names = " ".join(variables)
    signature = f"({names} : Int)"
    programs = ["sourceProgram", *(f"input{i}" for i in range(len(requires))), "claimProgram"]
    declarations = [f"def {name} {signature}" + (" (r : Int)" if name == "claimProgram" else "")
                    + " : Program := " for name in programs]
    definitions = [line for line in theorem.splitlines() if line.startswith("def ")]
    require(len(definitions) == len(declarations)
            and all(line.startswith(prefix) for line, prefix in zip(definitions, declarations)),
            "Program parameters differ from fresh compilation. Proof withheld.")
    premises = "".join(f" (p{i} : run (input{i} {names}) [] = some 1)" for i in range(len(requires)))
    conclusion = (f"theorem verifiedReturn {signature}{premises} :\n"
                  f"    ∃ r : Int, run (sourceProgram {names}) [] = some r ∧ "
                  f"run (claimProgram {names} r) [] = some 1 := by\n")
    require(theorem.count("theorem verifiedReturn ") == 1 and "\n" + conclusion in theorem,
            "Final theorem differs from the requested contract. Proof withheld.")
    actual = re.findall(r"checkedProgram (\d+)" + r" \[([^\]\n]*)\]" * 5, theorem)
    require(theorem.count("checkedProgram ") == len(expected) and actual == expected,
            "Embedded instructions, constants or operand bindings differ from fresh compilation. Proof withheld.")
    require(theorem.count("let h") == len(headers)
            and re.findall(r"let h\d+_\d+ := fun \([^()\n]*\) =>", theorem) == headers,
            "Helper definition bindings differ from fresh compilation. Proof withheld.")

    # Rebuild a second executable model without the lifted Program, its
    # helpers, or its guards. Lean must accept the original proof at this
    # independently constructed type, including the exact input predicates.
    pieces = [f"def decodedSource {signature} : Program := {source}"]
    for i, program in enumerate(inputs):
        pieces.append(f"def decodedInput{i} {signature} : Program := {program}")
    pieces.append(f"def decodedClaim {signature} (r : Int) : Program := {output}")
    conditions = [f"run (decodedInput{i} {names}) [] = some 1" for i in range(len(inputs))]
    if conditions:
        pieces.append(f"theorem decodedDomain : ∃ {signature}, " + " ∧ ".join(conditions)
                      + " := verifiedDomain\n#print axioms decodedDomain")
    assumptions = "".join(f" (q{i} : {condition})" for i, condition in enumerate(conditions))
    facts = "".join(f" q{i}" for i in range(len(inputs)))
    pieces.append(f"""theorem decodedReturn {signature}{assumptions} :
    ∃ r : Int, run (decodedSource {names}) [] = some r ∧ run (decodedClaim {names} r) [] = some 1 :=
  verifiedReturn {names}{facts}
#print axioms decodedReturn""")
    # Reuse the physical inputs but no Program constructors, decoder or run
    # in the second semantics. Each equality includes failures and all inputs.
    direct = True
    executions = [("Source", visit(symbol, (), variables))]
    if guard_defs:
        reader = Path(__file__).parent
        pieces.append((reader / "Affine.lean").read_text(encoding="utf8").removeprefix("import Std\n"))
        pieces.extend((reader / part).read_text(encoding="utf8") for part in ("Syntax.lean", "ContractText.lean"))
        pieces.extend(guard_defs)
    executions.extend((f"Input{i}", predicate(rule, env)) for i, rule in enumerate(requires))
    executions.append(("Claim", predicate(claim, {**env, "result": "r"})))
    for label, body in executions:
        params = signature + (" (r : Int)" if label == "Claim" else "")
        args = names + (" r" if label == "Claim" else "")
        pieces.append(f"""def physical{label} {params} : Option Int := {body}
theorem agree{label} {params} :
    physical{label} {args} = run (decoded{label} {args}) [] := by rfl
#print axioms agree{label}""")
    tests = [f"physicalInput{i} {names} = some 1" for i in range(len(requires))]
    if tests:
        pieces.append(f"theorem physicalDomain : ∃ {signature}, " + " ∧ ".join(tests)
                      + " := decodedDomain\n#print axioms physicalDomain")
    hypotheses = "".join(f" (q{i} : {test})" for i, test in enumerate(tests))
    pieces.append(f"""theorem physicalReturn {signature}{hypotheses} :
    ∃ r : Int, physicalSource {names} = some r ∧ physicalClaim {names} r = some 1 :=
  decodedReturn {names}{facts}
#print axioms physicalReturn""")
    return "\n" + "\n".join(pieces) + "\n"


def defer_axiom_reports(code):
    """Avoid forcing Lean to wait on each declaration before elaborating the next."""
    declarations, reports = [], []
    for line in code.splitlines(keepends=True):
        if re.fullmatch(r"#print axioms [a-zA-Z0-9_]+", line.rstrip("\n")):
            reports.append(line.rstrip("\n") + "\n")
        else:
            declarations.append(line)
    return "".join(declarations) + "\n" + "".join(reports)


def run_lean(code, expected):
    """Check only internally generated declarations in the isolated Lean process."""
    require(len(code) <= 64000, "Lean statement exceeds size limit.")
    expected = set(expected) | {"addCorrect", "subCorrect", "mulCorrect", "divCorrect",
                                "branchCorrect", "storeCorrect", "callCorrect"}
    return check_lean_module(code, expected)


class CheckerUnavailable(ValueError):
    """The checker did not finish. No decision about validity was made."""


_nested_imports = ContextVar("anyproof_nested_imports", default=False)
_request_proofs = ContextVar("anyproof_request_proofs", default=None)


def proof_request(fn):
    """Reuse identical successful Lean invocations only inside one synchronous file check."""
    @wraps(fn)
    def run(*args, **kwargs):
        cache = {}
        token = _request_proofs.set(cache)
        try:
            return fn(*args, **kwargs)
        finally:
            cache.clear()
            _request_proofs.reset(token)
    return run


def check_lean_module(code, expected):
    cache = _request_proofs.get()
    if cache is None:
        return _check_lean_module(code, expected)
    from .contracts import checker_revision
    inventory = frozenset(expected)
    try:
        rev = checker_revision()
        key = (code, inventory, frozenset(AXIOMS), rev)
        if key in cache:
            return list(cache[key])
        result = _check_lean_module(code, inventory)
        if checker_revision() != rev:
            raise CheckerUnavailable("Checker changed during verification. Please retry.")
    except OSError as exc:
        raise CheckerUnavailable("Trusted Lean installation unavailable. Proof withheld.") from exc
    if len(cache) < 16:
        cache[key] = tuple(result)
    return result


def _check_lean_module(code, expected):
    """Only internal generators may supply this complete, self-contained module."""
    require(len(code) <= 64000 and expected, "Missing theorem inventory or oversized proof.")
    expected = set(expected)
    if not LEAN.is_file():
        raise CheckerUnavailable("Trusted Lean 4.24.0 installation unavailable. Proof withheld.")
    # Longer wall time for slow runners. Keep Lean's own resource limit unchanged.
    timeout = 60 if _nested_imports.get() or os.environ.get("ANYPROOF_LEAN_TIMEOUT_SECONDS") == "60" else 20
    with tempfile.TemporaryDirectory(prefix="anyproof-lean-") as tmp:
        path = Path(tmp) / "Claim.lean"
        path.write_text(code, encoding="utf8")
        try:
            proc = subprocess.run([str(LEAN), "-j2", "-t200000", str(path)], cwd=tmp,
                                  env={"HOME": tmp, "PATH": "/usr/bin:/bin", "LANG": "en_US.UTF-8"},
                                  stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            raise CheckerUnavailable(f"Lean timed out after {timeout} seconds. Proof withheld. Retry this claim separately when system load is lower.") from exc
    if proc.returncode != 0 or proc.stderr:
        raise ValueError("Lean rejected the arithmetic or its correspondence to compiled code. Proof withheld.")
    axioms = set()
    for line in proc.stdout.splitlines():
        match = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(match and match[1] in expected, "Unexpected Lean output. Proof withheld.")
        expected.remove(match[1])
        if match[2]:
            axioms.update(match[2].split(", "))
    require(not expected and axioms <= AXIOMS, "Missing theorem or unapproved Lean axiom.")
    return sorted(axioms)


def check_counterexample(raw, symbol, claim, requires, witness):
    """Check a single concrete violation in two instruction models, without running Python."""
    from . import affine_certificate
    require(sys.implementation.name == "cpython" and sys.version_info[:2] in ((3, 11), (3, 12))
            and len(raw) <= 65536, "Unsupported source or interpreter for counterexample checking.")
    affine_certificate.verify_witness(raw, symbol, claim, requires, witness)
    tree, module = affine_certificate.checked_compilation(raw, "<counterexample>")
    functions = module_functions(tree)
    names, _ = signature(functions[symbol])
    require(names == witness["parameters"], "Counterexample parameters changed.")
    values = witness["inputs"]
    env = dict(zip(names, values, strict=True))
    actual, expected = witness["actual"], witness["expected"]
    rule = ast.parse(claim, mode="eval").body
    require(isinstance(rule, ast.Compare) and len(rule.ops) == 1 and isinstance(rule.ops[0], ast.Eq)
            and isinstance(rule.left, ast.Name) and rule.left.id == "result", "Expected an integer equality.")
    variables = {name: f"x{i}" for i, name in enumerate(names)}
    expression(rule.comparators[0], variables)
    for text in requires:
        condition(ast.parse(text, mode="eval").body, variables)
    entry, = [c for c in module.co_consts if isinstance(c, types.CodeType) and c.co_name == symbol]
    require(not entry.co_names and list(entry.co_varnames[:entry.co_argcount + entry.co_kwonlyargcount]) == names,
            "Only local integer counterexamples are supported.")
    minor = sys.version_info.minor
    facts = []

    def table(items):
        return "[" + ",".join(f"some ({n} : Int)" if type(n) is int and n.bit_length() <= 512
                              else "none" for n in items) + "]"

    def observe(code, args, lookup, result):
        raw_code = code.co_code
        require(len(raw_code) <= 512 and type(result) is int and result.bit_length() <= 512,
                "Counterexample exceeds checking limits.")
        words = "[" + ",".join(f"({a},{b})" for a, b in zip(raw_code[::2], raw_code[1::2], strict=True)) + "]"
        tables = f"{minor} {table(code.co_consts)} {table(lookup)} []"
        fuel = len(raw_code) // 2
        fast = table(args)
        value = f"some ({result} : Int)"
        facts.append(f"executeWords {tables} {words} {fuel} 0 {fast} [] [] = {value}")
        facts.append(f"run ((decodeAt {tables} {fuel} {fast} [] {words}).getD .invalid) [] = {value}")

    def predicate(text, bindings, truth):
        code = compile(f"1 if ({text}) else 0", "<predicate>", "eval", dont_inherit=True, optimize=0)
        observe(code, [], [bindings[n] for n in code.co_names], truth)

    for text in requires:
        predicate(text, env, 1)
    observe(entry, values, [], actual)
    predicate(claim, {**env, "result": actual}, 0)
    predicate(claim, {**env, "result": expected}, 1)
    code = Path(__file__).with_name("Stack.lean").read_text(encoding="utf8")
    code += "\ntheorem concreteViolation :\n    " + " ∧\n    ".join(facts)
    code += " := by\n  exact ⟨" + ", ".join(["rfl"] * len(facts)) + "⟩\n#print axioms concreteViolation\n"
    code = defer_axiom_reports(code)
    axioms = run_lean(code, {"concreteViolation"})
    return dict(prover="Lean 4", compilation_check=COMPILATION_CHECK, theorem=code,
                theorem_sha256=digest(code.encode()), axioms=axioms,
                python_version=sys.version.split()[0], scope="One concrete input in two integer instruction models",
                trusted_boundary="Exact built-in integers, static bindings, sufficient resources, CPython compilation, "
                                 "instruction extraction and semantics, operand tables, Lean kernel and runtime")


def check(raw, symbol, claim, requires, artifact, *, sources=None, definitions_only=False):
    require(_LINKS not in artifact, "Unexpected import metadata.")
    if sources is not None:
        require({k: digest(v) for k, v in sources.items()} == artifact["files"], "Changed helper source.")
        artifact = dict(artifact)
        artifact[_LINKS] = link_modules(raw, artifact["entry"], sources, definitions_only=definitions_only)
    code = statement(raw, symbol, claim, requires, artifact)
    require(len(code) <= 32000, "Lean statement exceeds size limit.")
    if sources is not None:
        artifact[_LINKS] = link_modules(raw, artifact["entry"], sources, definitions_only=definitions_only)
    guard_log = []
    direct = check_streams(raw, symbol, claim, requires, artifact, code, guard_log=guard_log)
    declared = {(key, i, text) for key, entry in artifact.get("calls", {}).items()
                for i, text in enumerate(entry["requires"])}
    observed = {(row["helper"], row["position"], row["requirement"]) for row in guard_log}
    require(declared == observed, "Missing or changed helper guard correspondence.")
    # Preserve the independently generated instruction check as a verbatim suffix.
    code = defer_axiom_reports(code) + direct
    require(len(code) <= 64000, "Decoded Lean statement exceeds size limit.")
    expected = {"physicalReturn", "agreeSource", "agreeClaim", "decodedReturn", "anyproof", "sourceCorrespondence", "claimCorrespondence", "verifiedReturn"}
    for index in range(len(guard_log)):
        expected.update({f"guardParsed{index}", f"guardAgreement{index}"})
    expected.update(f"agreeInput{i}" for i in range(len(requires)))
    expected.update(f"input{i}Correspondence" for i in range(len(requires)))
    if requires:
        expected.update({"verifiedDomain", "decodedDomain", "physicalDomain"})
    if requires and ("feasible_input" in artifact or "theorem inhabitedDomain" in code):
        expected.add("inhabitedDomain")
    # Multi-module guard proofs can exceed the ordinary single-claim budget.
    token = _nested_imports.set(sources is not None and len(sources) > 2)
    try:
        axioms = run_lean(code, expected)
    finally:
        _nested_imports.reset(token)
    return dict(prover="Lean 4", compilation_check=COMPILATION_CHECK, axioms=sorted(axioms),
                helper_guard_proofs=guard_log,
                theorem=code, theorem_sha256=digest(code.encode()),
                correspondence="Lean checked compiled source, input and output stack programs",
                binary_refinement="Lean checked BINARY_OP tags 0, 2, 5, 10 against binarySpec for all stacks and continuations",
                branch_refinement="Lean checked comparison tags, branch polarity and local target offsets against branchSpec",
                control_flow="Lean checked raw streams, local slots, branch continuations, and direct helper slots and arities",
                direct_decoding="Lean checked the return claim against freshly decoded source, helper guards and predicates",
                instruction_agreement="Lean proved agreement with direct word execution for all integer inputs and predicate arguments",
                stream_binding="Recompiled input and compared instructions, constants, arguments, predicate names, helper slots and final theorem arguments",
                python_version=sys.version.split()[0],
                trusted_boundary=("Exact built-in integers, fixed module bindings, sufficient resources, "
                                  "CPython compiler, bytecode extraction, disassembler, binarySpec and branchSpec fidelity, "
                                  "executeWords fidelity to CPython, operand and helper tables, selection of helper contracts and parameter names, "
                                  "Lean kernel, standard library and runtime"))
