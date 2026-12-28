"""Propose native interval fills and require the independent Lean source reader."""
import importlib
from pathlib import Path
import re
from typing import NamedTuple

from . import kernel, related_inputs
from .core import digest, require
from .native_names import check_names

FORMAT = "anyproof-lean-native-fill-v1"
ADJUST_FORMAT = "anyproof-lean-indexed-arithmetic-v1"
SCOPE = {
    "c": "C17 with 32-bit int. ", "cpp": "C++17 with 32-bit int. ",
    "java": "Non-null Java int[] and signed int bounds. ",
    "rust": "Exclusive Rust &mut [i32] with 64-bit usize bounds. ",
}
POINTER = ("writable(p, n) means an aligned, live, initialized int array writable through element n-1 "
           "with valid pointer arithmetic. A zero count requires no access. ")


def matches(raw, lang):
    return (lang in SCOPE and len(raw) <= 2048 and raw.isascii()
            and (b"&" in raw and b"mut" in raw if lang == "rust" else b"void" in raw)
            and re.search(rb"\]\s*[+*-]?=(?!=)", raw) is not None)


def pattern(lang, mode, condition, post, bare=False, cached=False, utility=False):
    bounds = {"whole": [], "leading": ["hi"], "interval": ["lo", "hi"]}[mode]
    start = "=lo" if mode == "interval" else "0"
    store = "=buf [ =idx ] = =val ;"
    if lang == "rust":
        header = "?pub fn @fn ( @buf : & mut [ i32 ] , "
        header += "".join(f"@{n} : usize , " for n in bounds) + "@val : i32 ) { "
        end = "=hi" if bounds else "=buf . len ( )"
        if condition:
            body = f"let mut @idx = {start} ; while =idx < {end} {{ {store} =idx += 1 ;"
        else:
            body = f"for @idx in {start} . . {end} {{ {store}"
        return header + body + " } }"
    java = lang == "java"
    header = ("class @owner { ?public static void @fn ( int [ ] @buf " if java else
              "?static void @fn ( int * @buf ")
    if utility:
        header = "public final class @owner { private =owner ( ) { } ?public static void @fn ( int [ ] @buf "
    header += "".join(f", int @{n} " for n in bounds) + ", int @val ) { "
    end = "=hi" if bounds else "=buf . length"
    inc = "=idx ++" if post else "++ =idx"
    init = f"int @idx = {start} ;"
    if cached:
        init = f"int @idx = {start} , @cache = =buf . length ;"
        end = "=cache"
    if condition:
        body = f"{init} while ( =idx < {end} ) {{ {store} {inc} ;"
    else:
        if bare:
            return header + f"for ( {init} =idx < {end} ; {inc} ) {store} }} }}"
        body = f"for ( {init} =idx < {end} ; {inc} ) {{ {store}"
    return header + body + " } }" + (" }" if java else "")


def inspect_fill(raw, lang, symbol):
    from tree_sitter import Language, Parser
    require(matches(raw, lang), "Expected an integer array fill.")
    from . import array_call
    if array_call.matches(raw, lang) and array_call.is_helper(raw, symbol):
        return array_call.inspect_helper(raw, lang, symbol)
    root = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(raw).root_node
    text = raw.decode("ascii")
    package = None
    public = False
    if lang == "java":
        text = text.lstrip(" \t\r\n")
        header = re.match(r"package ([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*);", text)
        if header:
            package = header[1].split(".")
            check_names(lang, package[0], package[1:])
            text = text[header.end():].lstrip(" \t\r\n")
        public = bool(re.match(r"public [ \t\r\n]*class\b", text))
        if public:
            text = text[len("public "):]
        expected = (["package_declaration"] if package else []) + ["class_declaration"]
        require([c.type for c in root.named_children] == expected, "Expected one Java class and optional package.")
    require(not root.has_error and root.named_child_count == 1 + bool(package), "Expected one complete native fill.")
    if lang == "java" and "/" in text:
        require("\\" not in text, "Unsupported Java escape.")
        text = re.sub(r"/\*(?=\*)(.*?)\*/", " ", text, count=1, flags=re.S)
        require("/" not in text, "Expected one Java documentation comment.")
    tokens = re.findall(r"[A-Za-z0-9_]+|\+\+|[+*-]=|[^ \t\r\n]", text)
    condition = "while" in tokens
    post = "++" in tokens and tokens[tokens.index("++") - 1] != ";"
    if lang == "rust":
        require(condition or b".." in raw, "Expected an exclusive range.")
    loop = tokens.index("for") if "for" in tokens else len(tokens)
    cached = lang == "java" and "," in tokens[loop:]
    utility = lang == "java" and tokens[:3] == ["public", "final", "class"]
    bare = lang == "java" and not condition and tokens.count("{") == 2 + int(utility)
    count = tokens.count(",") - int(cached)
    require(count in ((2, 3) if lang in ("c", "cpp") else (1, 2, 3)), "Unsupported fill parameters.")
    mode = ("whole", "leading", "interval")[count-1]
    template = pattern(lang, mode, condition, post, bare, cached, utility)
    update = re.search(r"\]\s*(?:([+*-])=|=\s*\w+\s*\[\s*\w+\s*\]\s*([+*-]))", text)
    if update:
        sign = update[1] or update[2]
        assignment = sign + "=" if update[1] else "= =buf [ =idx ] " + sign
        template = template.replace("] = =val ;", "] " + assignment + " =val ;")
    parts = template.split()
    require(not cached or (mode == "whole" and not condition), "Expected an immutable array length.")
    fields = {}
    pos = 0
    for part in parts:
        require(pos < len(tokens), "Incomplete fill body.")
        token = tokens[pos]
        if part.startswith("?"):
            exported = token == part[1:]
            if not exported:
                continue
        elif part.startswith("@"):
            require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", token) and "__" not in token,
                    "Unsupported fill identifier.")
            fields[part[1:]] = token
        else:
            expected = fields[part[1:]] if part.startswith("=") and len(part) > 1 else part
            require(token == expected, "Unsupported fill range, index, value or control flow.")
        pos += 1
    fn = fields["fn"]
    check_names(lang, fn, fields.values())
    actual = fields["owner"] + "." + fn if lang == "java" else fn
    require(pos == len(tokens) and symbol == actual, "Expected the exact named fill.")
    ids = [v for k, v in fields.items() if k not in ("fn", "owner")]
    visible = set(ids) - {fields.get("cache")}
    require(len(set(ids)) == len(ids) and not visible.intersection(
        {"old", "len", "writable", "fill_range", "result", "i32", "usize"}), "Ambiguous fill binding.")
    buf, val = fields["buf"], fields["val"]
    lo, hi = fields.get("lo", "0"), fields.get("hi", f"len({buf})")
    lower = lo + " <= " if mode == "interval" else ""
    if lang in ("c", "cpp"):
        rules = [f"0 <= {lower}{hi}", f"writable({buf}, {hi})"]
    else:
        rules = [f"{buf} != null"] if lang == "java" else []
        if mode != "whole":
            rules.append(("0 <= " if lang == "java" else "") + f"{lower}{hi} <= len({buf})")
    claim = f"{buf} == fill_range(old({buf}), {lo}, {hi}, {val})"
    if update:
        require(not set(ids).intersection({"add_range", "sub_range", "mul_range", "fits_mul32", "fits_add32", "fits_sub32"}),
                "Ambiguous indexed update binding.")
        op = {"+": "add", "-": "sub", "*": "mul"}[sign]
        fields.update(adjust=op, compound=bool(update[1]))
        rules.append(f"fits_{op}32({buf}, {lo}, {hi}, {val})")
        claim = f"{buf} == {op}_range(old({buf}), {lo}, {hi}, {val})"
    if package:
        fields["package"] = package
    if public:
        fields["public_class"] = True
    return fields, mode, (exported, condition, post, bare, utility), rules, claim


class UnsafeElementRange(ValueError):
    """One corner of the supplied bounds exceeds the signed result domain."""

    def __init__(self, x, v, y, bounds):
        self.bounds = bounds
        self.example = dict(element=x, operand=v, result=y)
        super().__init__(f"On a nonempty slice, element {x} and operand {v} give {y}, outside signed 32-bit range.")


class RangeSpec(NamedTuple):
    bounds: tuple[int, int]
    term: str
    form: str  # closed and interval preserve the previous proof encodings


def comparison_interval(rule, term):
    """Intersect exact comparisons with the machine type, preserving operand order."""
    clauses = rule.split(" and ")
    require(len(clauses) <= 8, "Use at most eight comparisons on one input.")
    low, high = -2147483648, 2147483647
    spec = None
    ops = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
    for clause in clauses:
        if clause.startswith(term + " "):
            first, pair = False, clause[len(term)+1:].split(" ")
        elif clause.endswith(" " + term):
            first, pair = True, clause[:-len(term)-1].split(" ")[::-1]
        else:
            raise ValueError(f"Expected a comparison on {term}.")
        require(len(pair) == 2 and pair[0] in ops and re.fullmatch(r"0|-?[1-9][0-9]{0,9}", pair[1]),
                f"Expected a signed integer comparison on {term}.")
        op, n = pair[0], int(pair[1])
        strict = len(op) == 1
        if (op[0] == "<") == first:
            low = max(low, n + strict)
        else:
            high = min(high, n - strict)
        current = f"(.compare .{ops[op]} ({n}) {str(first).lower()})"
        spec = current if spec is None else f"(.both {spec} {current})"
    require(low <= high, "No signed 32-bit value satisfies these comparisons.")
    return RangeSpec((low, high), spec, "comparisons")


def input_interval(rule, term):
    """Propose inclusive integer endpoints, retaining the exact comparison for Lean."""
    number = r"(0|-?[1-9][0-9]{0,9})"
    require(isinstance(rule, str), "Expected a text range.")
    point = re.fullmatch(re.escape(term) + " == " + number, rule)
    if point:
        a = b = int(point[1])
        spec = f"(.point ({a}))"
        closed = False
    else:
        match = re.fullmatch(number + " (<|<=) " + re.escape(term) + " (<|<=) " + number, rule)
        if not match:
            return comparison_interval(rule, term)
        low, high = int(match[1]), int(match[4])
        left, right = match[2] == "<", match[3] == "<"
        a, b = low + left, high - right
        spec = f"(.span ({low}) {str(left).lower()} ({high}) {str(right).lower()})"
        closed = not (left or right)
    require(-2147483648 <= a <= b <= 2147483647, "Expected a nonempty signed 32-bit interval.")
    return RangeSpec((a, b), spec, "closed" if closed else "interval")


class EmptyArrayRange(ValueError):
    """The supplied clauses cannot all hold on an active slice."""


class ArrayInputs(NamedTuple):
    entries: list[tuple[bool, RangeSpec]]
    cells: tuple[int, int]
    operands: tuple[int, int]
    missing: str | None

    @property
    def repeated(self):
        return len(self.entries) > (1 if self.missing else 2)


def input_groups(parsed, rules):
    """Preserve clause order while intersecting constraints on each input."""
    fields, _, _, domain, _ = parsed
    require("adjust" in fields and isinstance(rules, list) and rules != domain
            and len(domain) <= len(rules) <= len(domain)+15 and rules[:len(domain)-1] == domain[:-1],
            f"Keep the access rules and supply up to eight range clauses per input. Expected {domain!r}.")
    require("each" not in fields.values(), "Ambiguous element bound.")
    buf = fields["buf"]
    lo, hi = fields.get("lo", "0"), fields.get("hi", f"len({buf})")
    names = {True: f"each({buf}, {lo}, {hi})", False: fields["val"]}
    entries = []
    bounds = {}
    for rule in rules[len(domain)-1:]:
        require(isinstance(rule, str), "Expected a text range.")
        cell = "each(" in rule
        require(sum(side == cell for side, _ in entries) < 8, "Use at most eight clauses per array input.")
        spec = input_interval(rule, names[cell])
        entries.append((cell, spec))
        left, right = bounds.get(cell, (-2147483648, 2147483647))
        bounds[cell] = max(left, spec.bounds[0]), min(right, spec.bounds[1])
    for cell, (left, right) in bounds.items():
        if left > right:
            raise EmptyArrayRange(f"Conflicting conditions on {names[cell]} for a nonempty slice.")
    full = (-2147483648, 2147483647)
    missing = next((name for cell, name in names.items() if cell not in bounds), None)
    return ArrayInputs(entries, bounds.get(True, full), bounds.get(False, full), missing)


def signed_term(spec):
    return spec.term if spec.form == "comparisons" else f"(.interval {spec.term})"


def clause_evidence(groups, rules, lang, mode, ids, limits):
    root = Path(__file__).parent
    extra = "".join((root / f"{name}.lean").read_text(encoding="utf8")
                    for name in ("IntervalRules", "HalfBounds", "ArrayClauses"))
    entries = ", ".join(f"({str(cell).lower()}, {signed_term(spec)})" for cell, spec in groups.entries)
    binding = (f"exactClauses .{lang} .{mode} ⟨{ids}⟩ [{entries}] {limits} "
               f"{[list(r.encode()) for r in rules]}")
    equivalence = "clausesNormalize _ _ _ _ (by decide)"
    return extra, binding, f"⟨by decide, {equivalence}, {equivalence}⟩"


def signed_evidence(cell, operand, operand_first, rules, lang, mode, ids, limits):
    """Lean checks the written comparisons against the concrete signed endpoints."""
    def term(spec):
        if spec is None:
            return "none"
        return f"(some {signed_term(spec)})"

    root = Path(__file__).parent
    extra = "".join((root / f"{name}.lean").read_text(encoding="utf8")
                    for name in ("IntervalRules", "HalfBounds"))
    binding = (f"exactSignedRules .{lang} .{mode} ⟨{ids}⟩ {term(cell)} {term(operand)} "
               f"{str(operand_first).lower()} {limits} {[list(r.encode()) for r in rules]}")
    equivalence = "signedNormalize _ _ _ (by decide)"
    return extra, binding, f"⟨by decide, {equivalence}, {equivalence}⟩"


def interval_evidence(groups, rules, lang, mode, ids, limits):
    """Check both inclusion directions for successful updates and overflow witnesses."""
    if groups.repeated:
        return clause_evidence(groups, rules, lang, mode, ids, limits)
    if groups.missing:
        cell_known, spec = groups.entries[0]
        x, v = (spec, None) if cell_known else (None, spec)
        return signed_evidence(x, v, False, rules, lang, mode, ids, limits)
    operand_first = not groups.entries[0][0]
    specs = dict(groups.entries)
    cell, operand = specs[True], specs[False]
    if "comparisons" in (cell.form, operand.form):
        return signed_evidence(cell, operand, operand_first, rules, lang, mode, ids, limits)
    encoded = [list(r.encode()) for r in rules]
    if not operand_first and cell.form == operand.form == "closed":
        return "", f"boundedRules .{lang} .{mode} ⟨{ids}⟩ {limits} = {encoded}", "by decide"
    extra = Path(__file__).with_name("IntervalRules.lean").read_text(encoding="utf8")
    if operand_first:
        # Retain the supplied bytes in the theorem and permute only the final
        # two conjuncts in Lean, so a new condition can always be appended.
        encoded = (f"(match List.reverse ({encoded} : List Bytes) with "
                   "| x :: v :: rest => rest.reverse ++ [x, v] | _ => [])")
    binding = f"exactIntervals .{lang} .{mode} ⟨{ids}⟩ {cell.term} {operand.term} {limits} {encoded}"
    equivalence = "InputInterval.normalize _ _ _ (by decide)"
    return extra, binding, f"⟨by decide, {equivalence}, {equivalence}⟩"


def element_bounds(parsed, rules):
    fields, _, _, domain, _ = parsed
    if rules == domain:
        return None
    if related_inputs.matches(parsed, rules):
        problem = related_inputs.analyze(parsed, rules)
        if problem.fault:
            raise UnsafeElementRange(*problem.fault, (related_inputs.MIN, related_inputs.MAX)*2)
        return problem
    groups = input_groups(parsed, rules)
    cells, operands = groups.cells, groups.operands
    for x in cells:
        for v in operands:
            y = {"add": x + v, "sub": x - v, "mul": x * v}[fields["adjust"]]
            if not -2147483648 <= y <= 2147483647:
                require(not groups.missing, "The other input needs a narrower range than its signed type.")
                raise UnsafeElementRange(x, v, y, (*cells, *operands))
    return (*cells, *operands)


def source_literals(fields, flags):
    """Use identical name and layout encodings for positive and negative proofs."""
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("fn", "buf", "lo", "hi", "val", "idx"))
    style = ", ".join(str(flag).lower() for flag in flags) + ", " + str(list(fields.get("cache", "").encode()))
    owner = list(fields.get("owner", "").encode())
    return ids, style, owner


def java_owner(fields, raw):
    """Use the same package components for the source prefix and JVM owner."""
    if "package" not in fields and "public_class" not in fields:
        return "", str(list(raw))
    parts = [list(part.encode("ascii")) for part in fields.get("package", [])]
    public = str(fields.get("public_class", False)).lower()
    prelude = (Path(__file__).parent / "JavaOwner.lean").read_text(encoding="utf8")
    prelude += f"\nopen AnyProof.Flow\ndef declaredPackage : List Bytes := {parts}\ndef publicClass : Bool := {public}\n"
    return prelude, f"(namedJavaBody declaredPackage publicClass {list(raw)})"


def overflow_module(raw, lang, symbol, claim, rules, violation):
    """Reconstruct the exact source, contract and failing checked step in one declaration."""
    parsed = inspect_fill(raw, lang, symbol)
    fields, mode, flags, inputs, post = parsed
    require(claim == post and "adjust" in fields, "Expected the exact array update claim.")
    op = fields["adjust"]
    compound = str(fields["compound"]).lower()
    ids, style, owner = source_literals(fields, flags)
    point = tuple(violation.example[k] for k in ("element", "operand", "result"))
    require(len(violation.bounds) == 4 and all(type(n) is int and abs(n) <= 2**62
            for n in (*violation.bounds, *point)), "Invalid arithmetic witness.")
    if related_inputs.matches(parsed, rules):
        problem = related_inputs.analyze(parsed, rules)
        return related_inputs.evidence(raw, lang, symbol, claim, rules, parsed, problem, point)
    limits = " ".join(f"({n})" for n in violation.bounds)
    witness = " ".join(f"({n})" for n in point)
    root = Path(__file__).parent
    text = source_prelude() + "".join((root / (name + ".lean")).read_text(encoding="utf8")
                                     for name in ("IndexedArithmetic", "ElementDomain", "ElementOverflow"))
    groups = input_groups(parsed, rules)
    extra, binding, proof = interval_evidence(groups, rules, lang, mode, ids, limits)
    from . import array_call
    prefix, source = array_call.helper_source(fields, mode, lang, raw)
    text += prefix + extra + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedOverflow :
    adjustAccept .{lang} .{mode} .{op} {compound} {owner} ⟨{ids}⟩ ⟨{style}⟩ {source}
      {list(symbol.encode())} {list(claim.encode())} {[list(r.encode()) for r in inputs]} = true ∧
    {binding} ∧
    overflowWitness .{lang} .{mode} .{op} {limits} {witness} := by
  exact ⟨by decide, {proof}, refuteBounds _ _ _ _ _ _ _ _ _ _
    (by unfold overflowPair validLimits fits32; decide)⟩
#print axioms checkedOverflow
#print axioms AnyProof.Flow.refuteBounds
"""
    return text, {"checkedOverflow", "AnyProof.Flow.refuteBounds"}


def overflow_report(raw, lang, symbol, claim, rules, violation, *, suggest=True):
    parsed = inspect_fill(raw, lang, symbol)
    fields, mode, _, _, post = parsed
    require(claim is None or claim == post, "Expected the exact array update claim.")
    point = violation.example
    args = {fields["buf"]: [point["element"]], fields["val"]: point["operand"]}
    if mode == "interval":
        args[fields["lo"]] = 0
    if mode != "whole":
        args[fields["hi"]] = 1
    report = dict(category="unsafe_element_range", arithmetic_example=point, claim=post, requires=rules,
                  sha256=digest(raw), language=lang, symbol=symbol, counterexample_check="unchecked",
                  counterexample=dict(inputs=args, index=0, mathematical_result=point["result"]),
                  scope="One-element array in the restricted signed 32-bit source model. "
                        "Caller reachability, actual overflow behavior and binary execution are unchecked.",
                  next_step="Check whether this pair can occur together. Narrow the ranges only if callers guarantee them.")
    try:
        text, names = overflow_module(raw, lang, symbol, post, rules, violation)
        axioms = kernel.check_lean_module(text, names)
    except (ValueError, OSError, RecursionError, OverflowError) as exc:
        report["counterexample_reason"] = str(exc)[:240]
    else:
        report.update(counterexample_check="kernel_checked",
                      counterexample_proof=dict(prover="Lean 4", theorem=text,
                                                theorem_sha256=digest(text.encode()), axioms=axioms))
        if suggest and fields.get("adjust") in ("add", "sub"):
            from . import pair_repair
            try:
                report["safe_subset"] = pair_repair.suggestion(raw, lang, symbol, parsed, rules)
            except (ValueError, OSError, RecursionError, OverflowError):
                # The independently checked failure remains valid without a suggestion.
                pass
            else:
                conditions = " and ".join(report["safe_subset"]["append_requires"])
                report["next_step"] = (f"Check whether callers guarantee {conditions} in mathematical integers. "
                                       "Otherwise handle overflow in the implementation.")
    return report


def machine_domain(source, raw, lang, symbol, rules, result):
    """Retain both certificates when the source proof discharges a machine premise."""
    domain = inspect_fill(raw, lang, symbol)[-2]
    if domain != rules:
        require(source["requires"] == rules and source["proof"].get("derived_requires") == domain,
                "Missing proof of the machine arithmetic requirement.")
        result.update(domain_proof=source["proof"], derived_requires=domain)
    return domain


def prepare(raw, lang, symbol, claim, rules):
    parsed = inspect_fill(raw, lang, symbol)
    require(claim is None or claim == parsed[-1], "A fill changes its input. Check the exact post-state.")
    element_bounds(parsed, rules)
    return parsed


def source_prelude():
    """Share exactly the same source semantics across native, JVM and ARM proofs."""
    root = Path(__file__).parent

    def section(name, start=None, stop=None):
        text = (root / (name + ".lean")).read_text(encoding="utf8").removeprefix("import Std\n")
        return text[text.index(start) if start else 0:text.index(stop) if stop else None]

    end = "end AnyProof.Flow"
    return "\n".join([
        "import Std", section("Affine"), section("Syntax"),
        section("Bindings"), section("Invariant"),
        section("SequenceSource", stop="def declaration"), end,
        section("MachineFold", stop="def checkedAdd64"), end,
        section("ArraySource", stop="structure ArrayNames"),
        section("ArraySource", "theorem nativeUnique", "def arrayMeaning"), end,
        section("Fill", stop="def fillHeader"), section("Fill", "def fillDomain", "def fillCorrespondence"),
        section("Fill", "structure FillNames", "def fillText"), end,
        section("NativeFill"),
    ])


def typed_domain(parsed, rules, lang, ids, limits):
    """Discharge an absent comparison using the full type and the existing update theorem."""
    cell_known, spec = input_groups(parsed, rules).entries[0]
    mode, op = parsed[1], parsed[0]["adjust"]
    side = str(cell_known).lower()
    root = Path(__file__).parent
    extra = "".join((root / f"{name}.lean").read_text(encoding="utf8")
                    for name in ("IntervalRules", "TypedArray"))
    return extra + f"""
set_option maxRecDepth 4096 in
theorem checkedDomain :
    typedRules .{lang} .{mode} ⟨{ids}⟩ {side} {spec.term} = {[list(r.encode()) for r in rules]} ∧
    typedMeaning .{lang} .{mode} .{op} {side} {spec.term} := by
  exact ⟨by decide, typedAgreement _ _ _ _ _ {limits} (by decide)
    (boundedAgreement _ _ _ _ _ _ _
      (by unfold validLimits fits32; decide) (by unfold corners fits32; decide))⟩
"""


def module(raw, lang, symbol, claim, rules, parsed):
    fields, mode, flags, _, _ = parsed
    from . import array_call
    prefix, source = array_call.helper_source(fields, mode, lang, raw)
    prelude = source_prelude()
    if "chain" in fields:
        # Chains contain arithmetic updates only. Omit the unrelated
        # constant-fill machine while keeping the full source and word proof.
        prelude = prelude[:prelude.index("inductive StorePC")] + prelude[prelude.index("structure StoreStyle"):]
    prelude += prefix
    ids, style, owner = source_literals(fields, flags)
    if "adjust" in fields:
        bounds = element_bounds(parsed, rules) if len(rules) >= len(parsed[-2]) else None
        if isinstance(bounds, related_inputs.Related):
            return related_inputs.evidence(raw, lang, symbol, claim, rules, parsed, bounds)
        inputs = parsed[-2] if bounds else rules
        op = fields["adjust"]
        require(op in ("add", "sub", "mul") and type(fields["compound"]) is bool, "Unknown arithmetic update.")
        compound = str(fields["compound"]).lower()
        prelude += (Path(__file__).parent / "IndexedArithmetic.lean").read_text(encoding="utf8")
        text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedAdjustment :
    adjustAccept .{lang} .{mode} .{op} {compound} {owner} ⟨{ids}⟩ ⟨{style}⟩ {source}
      {list(symbol.encode())} {list(claim.encode())} {[list(r.encode()) for r in inputs]} = true ∧
    adjustMeaning .{lang} .{mode} .{op} := by
  exact ⟨by decide, adjustAgreement _ _ _⟩
"""
        inventory = {"checkedAdjustment"} | {"AnyProof.Flow." + key for key in
            ("indexedTranslation", "sweepSound", "storeNextExact", "adjustSimulation", "adjustAgreement")}
        if bounds:
            limits = " ".join(f"({n})" for n in bounds)
            text += (Path(__file__).parent / "ElementDomain.lean").read_text(encoding="utf8")
            groups = input_groups(parsed, rules)
            if len(groups.entries) == 1 and groups.entries[0][1].form != "comparisons":
                text += typed_domain(parsed, rules, lang, ids, limits)
                inventory.add("AnyProof.Flow.typedAgreement")
            else:
                extra, binding, proof = interval_evidence(groups, rules, lang, mode, ids, limits)
                text += extra + f"""
set_option maxRecDepth 4096 in
theorem checkedDomain :
    {binding} ∧
    boundedMeaning .{lang} .{mode} .{op} {limits} := by
  exact ⟨{proof}, boundedAgreement _ _ _ _ _ _ _
    (by unfold validLimits fits32; decide) (by unfold corners fits32; decide)⟩
"""
            inventory.update({"checkedDomain", "AnyProof.Flow.boundedAgreement", "AnyProof.Flow.rangeSafety", "AnyProof.Flow.betweenProducts"})
        return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory
    equivalence = """ ∧
    (∀ (xs : List Int) (v : Int) (out : List Int), xs.length ≤ storeCap .java → fits32 v →
      (Run (storeStep .java xs.length v) (.test 0 xs) out ↔ Run (liveStep v) (.test 0 xs) out))""" if "cache" in fields else ""
    witness = ", cachedLengthSound" if equivalence else ""
    text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedNativeFill :
    storeAccept .{lang} .{mode} {owner} ⟨{ids}⟩ ⟨{style}⟩ {source}
      {list(symbol.encode())} {list(claim.encode())} {[list(r.encode()) for r in rules]} = true ∧
    indexedNativeMeaning .{lang} .{mode} ∧ nativeFillMeaning .{lang} .{mode}{equivalence} := by
  exact ⟨by decide, indexedNativeAgreement _ _, nativeFillSound _ _{witness}⟩
"""
    inventory = {"checkedNativeFill"} | {"AnyProof.Flow." + key for key in
        ("cachedLengthSound", "invariantSound", "sweepSound", "nativeUnique", "storeNextExact", "storeSimulation", "indexedTranslation", "fillLowering", "indexedNativeAgreement", "nativeFillSound")}
    return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


WORD_LEMMAS = {"AnyProof.Flow.wordAdjustment", "AnyProof.Flow.adjustmentLaws"}


def compiled_words():
    """Share the direct operand semantics with JVM and ARM64 instruction proofs."""
    text = Path(__file__).with_name("WordAdjust.lean").read_text(encoding="utf8")
    return text[:text.index("def wordUpdate")] + "end AnyProof.Flow\n"


def word_module(text, inventory, lang, mode, op):
    """Specialize the word simulation to the same parsed source proof."""
    text += Path(__file__).with_name("WordAdjust.lean").read_text(encoding="utf8")
    text += f"""
theorem checkedWordAdjustment : wordMeaning .{lang} .{mode} .{op} :=
  wordAgreement checkedAdjustment.2
"""
    added = {"checkedWordAdjustment", "AnyProof.Flow.adjustmentLaws", "AnyProof.Flow.wordAdjustment",
             "AnyProof.Flow.wordUpdateStep", "AnyProof.Flow.runWords", "AnyProof.Flow.wordAgreement"}
    return text + "".join(f"#print axioms {name}\n" for name in sorted(added)), inventory | added


def prove(raw, lang, symbol, claim, rules, replay):
    parsed = prepare(raw, lang, symbol, claim, rules)
    require(claim is not None, "Supply the post-state.")
    text, inventory = module(raw, lang, symbol, claim, rules, parsed)
    fields = parsed[0]
    checked_text = text
    if "adjust" in fields:
        checked_text, inventory = word_module(text, inventory, lang, parsed[1], fields["adjust"])
        # Old receipts retain their exact source theorem and hash. Replay still
        # requires the stronger word simulation to pass in the current checker.
        prior = replay.get("proof") if isinstance(replay, dict) else None
        if not isinstance(prior, dict) or prior.get("theorem_sha256") != digest(text.encode()):
            text = checked_text
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    kind = ADJUST_FORMAT if "adjust" in fields else FORMAT
    if "forward" in fields:
        kind = "anyproof-lean-array-helper-v1"
    receipt = dict(format=kind, parameters=[fields[k] for k in ("buf","lo","hi","val") if k in fields],
                   theorem_sha256=digest(text.encode()))
    if rules != parsed[-2]:
        receipt["derived_requires"] = parsed[-2]
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k,v in header.items()),
                "Changed native fill claim or input.")
        proof = replay.get("proof")
        require(isinstance(proof, dict) and all(proof.get(k) == v for k,v in receipt.items())
                and proof.get("derived_requires") == receipt.get("derived_requires")
                and proof.get("theorem", text) == text, "Changed native fill certificate.")
    axioms = kernel.check_lean_module(checked_text, inventory)
    scope = (SCOPE[lang] + (POINTER if lang in ("c", "cpp") else "") +
             "Exclusive access, standard operations, well-formed standalone definition and no preprocessing "
             "changes. Assumes restricted source semantics and Lean kernel. Excludes compilation, linking, "
             "runtime and external failures. old denotes the original contents. Aliases observe the writes.")
    if "adjust" in fields:
        scope += (" Assumes signed two's-complement 32-bit elements and operand. The fits rule requires "
                  "each original element in the selected interval to produce a signed 32-bit result. "
                  "Lean checked direct 32-bit arithmetic against the source loop for all safe inputs. "
                  "No guarantee is made for overflowing inputs.")
    if "forward" in fields:
        scope = scope.replace("well-formed standalone definition", "well-formed local definitions")
        scope += (" This checks the first definition under its own requirements. "
                  "The forwarding caller must discharge them separately.")
    related = related_inputs.matches(parsed, rules)
    term = input_groups(parsed, rules).missing if "derived_requires" in receipt and not related else None
    if related:
        scope += (" Lean checked the joint comparisons on each original selected element and the shared "
                  "operand using mathematical integers. Callers must establish these comparisons.")
    elif term:
        scope += (f" Lean checked every signed 32-bit value of {term}. "
                  "Only the supplied comparisons and access conditions need caller review.")
    elif "derived_requires" in receipt:
        scope += (" Lean derived the signed result bound from the supplied operand range and the "
                  "original elements in the half-open interval. The caller must establish these input ranges.")
    return dict(**header, end_to_end="not established", scope=scope, proof=dict(
        **receipt, prover="Lean 4", theorem=text, axioms=axioms, trusted_boundary=scope,
        source_check="Lean checked the complete update tokens, input domain and updated slice.",
        contract_check="Each signed store is in bounds. Length and all other elements are unchanged."))


def review(db, contract):
    """Report likely writes even when existing intent suppresses new proposals."""
    from .verified import LANG
    path = contract["path"]
    lang = LANG.get(Path(path).suffix)
    if lang not in SCOPE:
        return False, {}
    writes = False
    try:
        with (db.root / db.relative(path)).open("rb") as stream:
            raw = stream.read(2049)
        writes = matches(raw, lang)
        if not writes or digest(raw) != contract["sha256"]:
            return writes, {}
        from . import array_call
        if array_call.matches(raw, lang):
            return True, array_call.suggestion(raw, lang, contract)
        targets = [name for name in contract["units"]
                   if lang != "java" or len(contract["units"]) == 1
                   or name.split(".")[0] != name.split(".")[-1]]
        if len(targets) != 1:
            return writes, {}
        symbol, = targets
        unit = contract["units"][symbol]
        if unit.get("clauses") or unit.get("waived") or unit.get("translation_issue"):
            return True, {}
        fields, _, _, rules, claim = inspect_fill(raw, lang, symbol)
        if "adjust" in fields:
            return True, dict(symbol=symbol, status="proposal_only", requires=rules, ensures=[claim],
                              guidance="Confirm exclusive access and check every original element in [start, stop). "
                                       "Each updated value must fit in a signed 32-bit integer. Other elements "
                                       "stay unchanged. " + (POINTER if lang in ("c", "cpp") else ""))
        return True, dict(symbol=symbol, status="proposal_only", requires=rules, ensures=[claim],
                          guidance="Confirm exclusive access. fill_range updates [start, stop) and preserves "
                                   "all other elements. " + (POINTER if lang in ("c", "cpp") else ""))
    except (OSError, ValueError, TypeError, ImportError, RecursionError, OverflowError):
        return writes, {}
