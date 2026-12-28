"""Source-bound, checked widening sums over immutable signed 32-bit inputs."""
import importlib
from pathlib import Path
import re

from . import kernel
from .native_names import UnsupportedBinding, check_names
from .core import digest, require

FORMAT = "anyproof-lean-machine-fold-v1"
FRAME = "anyproof-lean-machine-fold-frame-v1"
OUTCOMES = {"No side effects": "effects", "No exceptions for valid inputs": "raises"}
SCOPE = {
    "c": "C17, signed 32-bit int and 64-bit long long, no preprocessing changes. ",
    "cpp": "C++17, signed 32-bit int and 64-bit long long, no preprocessing changes. ",
    "java": "Non-null Java int array with signed 32-bit length and signed 64-bit long. ",
    "rust": "Immutable Rust i32 slice with at most 4294967295 elements and a valid usize length. ",
}
POINTER = ("readable means the first n elements belong to one live initialized int array, are "
           "properly aligned and readable throughout the call. For n zero no element is read. ")


def matches(raw, lang):
    return (lang in SCOPE and 0 < len(raw) <= 2048 and raw.isascii()
            and re.search(rb"\b(?:for|while)\b", raw) is not None and (b"long" in raw or b"i64" in raw))


def indexed_pattern(lang, tokens, narrow):
    """Propose a traversal. Lean independently reconstructs all original tokens."""
    condition = "while" in tokens
    postfix = "++" in tokens and tokens[tokens.index("++") - 1] not in (";", "{")
    explicit = tokens.count("=") > (2 if condition or lang != "rust" else 1)
    update = ("=acc = =acc +" if explicit else "=acc +=") + " =xs [ =item ]"
    if lang == "rust":
        ty = "i32" if narrow else "i64"
        start = f"?pub fn @fn ( @xs : & [ i32 ] ) -> i64 {{ let mut @acc : {ty} = 0 ; "
        head = ("let mut @item = 0 ; while =item < =xs . len ( ) { " if condition
                else "for @item in 0 . . =xs . len ( ) { ")
        body = update + (" ; " if narrow else " as i64 ; ")
        end = ("=item += 1 ; " if condition else "") + ("} =acc as i64 }" if narrow else "} =acc }")
    else:
        java = lang == "java"
        start = ("class @owner { ?public static long @fn ( int [ ] @xs ) { " if java else
                 "?static long long @fn ( const int * @xs , int @count ) { ")
        start += ("int" if narrow else "long" if java else "long long") + " @acc = 0 ; "
        bound = "=xs . length" if java else "=count"
        inc = "=item ++" if postfix else "++ =item"
        head = ("int @item = 0 ; while ( =item < " + bound + " ) { " if condition else
                "for ( int @item = 0 ; =item < " + bound + " ; " + inc + " ) { ")
        body = update + " ; "
        end = (inc + " ; " if condition else "") + "} return =acc ; }" + (" }" if java else "")
    return start + head + body + end, (condition, postfix, explicit)


def reverse_pattern(lang, tokens):
    """Propose decrement-before-load scans. The kernel rechecks the byte grammar."""
    explicit = tokens.count("=") > (3 if lang == "rust" else 2)
    update = ("=acc = =acc +" if explicit else "=acc +=") + " =xs [ =item ]"
    if lang == "rust":
        return ("?pub fn @fn ( @xs : & [ i32 ] ) -> i64 { let mut @acc : i64 = 0 ; "
                "let mut @item = =xs . len ( ) ; while =item > 0 { =item - = 1 ; "
                + update + " as i64 ; } =acc }"), (False, explicit)
    java = lang == "java"
    start = ("class @owner { ?public static long @fn ( int [ ] @xs ) { long " if java else
             "?static long long @fn ( const int * @xs , int @count ) { long long ")
    bound = "=xs . length" if java else "=count"
    post = tokens[tokens.index("-") - 1] != "{"
    dec = "=item - -" if post else "- - =item"
    return (start + "@acc = 0 ; int @item = " + bound + " ; while ( =item > 0 ) { "
            + dec + " ; " + update + " ; } return =acc ; }" + (" }" if java else "")), (post, explicit)


def parse(raw, lang, symbol, *, narrow=False, indexed=False, reverse=False):
    from tree_sitter import Language, Parser
    require(matches(raw, lang), "Expected a widening array sum.")
    root = Parser(Language(importlib.import_module("tree_sitter_" + lang).language())).parse(raw).root_node
    require(not root.has_error and root.named_child_count == 1, "Expected one complete declaration.")
    tokens = re.findall(r"[A-Za-z0-9_]+|\+\+|\+=|->|[^ \t\r\n]", raw.decode("ascii"))
    patterns = {
        "java": (r"class @owner { ?public static long @fn ( int [ ] @xs ) { long @acc = 0 ; "
                 r"for ( int @item : =xs ) { =acc += =item ; } return =acc ; } }"),
        "rust": (r"?pub fn @fn ( @xs : & [ i32 ] ) -> i64 { let mut @acc : i64 = 0 ; "
                 r"for & @item in =xs { =acc += =item as i64 ; } =acc }"),
    }
    pattern = patterns.get(lang, "?static long long @fn ( const int * @xs , int @count ) { "
                           "long long @acc = 0 ; for ( int @item = 0 ; =item < =count ; ++ =item ) "
                           "{ =acc += =xs [ =item ] ; } return =acc ; }")
    if reverse:
        require(not narrow and not indexed and (b"-=" if lang == "rust" else b"--") in raw,
                "Expected a single decrement before each read.")
        pattern, backwards = reverse_pattern(lang, tokens)
    elif indexed:
        pattern, traversal = indexed_pattern(lang, tokens, narrow)
        require(lang != "rust" or traversal[0] or b".." in raw, "Use an exclusive Rust range.")
    elif narrow:
        if lang == "rust":
            pattern = pattern.replace("@acc : i64", "@acc : i32").replace(
                "=item as i64 ; } =acc }", "=item ; } =acc as i64 }")
        else:
            pattern = pattern.replace("long long @acc" if lang != "java" else "long @acc", "int @acc")
    fields = {}
    modifier = False
    pos = 0
    for part in pattern.split():
        require(pos < len(tokens), "Incomplete array traversal.")
        value = tokens[pos]
        if part.startswith("?"):
            modifier = value == part[1:]
            if not modifier:
                continue
        elif part.startswith("@"):
            bindings = [v for k, v in fields.items() if k not in {"fn", "owner"}]
            require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", value) and value not in bindings
                    and value not in {"i32", "i64"}
                    and (part in {"@acc", "@item", "@owner", "@fn"}
                         or value not in {"result", "sum", "len", "readable"})
                    and "__" not in value, "Ambiguous or reserved array binding.")
            fields[part[1:]] = value
        else:
            expected = fields[part[1:]] if part.startswith("=") and len(part) > 1 else part
            require(value == expected, "Unsupported array operation, bound, index or accumulator.")
        pos += 1
    check_names(lang, fields["fn"], fields.values())
    actual = (fields["owner"] + "." if lang == "java" else "") + fields["fn"]
    require(pos == len(tokens) and symbol == actual, "Expected exactly the named array traversal.")
    xs = fields["xs"]
    if lang in ("c", "cpp"):
        n = fields["count"]
        rules = [f"0 <= {n}", f"readable({xs}, {n})"]
        claim = f"result == sum({xs}, {n})"
    else:
        rules = [f"{xs} != null"] if lang == "java" else [f"len({xs}) <= 4294967295"]
        claim = f"result == sum({xs})"
    if reverse:
        fields["reverse"] = backwards
    elif indexed:
        fields["traversal"] = traversal
    return fields, modifier, rules, claim


def recognize(raw, lang, symbol):
    if b"--" in raw or b"-=" in raw:
        return (*parse(raw, lang, symbol, reverse=True), False)
    first = None
    for indexed in (False, True):
        for narrow in (False, True):
            try:
                return (*parse(raw, lang, symbol, narrow=narrow, indexed=indexed), narrow)
            except UnsupportedBinding:
                raise
            except ValueError as exc:
                first = first or exc
    raise first


def source_reader(fields, narrow=False):
    if "reverse" in fields:
        require(not narrow, "A reverse scan requires a wide accumulator.")
        return "acceptsReverse " + " ".join(str(flag).lower() for flag in fields["reverse"])
    if "traversal" not in fields:
        return "narrowSource" if narrow else "acceptsArray"
    flags = ", ".join(str(flag).lower() for flag in fields["traversal"])
    return f"acceptsTraversal ⟨{flags}⟩ {str(narrow).lower()}"


def prepare(raw, lang, symbol, claim, rules):
    return validate(recognize(raw, lang, symbol), lang, claim, rules)


def validate(parsed, lang, claim, rules):
    fields, modifier, required, equation, narrow = parsed
    alternative = lang == "java" and rules == [fields["xs"] + " is not null"]
    require(rules == required or alternative, f"Review the required input domain before checking. Expected {required!r}.")
    if narrow:
        require(claim is None or claim == equation, "Only an exact sum can use this overflow diagnostic.")
    empty = lang == "java" and claim == f"len({fields['xs']}) == 0 implies result == 0"
    require(claim is None or claim == equation or empty or claim in OUTCOMES, "Unsupported array claim.")
    return fields, modifier, equation


def array_prelude(*extra, fields=None):
    root = Path(__file__).parent
    parts = ("Affine", "Syntax", "Bindings", "Invariant", "SequenceLoop", "SequenceSource",
             "MachineFold", "ArraySource", *extra)
    if fields and "traversal" in fields:
        parts += ("Traversal",)
    return "import Std\n" + "\n".join(
        (root / f"{part}.lean").read_text(encoding="utf8").removeprefix("import Std\n") for part in parts)


def module(raw, lang, symbol, claim, rules, fields, modifier):
    reverse = "reverse" in fields
    prelude = array_prelude("ReverseArray" if reverse else "ArrayFrame", fields=fields)
    ids = ", ".join(str(list(fields.get(key, "").encode())) for key in ("owner","fn","xs","count","acc","item"))
    inventory = {"AnyProof.Flow." + key for key in ("invariantSound", "indexedSound", "sumBounds",
                                                   "prefixSafe", "machineFold", "liftFold", "nativeUnique", "arraySound")}
    inventory.update({"checkedArray", "AnyProof.Flow.liftObservation", "AnyProof.Flow.arrayFrame"})
    if reverse:
        inventory = {"checkedArray", "AnyProof.Flow.reverseSound", "AnyProof.Flow.invariantSound"}
    text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedArray :
    {source_reader(fields)} {list(raw)} {list(symbol.encode())} {list(claim.encode())}
      {[list(rule.encode()) for rule in rules]} .{lang} ⟨{ids}⟩ {str(modifier).lower()} = true ∧
    {"reverseContract" if reverse else "arrayContract"} .{lang} := by
  exact ⟨by decide, {"reverseSound" if reverse else "arrayFrame"} _⟩
"""
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def prove(raw, lang, symbol, claim, rules, replay):
    parsed = recognize(raw, lang, symbol)
    fields, modifier, _ = validate(parsed, lang, claim, rules)
    if parsed[-1]:
        require(replay is None, "A narrow accumulator cannot replay a widening proof.")
        return overflow(raw, lang, symbol, claim, rules, fields, modifier)
    text, inventory = module(raw, lang, symbol, claim, rules, fields, modifier)
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  requires=rules, claim=claim)
    receipt = dict(format=FRAME if claim in OUTCOMES else FORMAT, parameters=[fields[k] for k in ("xs","count") if k in fields],
                   theorem_sha256=digest(text.encode()))
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k,v in header.items()),
                "Array source or claim changed.")
        proof = replay.get("proof")
        require(isinstance(proof, dict) and all(proof.get(k) == v for k,v in receipt.items())
                and proof.get("theorem", text) == text, "Array proof changed.")
    axioms = kernel.check_lean_module(text, inventory)
    scope = (SCOPE[lang] + (POINTER if lang in ("c", "cpp") else "") +
             "Assumes a well-formed standalone definition, stable inputs, the restricted source model, "
             "compiler, runtime and Lean kernel. Excludes resource failures and asynchronous interruption.")
    return dict(**header, end_to_end="not established", scope=scope,
                proof=dict(**receipt, prover="Lean 4", theorem=text, axioms=axioms, trusted_boundary=scope,
                           source_check="Lean checked the complete token stream and ordered input conditions.",
                           contract_check=("Each decrement, indexed read and signed 64-bit suffix sum is in range."
                                           if "reverse" in fields else
                                           "Each read, index increment and signed 64-bit prefix sum is in range.")))


def suggestion(db, contract):
    """Only propose a new obligation. Existing intent always takes precedence."""
    from .verified import LANG
    path = contract["path"]
    lang = LANG.get(Path(path).suffix)
    if lang not in SCOPE or len(contract["units"]) != 1:
        return {}
    symbol, = contract["units"]
    unit = contract["units"][symbol]
    if unit.get("clauses") or unit.get("waived") or unit.get("translation_issue"):
        return {}
    try:
        with (db.root / db.relative(path)).open("rb") as stream:
            raw = stream.read(2049)
        if digest(raw) != contract["sha256"] or not matches(raw, lang):
            return {}
        _, _, rules, result, _ = recognize(raw, lang, symbol)
        return dict(symbol=symbol, status="proposal_only", requires=rules, ensures=[result],
                    guidance="Compare each condition with callers. Never narrow the requirement for a proof. "
                             + SCOPE[lang] + (POINTER if lang in ("c", "cpp") else ""))
    except (OSError, ValueError, ImportError, TypeError, RecursionError, OverflowError):
        return {}


def overflow(raw, lang, symbol, claim, rules, fields, modifier):
    """A witness cannot be saved or replayed as a positive proof."""
    prelude = array_prelude("ArrayOverflow", fields=fields)
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("owner","fn","xs","count","acc","item"))
    text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedOverflow :
    {source_reader(fields, True)} {list(raw)} {list(symbol.encode())} {list(claim.encode())}
      {[list(rule.encode()) for rule in rules]} .{lang} ⟨{ids}⟩ {str(modifier).lower()} = true ∧
    narrowWitness .{lang} [2147483647,1] := by
  exact ⟨by decide, narrowFault _⟩
#print axioms AnyProof.Flow.narrowFault
#print axioms checkedOverflow
"""
    axioms = kernel.check_lean_module(text, {"AnyProof.Flow.narrowFault", "checkedOverflow"})
    inputs = {fields["xs"]: [2147483647, 1]}
    if lang in ("c", "cpp"):
        inputs[fields["count"]] = 2
        outcome = {"behavior": "undefined signed overflow"}
    elif lang == "java":
        outcome = {"behavior": "signed wraparound", "actual": -2147483648}
    else:
        outcome = {"checked": "panic", "unchecked": -2147483648}
    return dict(status="proof_withheld", category="array_overflow", symbol=symbol, language=lang,
                sha256=digest(raw), claim=claim, requires=rules, end_to_end="not established",
                reason="The second addition overflows the 32-bit accumulator before the return conversion.",
                next_step="Accumulate in a signed 64-bit variable. In Rust widen each element before adding.",
                counterexample=dict(inputs=inputs, expected=2147483648, **outcome),
                scope=SCOPE[lang] + (POINTER if "count" in fields else "") +
                      "Restricted source model with stable input and standard integer operations. No execution.",
                counterexample_check="kernel_checked",
                counterexample_proof=dict(theorem=text, theorem_sha256=digest(text.encode()),
                                          prover="Lean 4", axioms=axioms))
