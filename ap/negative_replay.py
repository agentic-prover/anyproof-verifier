"""Replay a source counterexample without trusting a report's Lean text or invoking a solver."""
import json

from .core import digest, require

CATEGORIES = ("array_call_mismatch", "zero_divisor", "unsafe_element_range", "array_overflow", "index_sum_overflow")


def negative(report):
    return report.get("category") in CATEGORIES or any(
        key in report for key in ("counterexample_check", "counterexample_proof"))


def same(actual, expected):
    # Python equality alone admits true for 1 and floating-point values for integers.
    return json.dumps(actual, sort_keys=True, allow_nan=False) == json.dumps(expected, sort_keys=True, allow_nan=False)


def reconstruct(raw, lang, symbol, claim, rules, replay, *, saved=None):
    from . import array_sum, fill, index_step, loop, native_fill

    kind = replay.get("category")
    supported = lang == "python" if kind == "zero_divisor" else lang in native_fill.SCOPE
    require(supported and kind in CATEGORIES, "Unsupported negative certificate.")
    expected = dict(sha256=digest(raw), language=lang, symbol=symbol, claim=claim, requires=rules,
                    counterexample_check="kernel_checked", status="proof_withheld", end_to_end="not established")
    require(all(k in replay and same(replay[k], v) for k, v in expected.items()),
            "Changed source, symbol, claim, input domain or negative proof status.")
    require(not any(key in replay for key in ("proof", "save_args", "saved", "pending_saves")),
            "A counterexample cannot carry a positive receipt.")
    proof = replay.get("counterexample_proof")
    require(isinstance(proof, dict) and isinstance(replay.get("counterexample"), dict),
            "Missing counterexample or proof.")
    if "theorem" in proof:
        text = proof["theorem"]
        require(isinstance(text, str) and digest(text.encode()) == proof.get("theorem_sha256"),
                "Changed counterexample theorem text.")

    if kind == "array_call_mismatch":
        from . import array_call, caller_witness
        active = array_call.requirements(raw, lang, symbol, saved)
        require(active and same(replay["counterexample"].get("helper_requires"), active),
                "The array helper requirements changed or are unavailable.")
        fresh = caller_witness.report(raw, lang, symbol, claim, rules, active,
                                      suggest="compatible_subset" in replay)
        require(fresh is not None, "The current helper conditions do not reproduce this mismatch.")
    elif kind == "zero_divisor":
        fresh = fill.zero_report(raw, symbol, claim, rules)
        require(fresh.get("counterexample_check") == "kernel_checked",
                fresh.get("counterexample_reason", "Unable to check division fault."))
    elif kind == "unsafe_element_range":
        try:
            native_fill.prepare(raw, lang, symbol, claim, rules)
        except native_fill.UnsafeElementRange as exc:
            fresh = native_fill.overflow_report(raw, lang, symbol, claim, rules, exc,
                                                suggest="safe_subset" in replay)
            require(fresh.get("counterexample_check") == "kernel_checked",
                    fresh.get("counterexample_reason", "Unable to check overflow."))
            fresh.update(status="proof_withheld", end_to_end="not established", reason=str(exc))
        else:
            raise ValueError("The current array bounds do not reproduce the overflow.")
    elif kind == "array_overflow":
        parsed = array_sum.recognize(raw, lang, symbol)
        fields, modifier, _ = array_sum.validate(parsed, lang, claim, rules)
        require(parsed[-1], "Expected the original narrow accumulator.")
        fresh = array_sum.overflow(raw, lang, symbol, claim, rules, fields, modifier)
    else:
        names, _, _, _, _, body, lean, _, _ = loop.prepare(raw, lang, symbol, claim, rules)
        require(isinstance(body, index_step.Index), "Expected a signed index sum.")
        witness = replay["counterexample"]
        args, total = witness.get("inputs"), witness.get("expected")
        require(isinstance(args, dict) and set(args) == set(names) and
                all(type(n) is int and -2147483648 <= n <= 2147483647 for n in args.values())
                and type(total) is int and 2147483647 < total < 2**63, "Invalid signed index witness.")
        # Reuse the concrete point, never the proposed proof. Lean checks both
        # domain membership and the sum, even if several inputs could fail.
        point = [args[name] for name in names] + [0]*(3-len(names))
        fresh = index_step.failure(raw, lang, symbol, names, rules, claim, point, body, lean, total)

    for key in ("counterexample", "arithmetic_example", "proposed_requires", "scope", "safe_subset", "compatible_subset"):
        require((key in fresh) == (key in replay) and same(replay.get(key), fresh.get(key)),
                "Changed counterexample or proof scope.")
    rebuilt = fresh["counterexample_proof"].copy()
    if "theorem" not in proof:
        rebuilt.pop("theorem")
    require(same(proof, rebuilt), "Counterexample certificate differs from the reconstructed proof.")
    return fresh
