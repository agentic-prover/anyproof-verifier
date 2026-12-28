"""Reconstruct a compiled proof from explicitly supplied files and intent."""
import json
from pathlib import Path

from . import arm_object, jvm_array, verified
from .compiled_inputs import Inputs
from .core import digest, require

REPLAY = "Lean rechecked the source and compiled file against the supplied claim and ordered input rules."


def read_report(db, path):
    report = db.root / db.relative(path)
    require(report.is_file(), "Expected a local compiled certificate.")
    with report.open("rb") as stream:
        blob = stream.read(256001)
    require(len(blob) <= 256000, "Oversized compiled certificate.")
    return blob


def compare(saved, fresh):
    """Accept compact or full output. Never pass saved theorem text to Lean."""
    expected = dict(fresh)
    if "theorem" not in saved["proof"]:
        for key in ("proof", "domain_proof"):
            if key in expected:
                expected[key] = {k: v for k, v in expected[key].items() if k != "theorem"}
    # MCP adds display metadata. Recreate it from the fresh result on output.
    actual = dict(saved)
    actual.pop("next_step", None)
    if "theorem_omitted" in actual:
        require(actual.pop("theorem_omitted") is True and "theorem" not in saved["proof"],
                "Inconsistent compiled proof metadata.")
    require(actual.pop("replay", REPLAY) == REPLAY, "Invalid compiled replay label.")
    require(json.dumps(expected, sort_keys=True, allow_nan=False)
            == json.dumps(actual, sort_keys=True, allow_nan=False),
            "Compiled certificate differs from the reconstructed result. Check the pair again.")


def check(db, path, symbol, claim, rules, *, class_file=None, object_file=None, replay_path=None):
    """Keep compiled replay separate from saved source evidence, including on failures."""
    withheld = dict(status="proof_withheld", end_to_end="not established")
    try:
        require((class_file is None) != (object_file is None), "Supply exactly one class or object file.")
        java = class_file is not None
        binary = class_file if java else object_file
        checker = jvm_array.check if java else arm_object.check
        if replay_path is None:
            return checker(db, path, binary, symbol, claim, rules)
        require(isinstance(symbol, str) and symbol and isinstance(claim, str) and claim
                and isinstance(rules, list) and all(isinstance(rule, str) for rule in rules),
                "Supply the exact symbol, claim and ordered input rules independently for compiled replay.")
        rules = list(rules)
        binding = Inputs.capture(db, path)
        blob = read_report(db, replay_path)
        saved = json.loads(blob, object_pairs_hook=verified.replay_fields)
        require(isinstance(saved, dict) and saved.get("status") == "kernel_checked"
                and isinstance(saved.get("proof"), dict), "Expected a checked compiled certificate.")
        kind = "class" if java else "object"
        require(saved.get("path") == path and saved.get(kind+"_file") == binary,
                "Source or compiled path differs from the supplied pair.")
        require(saved.get("symbol") == symbol and saved.get("claim") == claim and saved.get("requires") == rules,
                "The symbol, claim or ordered input rules differ from the compiled certificate.")

        def snapshot():
            source = jvm_array.read_local(db, path, ".java" if java else Path(path).suffix, 2048)
            image = jvm_array.read_local(db, binary, ".class" if java else ".o", 4096 if java else 2048)
            return digest(source), digest(image)

        current = snapshot()
        changed = [key for key, value in zip(("sha256", kind+"_sha256"), current)
                   if saved.get(key) != value]
        if changed:
            withheld["hash_mismatch"] = changed
            inputs = " and ".join("source" if key == "sha256" else kind+" file" for key in changed)
            raise ValueError(f"Hash mismatch for {inputs}. Recheck the current pair without replay.")
        fresh = checker(db, path, binary, symbol, claim, rules, binding)
        require(fresh.get("status") == "kernel_checked",
                fresh.get("reason") or "Could not reconstruct the compiled proof.")
        compare(saved, fresh)
        require(snapshot() == current and read_report(db, replay_path) == blob,
                "Source, compiled file or certificate changed during replay. Retry.")
        binding.validate(db, path)
        return dict(fresh, replay=REPLAY)
    except (ValueError, TypeError, KeyError, OSError, RuntimeError, OverflowError, ImportError) as exc:
        return dict(withheld, reason=str(exc)[:260])
