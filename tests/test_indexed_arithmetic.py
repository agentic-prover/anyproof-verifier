"""Arithmetic on the old contents must never reuse a constant-fill receipt."""
from pathlib import Path
import tempfile
import unittest

from test_native_fill import CASES, fixture
from ap import contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


def update(lang, spelling, mode="interval", condition=False):
    return fixture(lang, mode, condition).replace(b"= value;", spelling.encode() + b" value;")


class IndexedArithmetic(unittest.TestCase):
    def test_adjust_domains(self):
        for lang, (_, symbol) in CASES.items():
            for mode in (["whole"] if lang in ("rust", "java") else []) + ["leading", "interval"]:
                for spelling in ("+=", "-=", "= values[i] +", "= values[i] -"):
                    for condition in (False, True):
                        raw = update(lang, spelling, mode, condition)
                        *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
                        op = "add" if "+" in spelling else "sub"
                        start = "start" if mode == "interval" else "0"
                        stop = "len(values)" if mode == "whole" else "stop"
                        args = f", {start}, {stop}, value)"
                        self.assertEqual(rules[-1], f"fits_{op}32(values" + args)
                        self.assertEqual(claim, f"values == {op}_range(old(values)" + args)
                        self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                        with self.assertRaises(ValueError):
                            native_fill.prepare(raw, lang, symbol, claim, rules[:-1])
                        with self.assertRaises(ValueError):
                            native_fill.prepare(raw, lang, symbol, claim.replace(op+"_", "fill_"), rules)
            raw = update(lang, "= values[i] +")
            for changed in (raw.replace(b"= values[i]", b"= values[start]"),
                            raw.replace(b"+ value;", b"+ value + value;")):
                with self.assertRaises(ValueError):
                    native_fill.inspect_fill(changed, lang, symbol)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_adjust_proofs(self):
        for lang, spelling in [("c", "+="), ("cpp", "-="), ("rust", "= values[i] +"),
                               ("java", "= values[i] -")]:
            symbol = CASES[lang][1]
            raw = update(lang, spelling, "whole" if lang in ("rust", "java") else "leading",
                         lang in ("rust", "cpp"))
            *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
            result = verified.prove(raw, lang, symbol, claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            self.assertEqual(result["proof"]["format"], native_fill.ADJUST_FORMAT)
            self.assertIn("adjustAgreement", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_adjust_drift(self):
        raw = update("c", "= values[i] +")
        parsed = native_fill.inspect_fill(raw, "c", "fill")
        rules, claim = parsed[-2:]
        for changed, post, domain in [
            (raw.replace(b"+ value", b"- value"), claim, rules),
            (raw.replace(b"= values[i]", b"= values[start]"), claim, rules),
            (raw, claim, rules[:-1]), (raw, claim.replace("add_range", "sub_range"), rules),
        ]:
            text, names = native_fill.module(changed, "c", "fill", post, domain, parsed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_adjust_save(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name, symbol = CASES["rust"]
            path = db.root / name
            path.write_bytes(update("rust", "+="))
            contract, _ = contracts.refresh(db, name)
            writes, offer = native_fill.review(db, contract)
            self.assertTrue(writes)
            self.assertEqual(offer["status"], "proposal_only")
            contracts.specify(db, name, symbol, requires=offer["requires"], ensures=offer["ensures"])
            args = db, name, symbol, offer["ensures"][0]
            plan = planner.source_plan(*args)
            result = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"][symbol]), "checked")
            path.write_bytes(update("rust", "-="))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})
