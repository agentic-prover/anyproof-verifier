"""The call syntax and both contracts must agree even across crossed lexical names."""
from pathlib import Path
import re
import tempfile
import unittest

from test_array_call import example, CASES
from ap import array_call, contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


def renamed(lang, mode="interval", roles=("data", "lo", "hi", "bias")):
    name, raw, sym, access, _ = example(lang, mode)
    head, tail = raw.split(b"apply(")
    names = dict(zip(("values", "start", "stop", "value"), roles))
    tail = re.sub(r"\b(?:values|start|stop|value)\b", lambda m: names[m[0]], tail.decode())
    return name, head+b"apply("+tail.encode(), sym, access


class BindingTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_bound_names(self):
        for lang in CASES:
            for mode in ["interval", "leading"] + (["whole"] if lang in ("java", "rust") else []):
                _, raw, sym, _ = renamed(lang, mode)
                start = "lo" if mode == "interval" else "0"
                stop = "len(data)" if mode == "whole" else "hi"
                claim = f"data == sub_range(old(data), {start}, {stop}, bias)"
                self.assertEqual(verified.infer(raw, lang, sym), claim)
            for invalid in ("lo", "fill", "old", "each", "and", "len", "x__y", "0"):
                _, raw, sym, _ = renamed(lang, roles=("data", "lo", "hi", invalid))
                with self.assertRaises(ValueError):
                    array_call.split(raw, lang, sym)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_bound_proposal(self):
        for lang, (_, helper) in CASES.items():
            name, raw, sym, access = renamed(lang, roles=("value", "stop", "start", "values"))
            (self.db.root / name).write_bytes(raw)
            contracts.refresh(self.db, name)
            original = access+["value >= 0", "each(values, start, stop) >= value"]
            contracts.specify(self.db, name, helper, requires=original)
            saved = contracts.load(self.db, name)
            _, proposal = native_fill.review(self.db, saved)
            self.assertEqual(proposal["status"], "proposal_only")
            self.assertEqual(proposal["requires"][-2:], ["values >= 0", "each(value, stop, start) >= values"])
            claim = "value == sub_range(old(value), stop, start, values)"
            self.assertEqual(proposal["ensures"], [claim])
            result = verified.check(self.db, name, sym, claim, proposal["requires"])
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["proof"]["helper_requires"], original)
            self.assertIn("checkedBoundCall", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_bound_mutations(self):
        _, raw, sym, access = renamed("rust")
        claim = "data == sub_range(old(data), lo, hi, bias)"
        rules = ["lo <= hi <= len(data)", "bias >= 0", "each(data, lo, hi) >= bias"]
        helper = access+["value >= 0"]
        prepared = array_call.prepare(raw, "rust", sym, claim, rules, helper)
        swapped = raw.replace(b"data, lo, hi, bias);", b"data, hi, lo, bias);")
        self.assertNotEqual(swapped, raw)
        for program, post, inputs, obligations in [
            (swapped, claim, rules, helper),
            (raw, claim.replace("bias", "value"), rules, helper),
            (raw, claim, rules[:-1]+["each(data, hi, lo) >= bias"], helper),
            (raw, claim, rules, access+["value > 0"]),
        ]:
            cert = array_call.module(program, "rust", sym, post, inputs, obligations, prepared)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*cert)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_bound_storage(self):
        name, raw, sym, access = renamed("java", "whole")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "Fills.fill", requires=access+["value >= 0"])
        _, proposal = native_fill.review(self.db, contracts.load(self.db, name))
        rules = ["data != null", "bias >= 0", "each(data, 0, len(data)) >= -2147483648 + bias"]
        self.assertEqual(proposal["requires"], rules)
        claim, = proposal["ensures"]
        contracts.specify(self.db, name, sym, requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, sym, claim)
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][sym]), "checked")
        contracts.specify(self.db, name, "Fills.fill", requires=["value > 0"])
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][sym]), "checked")
