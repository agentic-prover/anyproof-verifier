"""The forwarding function must discharge the current helper requirements."""
import tempfile
import unittest
from pathlib import Path

from test_indexed_arithmetic import CASES, update
from ap import array_call, contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters

CELL = "each(values, start, stop)"


def example(lang, mode="interval"):
    name, helper = CASES[lang]
    body = update(lang, "-=", mode)
    caller = body.split(b"fill(")[0].split(b"class Fills { ")[-1]
    caller += b"apply(" + body.split(b"fill(")[1].split(b"{")[0]
    args = {"whole": b"", "leading": b"stop, ", "interval": b"start, stop, "}[mode]
    caller += b"{ fill(values, " + args + b"value); }"
    raw = body+b"\n"+caller if lang != "java" else body[:-1]+caller+b"}"
    *_, domain, claim = native_fill.inspect_fill(body, lang, helper)
    return name, raw, helper.replace("fill", "apply"), domain[:-1], claim


class CallerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_forward_suggestion(self):
        for lang, (_, helper) in CASES.items():
            name, raw, sym, access, claim = example(lang)
            (self.db.root / name).write_bytes(raw)
            saved, _ = contracts.refresh(self.db, name)
            self.assertEqual(native_fill.review(self.db, saved), (True, {}))
            rules = access+["value >= 0"]
            contracts.specify(self.db, name, helper, requires=rules)
            saved = contracts.load(self.db, name)
            path = contracts.file_for(self.db, name)
            before = path.read_bytes()
            writes, proposal = native_fill.review(self.db, saved)
            self.assertTrue(writes)
            self.assertEqual(proposal["symbol"], sym)
            self.assertEqual(proposal["helper"], helper)
            self.assertEqual(proposal["status"], "proposal_only")
            self.assertEqual(proposal["requires"], rules+[f"{CELL} >= -2147483648 + value"])
            self.assertEqual(proposal["ensures"], [claim])
            self.assertEqual(before, path.read_bytes())
            contracts.specify(self.db, name, sym, ensures=[claim])
            self.assertEqual(native_fill.review(self.db, contracts.load(self.db, name)), (True, {}))

    def test_forward_reader(self):
        for lang in CASES:
            for mode in ["interval","leading"] + (["whole"] if lang in ("java","rust") else []):
                _, raw, sym, access, claim = example(lang, mode)
                self.assertEqual(verified.infer(raw, lang, sym, access), claim)
            _, raw, sym, access, claim = example(lang)
            for other in [raw.replace(b"start, stop, value);", b"stop, start, value);"),
                          raw.replace(b"value);", b"0);"), raw.replace(b"{ fill(", b"{ apply("),
                          raw.replace(b"{ fill(", b"{ value++; fill("), raw+b";"]:
                self.assertNotEqual(raw, other)
                with self.assertRaises(ValueError):
                    array_call.split(other, lang, sym)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_forward_languages(self):
        for lang in CASES:
            name, raw, sym, access, claim = example(lang)
            (self.db.root / name).write_bytes(raw)
            rules = access+["value >= 0", f"{CELL} >= value"]
            result = verified.check(self.db, name, sym, None, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["claim"], claim)
            self.assertEqual(result["proof"]["helper"], CASES[lang][1])
            self.assertIn("forwardSound", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_forward_storage(self):
        name, raw, sym, access, claim = example("cpp")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        conditions = access + ["value >= -1", f"{CELL} >= 0"]
        contracts.specify(self.db, name, "fill", requires=conditions)
        contracts.specify(self.db, name, sym, requires=access+["value >= 0", f"{CELL} >= value"], ensures=[claim])
        plan = planner.source_plan(self.db, name, sym, claim)
        self.assertEqual(plan["origin"], "source_contract")
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        current = contracts.load(self.db, name)["units"][sym]
        self.assertEqual(contracts.state(current), "checked")
        contracts.specify(self.db, name, "fill", requires=["value > 0"])
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][sym]), "checked")
        path = contracts.file_for(self.db, name)
        before = path.read_bytes()
        result = verified.check(self.db, name, sym)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(before, path.read_bytes())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_forward_boundary(self):
        _, raw, sym, access, claim = example("rust")
        # On a nonempty slice these imply value >= 0. Empty slices allow negative values.
        rules = access+[f"{CELL} >= 0", f"{CELL} == value"]
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "rust", sym, claim, rules, helper_rules=access+["value >= 0"])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "rust", sym, claim, rules, helper_rules=access+[f"{CELL} > 0"])
        bad = raw.replace(b"start, stop, value);", b"stop, start, value);")
        prepared = array_call.prepare(raw, "rust", sym, claim, rules, [])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*array_call.module(bad, "rust", sym, claim, rules, [], prepared))
