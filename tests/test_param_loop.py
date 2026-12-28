"""Variable-amount induction, overflow, claim binding and instruction drift."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, loop, planner, verified
from ap.core import Project
from ap.frontends import adapters
from test_counted_loop import SOURCES

RULES = ["0 <= n <= 1000", "-1000 <= used <= 1000"]
CLAIM = "result == n * used"


def source(lang):
    return SOURCES[lang].replace("+= 2", "+= used").replace("n - used", "n").replace("n-used", "n").encode()


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ParamChecks(unittest.TestCase):
    def test_param_languages(self):
        for lang in SOURCES:
            raw = source(lang)
            symbol = "Count.count" if lang == "java" else "count"
            claim = verified.infer(raw, lang, symbol, RULES)
            self.assertEqual(claim, CLAIM)
            result = verified.prove(raw, lang, symbol, claim, RULES)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["end_to_end"], "not established")
            self.assertEqual("bytecode_proof" in result, lang == "python")
            if lang != "python":
                self.assertEqual(result["proof"]["step_bounds"], [-1000, 1000])
                for amount in ("2147483647", "-2147483648"):
                    fail = verified.prove(raw, lang, symbol, claim, ["n == 2", "used == " + amount])
                    self.assertEqual(fail["status"], "proof_withheld")
                    self.assertEqual(fail["model_witness"]["n"], 2)
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, symbol, "result == n * n", RULES)
            with self.assertRaises(ValueError):
                loop.parse(raw.replace(b"+= used", b"+= i + used"), lang, symbol)

    def test_param_empty_and_offset(self):
        for initial, limit, amount, expected in [
            ("0", "n", "used", "max((n), 0) * used"),
            ("3", "n - used", "n", "(3) + max((n - used), 0) * n"),
            ("0", "2", "n", "(0) + (2) * n"),
            ("0", "n - used", "n", "(0) + max((n - used), 0) * n"),
        ]:
            raw = source("python").replace(b"= 0", b"= " + initial.encode()).replace(
                b"range(n)", f"range({limit})".encode()).replace(b"+= used", b"+= " + amount.encode())
            claim = verified.infer(raw, "python", "count", [])
            self.assertEqual(claim, "result == " + expected)
            self.assertEqual(verified.prove(raw, "python", "count", claim, [])["status"], "kernel_checked")
        bad = verified.prove(source("python"), "python", "count", CLAIM, ["n == -1", "used == 5"])
        self.assertEqual(bad["model_witness"], {"n": -1, "used": 5})

    def test_param_drift(self):
        raw = source("python")
        report = verified.prove(raw, "python", "count", CLAIM, RULES)
        code = report["proof"]["theorem"]
        inventory = {line.split()[-1] for line in code.splitlines() if line.startswith("#print axioms")}
        for old, new in (("(124, 1), (122, 13)", "(124, 0), (122, 13)"),
                         ("(124, 1), (122, 13)", "(100, 1), (122, 13)"),
                         (str(list(CLAIM.encode())), str(list(b"result == n * n"))),
                         (str(list(raw)), str(list(raw.replace(b"+= used", b"+= n"))))):
            self.assertEqual(code.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(code.replace(old, new), inventory)

    def test_param_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "count.c"
            raw = source("c")
            (root / name).write_bytes(raw)
            contracts.refresh(db, name)
            contracts.specify(db, name, "count", requires=RULES, ensures=[CLAIM])
            plan = planner.source_plan(db, name, "count", CLAIM)
            self.assertIsNotNone(plan)
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "checked")
            (root / name).write_bytes(raw.replace(b"+= used", b"+= n"))
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "stale")
