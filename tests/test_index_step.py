"""Index-dependent sums, native arithmetic faults, and receipt freshness."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, index_step, kernel, loop, planner, verified
from ap.frontends import adapters
from ap.core import Project
from test_counted_loop import SOURCES

CLAIM = "result == n * (n - 1) // 2"
RULES = ["0 <= n <= 65536"]


def source(lang):
    return (SOURCES[lang].replace("+= 2", "+= i").replace("for _ in", "for i in")
            .replace("n - used", "n").replace("n-used", "n").encode())


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class IndexChecks(unittest.TestCase):
    def test_index_sum_languages(self):
        for lang in SOURCES:
            symbol = "Count.count" if lang == "java" else "count"
            raw = source(lang)
            self.assertEqual(verified.infer(raw, lang, symbol, RULES), CLAIM)
            report = verified.prove(raw, lang, symbol, CLAIM, RULES)
            self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
            self.assertEqual(report["proof"]["format"], index_step.FORMAT)
            self.assertEqual(report["end_to_end"], "not established")
            self.assertEqual("bytecode_proof" in report, lang == "python")
            if lang != "python":
                self.assertEqual(report["proof"]["limit_cap"], 65536)
                bad = verified.prove(raw, lang, symbol, CLAIM, ["0 <= n <= 65537"])
                self.assertEqual(bad["status"], "proof_withheld")
                self.assertNotIn("proof", bad)
                self.assertEqual(bad["counterexample_check"], "kernel_checked")
                self.assertEqual(bad["counterexample"]["inputs"]["n"], 65537)
                self.assertEqual(bad["counterexample"]["expected"], 2147516416)
        with self.assertRaises(ValueError):
            loop.parse(source("rust").replace(b"for i in", b"for _ in").replace(b"+= i", b"+= _"), "rust", "count")

    def test_index_sum_domains(self):
        raw = source("python").replace(b"total = 0", b"total = 7").replace(b"range(n)", b"range(n - used)")
        claim = verified.infer(raw, "python", "count", [])
        self.assertEqual(claim, "result == (7) + max((n - used), 0) * (max((n - used), 0) - 1) // 2")
        self.assertEqual(verified.prove(raw, "python", "count", claim, [])["status"], "kernel_checked")
        wrong = verified.prove(source("python"), "python", "count", CLAIM, ["n == -1"])
        self.assertEqual(wrong["model_witness"]["n"], -1)
        for lang, claim in (("python", "No side effects"), ("c", "No exceptions for valid inputs")):
            result = verified.prove(source(lang), lang, "count", claim, RULES)
            self.assertEqual(result["proof"]["format"], loop.FRAME)
            self.assertEqual(result["proof"]["machine_theorem"], "AffineVC.indexSound")

    def test_index_sum_equivalence(self):
        raw = source("java")
        rules = ["0 <= n", "n <= 65536"]
        for claim in ("2 * result == n * (n - 1)", "result == n * (n - 1) / 2"):
            checked = verified.prove(raw, "java", "Count.count", claim, rules)
            self.assertEqual(checked["status"], "kernel_checked")
            self.assertIn("exactIndexExec true", checked["proof"]["theorem"])
            with self.assertRaises(ValueError):
                verified.prove(raw.replace(b"total = 0", b"total = 1"), "java", "Count.count", claim, rules)
            with self.assertRaises(ValueError):
                verified.prove(raw, "java", "Count.count", claim.replace("- 1", "+ 1"), rules)
        with self.assertRaises(ValueError):
            verified.prove(source("python"), "python", "count", "result == n * (n - 1) / 2", rules)

    def test_index_sum_mutations(self):
        def reject(text, old, new):
            names = {s.split()[-1] for s in text.splitlines() if s.startswith("#print axioms")}
            self.assertEqual(text.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), names)
        raw = source("python")
        text = verified.prove(raw, "python", "count", CLAIM, RULES)["proof"]["theorem"]
        reject(text, "(124, 3), (122, 13)", "(124, 1), (122, 13)")
        reject(text, str(list(raw)), str(list(raw.replace(b"+= i", b"+= n"))))
        reject(text, str(list(CLAIM.encode())), str(list(CLAIM.replace("- 1", "+ 1").encode())))
        reject(text, "n * (n-1) / 2", "n * (n+1) / 2")
        fault = verified.prove(source("c"), "c", "count", CLAIM, ["n == 65537"])
        reject(fault["counterexample_proof"]["theorem"], "= 2147516416 ∧", "= 2147516417 ∧")

    def test_index_sum_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            path = "count.c"
            raw = source("c")
            (root / path).write_bytes(raw)
            contracts.refresh(db, path)
            contracts.specify(db, path, "count", requires=RULES, ensures=[CLAIM])
            plan = planner.source_plan(db, path, "count", CLAIM)
            self.assertIsNotNone(plan)
            result = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, path)["units"]["count"]), "checked")
            (root / path).write_bytes(raw.replace(b"+= i", b"+= used"))
            self.assertEqual(contracts.state(contracts.load(db, path)["units"]["count"]), "stale")
