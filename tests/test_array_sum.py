"""Native widening sums, input domains, semantic mutations and replay."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import array_sum, contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters

C = b"""long long total(const int *values, int n) {
    long long acc = 0;
    for (int i = 0; i < n; ++i) {
        acc += values[i];
    }
    return acc;
}
"""
JAVA = b"""class Totals {
    public static long total(int[] values) {
        long acc = 0;
        for (int value : values) {
            acc += value;
        }
        return acc;
    }
}
"""
RUST = b"""pub fn total(values: &[i32]) -> i64 {
    let mut acc: i64 = 0;
    for &value in values {
        acc += value as i64;
    }
    acc
}
"""
POINTER = ["0 <= n", "readable(values, n)"]
CASES = [
    ("total.c", C, "total", POINTER, "result == sum(values, n)"),
    ("total.cpp", C, "total", POINTER, "result == sum(values, n)"),
    ("Totals.java", JAVA, "Totals.total", ["values != null"], "result == sum(values)"),
    ("total.rs", RUST, "total", ["len(values) <= 4294967295"], "result == sum(values)"),
]


def narrow(raw):
    return (raw.replace(b"long long acc", b"int acc").replace(b"long acc", b"int acc")
            .replace(b"acc: i64", b"acc: i32").replace(b"value as i64;", b"value;")
            .replace(b"\n    acc\n", b"\n    acc as i64\n"))


@unittest.skipUnless(kernel.LEAN.is_file(), "Lean required")
class ArrayChecks(unittest.TestCase):
    def test_machine_array(self):
        for name, raw, symbol, rules, claim in CASES:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                db = Project(root, adapters())
                (root / name).write_bytes(raw)
                missing = verified.check(db, name, symbol)
                self.assertEqual(missing["status"], "proof_withheld")
                self.assertEqual(missing["category"], "array_input_scope")
                self.assertEqual(missing["proposed_requires"], rules)
                result = verified.check(db, name, symbol, requires=rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertTrue(result["review_intent"])
                self.assertEqual(result["claim"], claim)
                self.assertEqual(result["end_to_end"], "not established")
                saved, _ = contracts.refresh(db, name)
                self.assertIn(symbol, saved["units"])
                contracts.specify(db, name, symbol, requires=rules, ensures=[claim])
                plan = planner.source_plan(db, name, symbol, claim)
                self.assertIsNotNone(plan)
                receipt = contracts.save_proof(db, **plan["certify_args"])
                self.assertTrue(receipt.get("saved"), receipt.get("reason"))
                contracts.replay_lean.cache_clear()
                self.assertEqual(contracts.state(contracts.load(db, name)["units"][symbol]), "checked")
                (root / name).write_bytes(raw.replace(b"+=", b"-="))
                self.assertEqual(contracts.state(contracts.load(db, name)["units"][symbol]), "stale")

    def test_array_bindings(self):
        for path, raw, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(path).suffix]
            shared = raw.replace(b"total", b"sum").replace(b"acc", b"sum")
            result = verified.prove(shared, lang, symbol.replace("total", "sum"), claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            with self.assertRaises(ValueError):
                array_sum.parse(raw.replace(b"acc", b"values"), lang, symbol)
        self.assertFalse(array_sum.matches(b"long long format(int x) { return x; }", "c"))
        _, raw, symbol, rules, claim = CASES[3]
        fields, modifier, _ = array_sum.prepare(raw, "rust", symbol, claim, rules)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for source in (raw, narrow(raw)):
                (root / "total.rs").write_bytes(source.replace(b"acc", b"None"))
                for expected in (claim, None):
                    report = verified.check(db, "total.rs", symbol, expected, rules)
                    self.assertEqual(report["status"], "proof_withheld")
                    self.assertEqual(report.get("category"), "unsupported_binding", report)
                    self.assertIn("'None'", report["reason"])
                    self.assertNotIn("counterexample", report)
        for name in ("true", "return", "None", "Some", "Ok", "Err", "async", "Self"):
            bad = raw.replace(b"acc", name.encode())
            for source in (bad, narrow(bad)):
                with self.assertRaises(ValueError):
                    array_sum.recognize(source, "rust", symbol)
            if name in ("true", "return", "None"):
                # Bypass host validation. Lean must reject matching forged metadata too.
                forged = dict(fields, acc=name)
                text, names = array_sum.module(bad, "rust", symbol, claim, rules, forged, modifier)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(text, names)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    array_sum.overflow(narrow(bad), "rust", symbol, claim, rules, forged, modifier)

    def test_array_proposal(self):
        for name, raw, symbol, rules, claim in CASES:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                db = Project(root, adapters())
                f = root / name
                f.write_bytes(raw)
                c, _ = contracts.refresh(db, name)
                proposal = array_sum.suggestion(db, c)
                self.assertEqual(proposal["status"], "proposal_only")
                self.assertEqual(proposal["requires"], rules)
                self.assertEqual(proposal["ensures"], [claim])
                self.assertFalse(c["units"][symbol]["clauses"])
                contracts.specify(db, name, symbol, ensures=["result == 0"])
                self.assertFalse(array_sum.suggestion(db, contracts.load(db, name)))
                f.write_bytes(raw.replace(b"+=", b"-="))
                self.assertFalse(array_sum.suggestion(db, c))

    def test_array_outcomes(self):
        raw = JAVA.replace(b"acc", b"sum")
        name, symbol = "Totals.java", "Totals.total"
        claims = ["result == sum(values)", "len(values) == 0 implies result == 0", *array_sum.OUTCOMES]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            (root / name).write_bytes(raw)
            contracts.refresh(db, name)
            contracts.specify(db, name, symbol, requires=["values is not null"], ensures=claims[:2],
                              effects=[claims[2]], raises=[claims[3]])
            for claim in claims:
                plan = planner.source_plan(db, name, symbol, claim)
                self.assertIsNotNone(plan)
                saved = contracts.save_proof(db, **plan["certify_args"])
                self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"][symbol]), "checked")
        shared_name = JAVA.replace(b"acc", b"total")
        self.assertEqual(verified.prove(shared_name, "java", symbol, claims[0], ["values != null"])["status"],
                         "kernel_checked")
        for changed in (raw.replace(b"sum", b"values"), raw.replace(b"values", b"result"), raw.replace(b"sum +=", b"values[0] +=")):
            with self.assertRaises(ValueError):
                array_sum.parse(changed, "java", symbol)
        with self.assertRaises(ValueError):
            array_sum.prepare(raw, "java", symbol, claims[0], ["values is null"])

    def test_array_overflow(self):
        for name, raw, symbol, rules, claim in CASES:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                db = Project(root, adapters())
                bad = narrow(raw)
                (root / name).write_bytes(bad)
                no_rules = verified.check(db, name, symbol, claim)
                self.assertNotIn("counterexample", no_rules)
                self.assertEqual(no_rules.get("category"), "array_input_scope")
                contracts.refresh(db, name)
                contracts.specify(db, name, symbol, requires=rules, ensures=[claim])
                before = contracts.file_for(db, name).read_bytes()
                report = contracts.certify_file(db, name)
                row, = report["results"]
                self.assertEqual(row["status"], "proof_withheld")
                self.assertNotIn("save_args", row)
                self.assertEqual(row.get("counterexample_check"), "kernel_checked", row.get("reason"))
                ex = row["counterexample"]
                self.assertEqual(ex["expected"], 2147483648)
                self.assertEqual(ex["inputs"]["values"], [2147483647, 1])
                if name.endswith(".java"):
                    self.assertEqual(ex["actual"], -2147483648)
                elif name.endswith(".rs"):
                    self.assertEqual((ex["checked"], ex["unchecked"]), ("panic", -2147483648))
                else:
                    self.assertEqual(ex["inputs"]["n"], 2)
                    self.assertNotIn("actual", ex)
                self.assertEqual(before, contracts.file_for(db, name).read_bytes())
                self.assertNotIn("counterexample", verified.check(db, name, symbol, "result == 0", rules))

    def test_overflow_binding(self):
        raw = narrow(JAVA)
        fields, modifier, rules, claim = array_sum.parse(raw, "java", "Totals.total", narrow=True)
        for source, domain in [(JAVA, rules), (raw, [*rules, "len(values) <= 1"]),
                               (raw.replace(b"+=", b"-="), rules)]:
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                array_sum.overflow(source, "java", "Totals.total", claim, domain, fields, modifier)
        result = array_sum.overflow(raw, "java", "Totals.total", claim, rules, fields, modifier)
        text = result["counterexample_proof"]["theorem"]
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace("narrowWitness .java [2147483647,1]",
                                                  "narrowWitness .java [2147483646,1]"),
                                     {"AnyProof.Flow.narrowFault", "checkedOverflow"})

    def test_machine_rejections(self):
        for name, raw, symbol, rules, claim in CASES:
            lang = verified.LANG[Path(name).suffix]
            for bad in (raw.replace(b"+=", b"-="), raw.replace(b"= 0", b"= 1"), raw + b" extra"):
                with self.assertRaises(ValueError):
                    verified.prove(bad, lang, symbol, claim, rules)
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, symbol, claim, rules[:-1])
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, symbol, "result == 0", rules)
        for bad in (C.replace(b"< n", b"<= n"), C.replace(b"[i]", b"[0]"),
                    C.replace(b"long long acc", b"int acc"), C.replace(b"++i", b"i++")):
            with self.assertRaises(ValueError):
                array_sum.parse(bad, "c", "total")

    def test_machine_correspondence(self):
        name, raw, symbol, rules, claim = CASES[0]
        fields, modifier, _ = array_sum.prepare(raw, "c", symbol, claim, rules)
        for changed, domain in [(raw.replace(b"[i]", b"[0]"), rules), (raw, rules[:1])]:
            text, inventory = array_sum.module(changed, "c", symbol, claim, domain, fields, modifier)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, inventory)
        text, inventory = array_sum.module(raw, "c", symbol, claim, rules, fields, modifier)
        for old, new in (("9223372036854775807", "2147483647"), ("xs[s.1]?", "xs[s.1+1]?"),
                         ("s.1 + 1 ≤ cap", "s.1 + 1 < cap"),
                         ("xs[i]?", "xs[i+1]?"), ("if i < xs.length", "if i ≤ xs.length"),
                         ("(.test (i+1) a)", "(.test (i+2) a)"),
                         ("(next,xs,events)", "(next,[],events)")):
            self.assertIn(old, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), inventory)
