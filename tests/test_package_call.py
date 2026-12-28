"""Package prefixes must stay attached to the proved caller and its helper."""
from pathlib import Path
import tempfile
import unittest

from test_array_call import CELL, example
from test_call_bindings import renamed
from ap import contracts, kernel, native_fill, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class PackageCall(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_package_forward(self):
        name, raw, symbol, access, claim = example("java")
        rules = access + ["value >= 0", f"{CELL} >= value"]
        for header in [b"package org.cart;\n", b"public ", b" \npackage org.cart;\r\n public "]:
            with self.subTest(header=header):
                source = header + raw
                (self.db.root / name).write_bytes(source)
                result = verified.check(self.db, name, symbol, claim, rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                text = result["proof"]["theorem"]
                self.assertIn(str(list(source)), text)
                wrong = source.replace(b"start, stop, value);", b"stop, start, value);")
                self.assertNotEqual(source, wrong)
                forged = text.replace(str(list(source)), str(list(wrong)))
                names = {line.split()[-1] for line in text.splitlines() if line.startswith("#print axioms ")}
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(forged, names)

    def test_package_failure(self):
        name, raw, symbol, access = renamed("java")
        (self.db.root / name).write_bytes(b"package org.cart;\npublic " + raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "Fills.fill", requires=access + ["value > 0"])
        saved = contracts.load(self.db, name)
        proposal = native_fill.review(self.db, saved)[1]
        self.assertEqual(proposal["symbol"], symbol)
        self.assertIn("bias > 0", proposal["requires"])
        rules = ["data != null", "0 <= lo <= hi <= len(data)", "bias >= 0", "each(data, lo, hi) >= bias"]
        claim = "data == sub_range(old(data), lo, hi, bias)"
        before = contracts.file_for(self.db, name).read_bytes()
        result = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("reason"))
        self.assertEqual(result["counterexample"]["inputs"]["bias"], 0)
        self.assertEqual(result["counterexample"]["inputs"]["data"], [])
        self.assertEqual(result["compatible_subset"]["append_requires"], ["bias > 0"])
        self.assertNotIn("save_args", result)
        fixed = verified.check(self.db, name, symbol, claim, rules + ["bias > 0"])
        self.assertEqual(fixed["status"], "kernel_checked", fixed.get("reason"))
        self.assertEqual(contracts.file_for(self.db, name).read_bytes(), before)
