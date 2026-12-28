"""The source proof must agree with a machine operating directly on two words."""
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import contracts, kernel, native_fill, verified
from ap.core import digest


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class WordAdjustmentTests(unittest.TestCase):
    def test_word_adjust_languages(self):
        for lang, spelling in (("c", "-="), ("cpp", "= values[i] *"), ("java", "*="), ("rust", "+=")):
            symbol = CASES[lang][1]
            raw = update(lang, spelling)
            parsed = native_fill.inspect_fill(raw, lang, symbol)
            rules, claim = parsed[-2:]
            row = verified.prove(raw, lang, symbol, claim, rules)
            self.assertEqual(row["status"], "kernel_checked")
            text = row["proof"]["theorem"]
            self.assertIn(f"wordMeaning .{lang} .interval .{parsed[0]['adjust']}", text)
            self.assertIn("wordAgreement checkedAdjustment.2", text)
            self.assertEqual(row["end_to_end"], "not established")
            self.assertIn("overflowing inputs", row["scope"])

    def test_word_adjust_drift(self):
        raw = update("c", "-=")
        parsed = native_fill.inspect_fill(raw, "c", "fill")
        rules, claim = parsed[-2:]
        base, inventory = native_fill.module(raw, "c", "fill", claim, rules, parsed)
        text, names = native_fill.word_module(base, inventory, "c", "interval", "sub")
        # The source and word model can agree on a jointly reversed subtraction.
        original, reversed_op = "| .sub => x - v", "| .sub => v - x"
        source, middle, end = text.split(original)
        variants = {
            "source": source + reversed_op + middle + original + end,
            "words": source + original + middle + reversed_op + end,
            "both": text.replace(original, reversed_op),
            "destination": text.replace("xs.set i result.toInt", "xs.set (i+1) result.toInt"),
            "operation": text.replace("wordMeaning .c .interval .sub", "wordMeaning .c .interval .add"),
        }
        for label, changed in variants.items():
            with self.subTest(label=label):
                self.assertNotEqual(text, changed)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(changed, names)

    def test_word_adjust_replay(self):
        raw = update("rust", "*=")
        parsed = native_fill.inspect_fill(raw, "rust", "fill")
        rules, claim = parsed[-2:]
        args = raw, "rust", "fill", claim, rules
        current = verified.prove(*args)
        prior = native_fill.module(*args, parsed)[0]
        receipt = contracts.compact_proof(current)
        self.assertNotEqual(receipt["theorem_sha256"], digest(prior.encode()))
        receipt["theorem_sha256"] = digest(prior.encode())
        replay = dict(current, proof=receipt)
        with patch.object(kernel, "check_lean_module", wraps=kernel.check_lean_module) as check:
            restored = verified.prove(*args, replay=replay)
            self.assertIn("checkedWordAdjustment", check.call_args.args[0])
        self.assertEqual(contracts.compact_proof(restored), receipt)
        self.assertEqual(restored["proof"]["theorem"], prior)
        receipt["theorem_sha256"] = "0"*64
        with self.assertRaises(ValueError):
            verified.prove(*args, replay=replay)
