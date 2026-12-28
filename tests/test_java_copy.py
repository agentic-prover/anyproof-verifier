"""Range-copy arithmetic with independently read documentation and offset claims."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import conditional, helper_call, kernel, loop

DOC = b"/** Count copied elements before padding. */"
RAW = b"""class CopyLength {
    /** Count copied elements before padding. */
    static int copied(int length, int offset, int end) {
        if (end <= length) { return end - offset; }
        return length - offset;
    }
}
"""
SYMBOL = "CopyLength.copied"
RULES = ["0 <= offset <= length", "offset <= end"]
CLAIM = "result == min(length, end) - offset"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class CopyTests(unittest.TestCase):
    def test_reproducible_range_error(self):
        raw = RAW.replace(b"return length - offset;", b"return length - offset - 1;")
        result = conditional.prove(raw, "java", SYMBOL, CLAIM, RULES, None)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["evidence"], "Z3 model only")
        self.assertEqual(result["model_witness"], {"length": 0, "offset": 0, "end": 1})
        forced = RULES + ["length == 999"]
        distant = conditional.prove(raw, "java", SYMBOL, CLAIM, forced, None)["model_witness"]
        self.assertEqual(distant["length"], 999)
        self.assertGreater(distant["end"], 999)
        self.assertTrue(0 <= distant["offset"] <= 999)

    def test_offset_extrema(self):
        result = conditional.prove(RAW, "java", SYMBOL, CLAIM, RULES, None)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertIn("documentedJava", result["proof"]["theorem"])
        self.assertIn("offsetContract", result["proof"]["theorem"])
        for bad in (CLAIM.replace("min", "max"), CLAIM.replace("offset", "length")):
            self.assertNotEqual(conditional.prove(RAW, "java", SYMBOL, bad, RULES, None)["status"],
                                "kernel_checked")

    def test_java_document_drift(self):
        original = conditional.documented_source
        # A faulty host changes both the candidate model and proposed source.
        def substitute(raw):
            return original(raw).replace(b"end <= length", b"end < length")
        with patch.object(conditional, "documented_source", substitute):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                conditional.prove(RAW, "java", SYMBOL, CLAIM, RULES, None)

    def test_document_dispatch(self):
        raw = RAW.replace(DOC, b"/** for positive counts, see int alternate(int x) */")
        self.assertFalse(loop.matches(raw, "java"))
        self.assertFalse(helper_call.matches(raw, "java", SYMBOL))
        self.assertTrue(conditional.matches(raw, "java"))
        other = RAW.replace(DOC, b"/** if needed */").replace(b"if (end", b"while (end")
        self.assertFalse(conditional.matches(other, "java"))

    def test_java_document_errors(self):
        for doc in (b"/** bad", b"/** one */ /** two */", b"/** a/b */",
                    b"/** " + bytes([92]) + b"u002a/ int changed; /** */",
                    b"/** x */ int changed;", b"/** x */ //"):
            with self.subTest(doc=doc), self.assertRaises(ValueError):
                conditional.parse(RAW.replace(DOC, doc), "java", SYMBOL)
        with self.assertRaises(ValueError):
            conditional.parse(RAW.replace(DOC, b"").replace(b"int end", b"i/** x */nt end"), "java", SYMBOL)
