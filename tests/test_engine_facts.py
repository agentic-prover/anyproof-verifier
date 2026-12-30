"""Facts about a language that a connected prover got wrong when it was asked alone (docs/engineering/attacks/facts_alone.py): refused by its adapter."""
import shutil
import tempfile
import unittest

from ap.engine import backends, project, translate
from ap.engine.toolplugins import cpachecker, ultimate, vercors


class Refused(unittest.TestCase):
    def test_cpachecker_and_the_size_of_a_character(self):
        for e in ("sizeof('a')", "sizeof 'a'", "sizeof(c)", "sizeof(struct p)"):
            self.assertIn("sizeof", " ".join(cpachecker.blockers("int f(int c) { return %s == 4; }" % e)), e)
        for e in ("sizeof(int)", "sizeof(unsigned long)", "sizeof ( char )", "c"):
            self.assertEqual(cpachecker.blockers("int f(int c) { return %s == 4; }" % e), [], e)

    def test_cpachecker_and_the_value_of_a_character(self):
        for e in (r"'\x80' < 0", r"'\200' < 0", "'ab'", "'\u00e9' < 0"):
            self.assertIn("character constant", " ".join(cpachecker.blockers("int f(int c) { return %s; }" % e)), e)
        for e in ("'a' == c", r"'\n' == c", r"'\'' == c", r"'\0' == c", r"'\\' == c /* '\x80' */"):
            self.assertEqual(cpachecker.blockers("int f(int c) { return %s; }" % e), [], e)

    def test_frama_c_and_bit_fields(self):
        for e, hit in (("struct s { int b : 3; };", 1), ("struct s { unsigned : 3; };", 1), ("struct s { unsigned a:4, b:4; };", 1), ("int f(int c) { return c ? c : 3; }", 0), ("int f(int c) { int x = c ? 1 : 3, y = 2; return x; }", 0)):
            self.assertEqual(bool(backends.FramaC.BITS.search(e)), bool(hit), e)

    def test_vercors_and_floats(self):
        for e in ("0.1 + 0.2 + c != 0.3", "0.1f + c != 0.1", "(int)(-2.9 + c) == -2", "1e3 > c", "0x1p3 > c"):
            with self.assertRaises(translate.Untranslatable, msg=e):
                vercors.BACKEND.gather("int f(int c) { return (%s) ? 1 : 0; }" % e, "f")
        vercors.BACKEND.gather("int f(int c) { return (0x1F + 12u + 3L + c > 5) ? 1 : 0; }", "f")

    @unittest.skipUnless(ultimate.BACKEND.detect(), "Ultimate is not installed")
    def test_ultimate_and_strings_inside_first_values(self):
        for text in ('const char T[2][4] = {"ab", "cd"};\nint f(int c) { return T[1][0] == 99; }', 'struct q { char n[4]; int v; };\nint f(int c) { struct q x = {"ab", 5}; return x.v == 5; }'):
            got = ultimate.BACKEND.check(text, "c", "f", {"requires": ["c == 0"], "ensures": ["result == 0"]}, {"timeout": 60}) or {"status": None}
            self.assertNotEqual(got["status"], "tool_proved", text)

    @unittest.skipUnless(shutil.which("jbmc"), "JBMC is not installed")
    def test_jbmc_and_the_length_of_the_text_of_a_number(self):
        for e, proof in (('("ab" + c).length() == 3', False), ("Integer.toString(c).length() == 1", False), ('new StringBuilder("ab").append(c).length() == 3', False), ('"ab".length() + c == 3', True)):
            text = "class A {\n  // requires: c == 0\n  // ensures: result == 0\n  static int f(int c) { return (%s) ? 1 : 0; }\n}\n" % e
            with tempfile.TemporaryDirectory() as d:
                path = d + "/A.java"
                with open(path, "w") as fh: fh.write(text)
                specs = project.source_specs(text, "java"); name = next(iter(specs))
                rep = {"functions": [{"name": name, "function": name, "line": 4, "status": "unsupported", "reason": ""}]}
                project.hybrid(text, "java", rep, path, specs, "jbmc")
            self.assertEqual("proof" in rep["functions"][0]["status"], proof, (e, rep["functions"][0]))


if __name__ == "__main__":
    unittest.main()
