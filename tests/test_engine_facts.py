"""Facts about a language that a connected prover got wrong when it was asked alone (docs/engineering/attacks/facts_alone.py): refused by its adapter."""
import shutil
import tempfile
import unittest

from ap.engine import backends, cbmc_project, project, slice_c, translate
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

    def test_ultimate_and_what_it_misreads(self):
        def why(text):
            import re
            return ultimate.misread(text, text, set(re.findall(r"\w+", text)))
        P = "struct p { char a; double d; };\n"
        for text in (P + "int f(int c) { return sizeof(struct p) == 16; }", "int f(int c) { int v[c]; return sizeof v == 4 * c; }", P + "int f(int c) { return __builtin_offsetof(struct p, d); }",
                     "int f(int c) { int a[] = {[4] = 9, [1] = 5, 6}; return a[2]; }", P + "int f(int c) { struct p x = {.a = 1}; return x.a; }",
                     "int f(int c) { int a[2] = {3, 1}; qsort(a, 2, 4, 0); return a[0]; }", P + "int f(int c) { struct p x; return (char *)&x.d - (char *)&x == 8; }"):
            self.assertIsNotNone(why(text), text)
        for text in ("int g(int x) { return x; }\nint f(int c) { if (g(c)) { return sizeof(unsigned long); } return 0; }", "int f(int c) { int a[2] = {1, 2}; a[1] = c; return a[1]; }",
                     "struct p { int a; };\nint f(int c) { struct p x = {1}; x.a = c; return x.a; }", "int f(int c) { if (c > 3) abort(); return c; }"):
            self.assertIsNone(why(text), text)

    def test_the_smallest_value_of_a_type(self):
        """31 December 2026: Ultimate does not check `smallest % -1`, CPAchecker does not check that the negation of a long fits."""
        from ap.engine.toolplugins import cpachecker, ultimate
        for e in ("a % b", "a % -1", "a % (3 - 4)", "a % 0", "a %= b", "a % (b)", "a % 0x0", "a % 3.0"):
            self.assertTrue(ultimate.open_rest("int f(int a, int b) { return %s; }" % e), e)
        for e in ("a % 7", "a %16u", "a % 0x10", "a %= 10L", "a / b"):
            self.assertFalse(ultimate.open_rest("int f(int a, int b) { return %s; }" % e), e)
        for e in ("-a", "(-a)", "b - -a", "b*-a", "(long)-a", "(long long) -a", "a ? -b : b", "- a", "-(a)", "- -a", "b, -a", "!-a", "b-- - -a"):
            self.assertTrue(cpachecker.NEGATION.search("return %s;" % e), e)
        for e in ("a - b", "a-b", "(a+1)-b", "a--", "--a", "x[1]-b", "-1", "- 7", "a-1", "a -b", "a -= b"):
            self.assertFalse(cpachecker.NEGATION.search("return %s;" % e), e)
        why = lambda t: any("negation" in w for w in cpachecker.blockers("%s f(%s a) { return -a; }\n" % (t, t)))
        self.assertEqual([why(t) for t in ("int", "int32_t", "long", "long long", "int64_t", "ptrdiff_t")], [False, False, True, True, True, True])

    def test_ultimate_and_a_negative_constant_divided(self):
        for e in ("-6 / d", "-6 % d", "(-6) / d", "~5 / d", "(c, -6) / d", "K / d", "(1 - 7) / d", "(c * 0 - 6) / d", "(c - c - 6) / d", "-6L / d", "(long)-6 / d", "-6 / 3 / d", "2 * -3 / d",
                  "(-2147483647 - 1) / (1 + c)", "(c == c) * -1 / d", "(~(c - c)) / d", "-6 / (3 + c)", "(c & 0 - 6) / d", "-1.5 / d", "-6 / *p", "(-c - 0x0 - 6) % d"):
            self.assertTrue(ultimate.constant_dividend("enum { K = -6 }; int f(int c, int d) { return %s; }" % e), e)
        for e in ("c / d", "-c / d", "6 / d", "c - 6 / 2", "-6 / 3", "-6 / -3", "-7 % (2)", "(c - 6) / d", "(c + d) / d", "(c - a[3]) / d", "a[0] / d", "g(-6) / d", "p->n / d", "(c * 3 + 1) / d", "(long)c / d", "x7 / d", "c * 100 / 7"):
            self.assertFalse(ultimate.constant_dividend("enum { K = -6 }; int f(int c, int d) { return %s; }" % e), e)

    def test_cbmc_and_characters_beyond_16_bits(self):
        for text, bad in ((r'u"\U0001f600"', True), ('u"\U0001f600"', True), (r'u"a" "\U0001f600"', True), (r'"\U0001f600"', False), (r'L"\U0001f600"', False), (r'u"\u00e9"', False), (r'menu"\U0001f600"', False)):
            self.assertEqual(cbmc_project.octal(text), bad, text)

    def test_cbmc_and_octal_characters(self):
        for text, bad in ((r'"\1012"', True), (r'"\0012"', True), (r'"\\\1012"', True), (r"'\1012'", True), (r'"x\"\1012"', True), (r'"\101" "2"', False), (r'"\\1012"', False),
                          (r"'\101'", False), (r'"\1018"', False), (r'/* "\1012" */ 1', False), (r'"a\012b"', False)):
            self.assertEqual(cbmc_project.octal(text), bad, text)

    def test_vercors_and_counting_with_a_bool(self):
        for e in ("b++;", "--b;", "b += 2;", "b -= 1;", "_Bool x = (c > 1), y = 0; y++;"):
            with self.assertRaises(translate.Untranslatable, msg=e):
                vercors.BACKEND.gather("int f(int c) { _Bool b = c == 0; %s return b ? 1 : 0; }" % e, "f")
        vercors.BACKEND.gather("int f(int c) { _Bool b = c == 0; b = c > 1; c++; return b ? 1 : 0; }", "f")

    @unittest.skipUnless(shutil.which("cc") or shutil.which("clang"), "no C compiler")
    def test_a_file_that_the_project_switches(self):
        import json, os
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d); path = d + "/a.c"
            with open(path, "w") as fh: fh.write("#ifdef FAST\n#define V 1\n#else\n#define V 0\n#endif\nint f(int c) { return V + c; }\nint g(int c) { return c; }\n")
            for args, f, g in (("-DFAST", True, False), ("-DOTHER", False, False), ("-O2", False, False), ("-m32", True, True), ("-ffast-math", True, True), ("-U FAST", False, False)):
                with open(d + "/compile_commands.json", "w") as fh: json.dump([{"directory": d, "file": path, "command": "cc %s -c a.c" % args}], fh)
                self.assertEqual((slice_c.switched(path, "f") is not None, slice_c.switched(path, "g") is not None), (f, g), args)
            with open(d + "/compile_commands.json", "w") as fh: json.dump([{"directory": d, "file": path, "command": "cc -DFAST -c a.c"}], fh)
            rep = {"functions": [{"name": "f", "status": "unsupported", "reason": ""}]}; was = project.backends.assist
            def passes(text, lang, report, chosen, options):
                report["functions"][0].update(status="tool_proved", reason="proved", backend={"tool": "some", "status": "tool_proved", "reason": "proved"})
            project.backends.assist = passes
            try: project.asked("", "c", rep, "auto", path)
            finally: project.backends.assist = was
            self.assertEqual(rep["functions"][0]["status"], "inconclusive")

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
