"""Lean: the declaration reader, the statement of comment clauses as a Lean proposition, and Lean's
kernel as the proof method (toolplugins/lean.py). The proof tests are skipped when Lean 4.24.0 is
not installed."""
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import langtest, project  # noqa: E402
from ap.engine.langplugins import lean as plug  # noqa: E402
from ap.engine.toolplugins import lean as tool  # noqa: E402

HAVE = tool.BACKEND.detect() is not None
CLAMP = """-- requires: lo <= hi
-- ensures: lo <= result && result <= hi
def clamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x
"""
CLAMP_SPEC = """
theorem clamp_spec (x lo hi : Int) (h : lo ≤ hi) : lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi := by
  unfold clamp; split <;> (try split) <;> omega
"""


def check(source):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "unit.lean").write_text(source, encoding="utf-8")
        rep = project.check_file(d, "unit.lean", fresh=True)
    return {f["name"]: f for f in rep["functions"]}


def direct(source, name, ensures, requires=()):
    return tool.BACKEND.check(source, "lean", name, {"requires": list(requires), "ensures": list(ensures)}, {})


class Reader(unittest.TestCase):
    def test_declarations(self):
        text = '''/- def no (x : Int) : Int := x /- nested -/ def no2 : Int := 1 -/
-- def no3 (x : Int) : Int := x
def s := "def no4 (x : Int) : Int := x"
namespace A.B
@[inline] def f (x y : Int) (b : Bool) : Int := if b then x else y
section
private def g {n : Nat} (a : Array Int) (h : 0 < n) : Nat := a.size
end
end A.B
def h (a : List UInt8) :
    Bool :=
  match a with | [] => true | _ => false
def _root_.top (c : Char) : Char := if c = '"' then 'a' else c
mutual
def ev (n : Nat) : Bool := match n with | 0 => true | n + 1 => od n
def od (n : Nat) : Bool := match n with | 0 => false | n + 1 => ev n
end
namespace A
def last (x : Int := 3) : Int := x
end A
'''
        got = {f["name"]: f for f in plug.LANGUAGE.functions(text)}
        self.assertEqual(list(got), ["s", "A.B.f", "A.B.g", "h", "top", "ev", "od", "A.last"])
        self.assertEqual(got["A.B.f"]["params"], [("x", "Int"), ("y", "Int"), ("b", "Bool")])
        self.assertEqual(got["A.B.f"]["line"], 5)
        self.assertEqual(got["A.B.g"]["params"], [("n", None), ("a", "Array Int"), ("h", "0 < n")])
        self.assertTrue(got["A.B.g"]["private"])
        self.assertEqual((got["h"]["params"], got["h"]["ret"]), ([("a", "List UInt8")], "Bool"))
        self.assertEqual(got["A.last"]["params"], [("x", None)])


class Printing(unittest.TestCase):
    def claim(self, params, ret, ensures, requires=()):
        fn = {"name": "f", "params": params, "ret": ret}
        text = plug.LANGUAGE.claim(fn, {"requires": list(requires), "ensures": list(ensures)})
        return " ".join(text.split(":=", 1)[1].split())

    def test_machine_and_natural_numbers_are_read_as_integers(self):
        self.assertEqual(self.claim([("x", "Nat"), ("y", "UInt32")], "Int32", ["result == x - y"]),
                         "∀ (x : Nat) (y : UInt32), ((Int32.toInt (ap_f x y)) = (((x : Nat) : Int) - "
                         "((UInt32.toNat y : Nat) : Int)))")

    def test_operations_without_a_value(self):
        self.assertIn("(b ≠ (0 : Int)) ∧", self.claim([("a", "Int"), ("b", "Int")], "Int", ["result == a // b"]))
        self.assertNotIn("≠", self.claim([("a", "Int")], "Int", ["result == a // 2"]))
        # demanded only where it is evaluated
        self.assertIn("((¬ (b = (0 : Int))) → (b ≠ (0 : Int)))",
                      self.claim([("a", "Int"), ("b", "Int")], "Int", ["b == 0 || result == a // b"]))
        arr = [("a", "Array Int")]
        self.assertIn("< ((Array.size a : Nat) : Int))", self.claim(arr, "Int", ["result == a[0]"]))
        plain = self.claim(arr, "Int", ["forall(k, 0, len(a) - 1, a[k] <= a[k + 1])"])
        self.assertEqual(plain.count("Array.size"), 1)
        for wrong in ("forall(k, 0, len(a) - 1, a[k + 2] <= 1)", "forall(k, -1, len(a), a[k] <= 1)",
                      "forall(k, 0, len(a), a[k - 1] <= 1)", "forall(k, 0, len(a) + 1, a[k] <= 1)"):
            self.assertGreater(self.claim(arr, "Int", [wrong]).count("Array.size"), 1, wrong)
        # for a requires clause it is to be proved, not a hypothesis
        self.assertIn("(b ≠ (0 : Int)) ∧ (((Int.fdiv a b) = (1 : Int)) →", self.claim(
            [("a", "Int"), ("b", "Int")], "Int", ["result == 1"], ["a // b == 1"]))

    def test_refused(self):
        P = [("x", "Int"), ("a", "List Int")]
        for clause in ("result == 1.5", "result == 'a'", "y > 0", "result", "result == (x > 0)", "a[1:] == a",
                       "result == x / 2", "result == x ** 2", "f(x) == 1", "forall(x, 0, 3, x > 0)", "x.foo == 1",
                       "forall(Int, 0, 3, Int > 0)"):
            with self.assertRaises(langtest.Unreadable, msg=clause):
                self.claim(P, "Int", [clause])
        for t in (None, "Fin n", "Option Int", "Float", "String", "USize", "Array (Array Int)"):
            with self.assertRaises(langtest.Unreadable, msg=str(t)):
                self.claim([("x", t)], "Int", ["result == 1"])
        with self.assertRaises(langtest.Unreadable):
            self.claim([("if", "Int")], "Int", ["result == 1"])
        with self.assertRaises(langtest.Unreadable):
            self.claim(P, "Int", ["result == 1"], ["old(x) == 1"])

    def test_example(self):
        L, fn = plug.LANGUAGE, {"name": "f", "params": [("a", "List Int"), ("n", "UInt8")], "ret": "Int"}
        ex = lambda *r: L.example(fn, {"requires": list(r)}, seconds=1)
        got = ex("len(a) > 1", "forall(k, 0, len(a) - 1, a[k] < a[k + 1])", "n > 100")
        self.assertTrue(len(got["a"]) > 1 and got["a"] == sorted(set(got["a"])) and 100 < got["n"] < 256)
        self.assertIsNone(ex("n > 255"))
        self.assertIsNone(ex("n < 0"))
        self.assertIsNone(ex("len(a) == 0", "a[0 - 1] == 0"))


@unittest.skipUnless(HAVE, "Lean 4.24.0 is not installed")
class Proofs(unittest.TestCase):
    def proved(self, f):
        self.assertEqual(f["status"], "tool_proved", f)
        self.assertEqual((f["backend"]["tool"], f["backend"]["method"]), ("lean", "deductive"))
        self.assertLessEqual(set(f["backend"]["axioms"]), set(tool.AXIOMS))

    def open(self, f, why):
        self.assertNotEqual(f["status"], "tool_proved", f)
        self.assertEqual((f.get("backend") or {}).get("status"), "inconclusive", f)
        self.assertRegex(f["backend"]["reason"], why)

    def test_a_theorem_of_the_file(self):
        f = check(CLAMP + CLAMP_SPEC)["clamp"]
        self.proved(f)
        self.assertIn("theorem clamp_spec;", f["reason"])

    def test_recursion_and_namespace(self):
        f = check("""namespace N
-- requires: n < 1000
-- ensures: 2 * result == n * (n + 1)
def total (n : Nat) : Nat := match n with
  | 0 => 0
  | k + 1 => (k + 1) + total k
theorem total_spec (n : Nat) : 2 * total n = n * (n + 1) := by
  induction n with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.mul_add, ih]; grind
end N
""")["N.total"]
        self.proved(f)
        self.assertIn("used as a lemma", f["reason"])

    def test_standard_tactics(self):
        got = check(CLAMP + """
-- ensures: result >= 0 && (result == x || result == -x)
def mag (x : Int) : Int := if x < 0 then -x else x
-- ensures: result == (a && !b)
def only (a b : Bool) : Bool := a && !b
-- requires: b > 0
-- ensures: result == a // b
def quot (a b : Int) : Int := a.fdiv b
-- ensures: result == len(a)
def size (a : Array Int) : Nat := a.size
-- requires: x + y < 256
-- ensures: result == x + y
def plus (x y : UInt8) : UInt8 := x + y
""")
        for name in ("clamp", "mag", "only", "quot", "size", "plus"):
            with self.subTest(name):
                self.proved(got[name])

    def test_wrong_functions(self):
        got = check("""-- requires: lo <= hi
-- ensures: lo <= result && result <= hi
def clamp (x lo hi : Int) : Int := if x < lo then hi + 1 else x
theorem clamp_spec (x lo hi : Int) (h : lo ≤ hi) : clamp x lo hi = clamp x lo hi := rfl
-- ensures: result == x + 1
def next (x : UInt8) : UInt8 := x + 1
-- ensures: result == a - b
def diff (a b : Nat) : Nat := a - b
-- ensures: result == a // b
def quot (a b : Int) : Int := a.fdiv b
-- ensures: result == a[0]
def head (a : List Int) : Int := a.getD 0 0
""")
        self.assertEqual(len(got), 5)
        for name, f in got.items():
            with self.subTest(name):
                self.open(f, "^not proved")
        self.assertIn("clamp_spec does not prove", got["clamp"]["backend"]["reason"])

    def test_sorry(self):
        self.open(check(CLAMP + CLAMP_SPEC.split(":= by")[0] + ":= sorry\n")["clamp"], "rests on sorryAx")
        self.open(check("""-- ensures: result == 0
def zero (x : Int) : Int := sorry
theorem zero_spec (x : Int) : zero x = 0 := by unfold zero; exact sorry
""")["zero"], "sorryAx|compiled code")

    def test_native_decide(self):
        self.open(check("""-- ensures: result >= 0
def three : Int := 3
theorem three_spec : three ≥ 0 := by native_decide
""")["three"], r"Lean\.ofReduceBool \(native_decide\)")

    def test_axiom_of_the_file(self):
        text = """-- ensures: result == 4
def three : Int := 3
axiom trust_me : three = 4
theorem three_spec : three = 4 := trust_me
"""
        self.open(check(text)["three"], r"trust_me \(an axiom of the file\)")

    def test_axiom_that_is_not_used(self):
        self.proved(check("axiom other : 1 = 2\n" + CLAMP + CLAMP_SPEC)["clamp"])

    def test_contradictory_requires(self):
        text = """-- requires: x > 0
-- requires: x < 0
-- ensures: result == 7
def f (x : Int) : Int := x
theorem f_spec (x : Int) (h : x > 0) (k : x < 0) : f x = 7 := by omega
"""
        self.open(check(text)["f"], "no input was found")
        # the registry's own question is still answered when no example is asked for
        with mock.patch.object(plug.Lean, "example", return_value={"x": 0}):
            r = direct(text, "f", ["1 == 0"], ["x > 0", "x < 0"])
            self.assertEqual(r["status"], "tool_proved", r)
            self.open(check(text)["f"], "proves any result")
        self.assertNotEqual(direct(CLAMP, "clamp", ["1 == 0"], ["lo <= hi"])["status"], "tool_proved")

    def test_shadowed_names(self):
        self.open(check("""namespace T
def max (a _b : Int) : Int := a
-- ensures: result == max(a, b)
def big (a b : Int) : Int := max a b
theorem big_spec (a b : Int) : big a b = max a b := rfl
end T
""")["T.big"], "not proved")
        self.open(check("""structure Wrap where
  v : Nat
namespace T
abbrev Int := Wrap
-- ensures: result == x
def same (x : Int) : Int := x
theorem same_spec (x : Int) : same x = x := rfl
end T
""")["T.same"], "not proved")
        self.open(check("""instance (priority := high) mine : Add Int := ⟨fun _ _ => 0⟩
-- ensures: result == a + b
def plus (a b : Int) : Int := a + b
theorem plus_spec (a b : Int) : plus a b = a + b := rfl
""")["plus"], "not proved")
        self.open(check("""notation:50 (priority := high) a " ≤ " b => (a = a ∧ b = b)
-- ensures: result <= 0
def one (x : Int) : Int := x
theorem one_spec (x : Int) : one x ≤ 0 := ⟨rfl, rfl⟩
""")["one"], "not proved")

    def test_kernel_check_that_was_switched_off(self):
        self.open(check("""set_option debug.skipKernelTC true
-- ensures: result == 4
def three : Int := 3
theorem three_spec : three = 4 := by decide +kernel
""")["three"], "kernel rejects")

    def test_code_that_differs_from_the_theorem(self):
        tail = "-- ensures: result == n\n%s\ntheorem f_spec (n : Nat) : ((f n : Nat) : Int) = (n : Int) := by unfold f; rfl\n"
        self.open(check("-- ensures: result == n\npartial def f (n : Nat) : Nat := if n = 0 then 0 else f n\n")["f"],
                  "not proved")
        self.open(check("opaque k : Nat\n" + tail % "def f (n : Nat) : Nat := (n, k).1")["f"], "partial or opaque")
        self.open(check("partial def k (n : Nat) : Nat := k (n + 1)\n"
                        "-- ensures: result == n\ndef f (n : Nat) : Nat := (n, k n).1\n"
                        "theorem f_spec (n : Nat) : ((f n : Nat) : Int) = (n : Int) := rfl\n")["f"], "partial or opaque")
        self.open(check("-- ensures: result == n\nnoncomputable def f (n : Nat) : Nat := n\n"
                        "theorem f_spec (n : Nat) : ((f n : Nat) : Int) = (n : Int) := rfl\n")["f"], "noncomputable")
        replaced = {
            "implemented_by": tail % "def g (_ : Nat) : Nat := 0\n@[implemented_by g] def f (n : Nat) : Nat := n",
            "extern": tail % "@[extern \"lean_nat_pred\"] def f (n : Nat) : Nat := n",
            "csimp": tail % ("def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := n\n"
                             "@[csimp] theorem fg : @f = @g := rfl"),
            "export": tail % "@[export my_f] def f (n : Nat) : Nat := n"}
        for word, text in replaced.items():
            text = text.replace("-- ensures: result == n\n", "")
            with self.subTest(word):
                if word != "export":
                    self.assertRegex(direct(text, "f", ["result == n"])["reason"], "contains `%s`" % word)
                # and the checker alone, without the search for words
                with mock.patch.object(tool, "REFUSED", re.compile(r"(?!)")):
                    r = direct(text, "f", ["result == n"])
                self.assertEqual(r["status"], "inconclusive", r)
                self.assertIn("replaces compiled code", r["reason"])

    def test_files_that_are_not_compiled(self):
        for text, why in (("#eval 1\n", "#eval"), ("macro \"x\" : term => `(1)\n", "macro"),
                          ("initialize IO.println 1\n", "initialize"),
                          ("def w : IO Nat := pure 1\n@[simp, init w] opaque k : Nat\n", "`init`"),
                          ("def w := IO.FS.removeFile \"x\" ()\n", "`FS`"),
                          ("def w := IO.Process.exit 1 ()\n", "`Process`"), ("import Mathlib\n", "imports Mathlib"),
                          ("import Lean\n", "imports Lean"), ("prelude\n", "prelude"),
                          ("def ap_x := 1\n", "AnyProof")):
            with self.subTest(text), mock.patch.object(tool.Lean, "run", side_effect=AssertionError("was run")):
                r = direct(text + CLAMP, "clamp", ["result <= hi"])
                self.assertEqual(r["status"], "inconclusive")
                self.assertIn(why, r["reason"])

    def test_a_program_with_main(self):
        self.proved(check("def main : IO Unit := IO.println (([1, 2] : List Nat).foldl (init := 0) (· + ·))\n"
                          "@[simp] theorem one : 1 = 1 := rfl\n" + CLAMP + CLAMP_SPEC)["clamp"])

    def test_reader_and_compiler_disagree(self):
        self.open(check("""variable (y : Int)
-- ensures: result == x
def f (x : Int) : Int := x + (y - y)
""")["f"], "not proved")
        # the parameters are swapped behind the reader's back: the names are compared
        r = direct("def f (a b : Int) : Int := a - b\ntheorem f_spec (b a : Int) : f b a = b - a := rfl\n", "f",
                   ["result == a - b"])
        self.assertEqual(r["status"], "tool_proved", r)
        with mock.patch.object(plug.Lean, "functions", return_value=[
                {"name": "f", "line": 1, "params": [("b", "Int"), ("a", "Int")], "ret": "Int", "private": False}]):
            r = direct("def f (a b : Int) : Int := a - b\n", "f", ["result == b - a"])
        self.assertIn("not the explicit parameter", r["reason"])
        with mock.patch.object(plug.Lean, "functions", return_value=[
                {"name": "f", "line": 9, "params": [("a", "Int")], "ret": "Int", "private": False}]):
            r = direct("def f (a : Int) : Int := a\n", "f", ["result == a"])
        self.assertIn("not the definition at line 9", r["reason"])

    def test_what_is_not_stated(self):
        got = check("""-- ensures: result == s
def f (s : String) : String := s
-- requires: n > 0
def g (n : Nat) : Nat := n
def h (n : Nat) : Nat := n
-- ensures: result ==
def i (n : Nat) : Nat := n
-- ensures: result == n
def j (n : Nat) : Nat := n +
""")
        for name, f in got.items():
            self.assertNotEqual(f["status"], "tool_proved", name)
        self.assertIsNone(got["f"].get("backend"))
        self.open(got["g"], "no contract is written")
        self.open(got["j"], "does not accept the file")


if __name__ == "__main__":
    unittest.main()
