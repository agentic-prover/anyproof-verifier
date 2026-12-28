"""GNATprove as a plug-in: a proof only when its own result files say that every check of the function,
of what it calls and of the contract as written is proved. Most of this file tries to get a false proof."""
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.langplugins import ada
from ap.engine.toolplugins import gnatprove

# checked the way a user does: the tester runs first, then the tool that was named
SOURCE = """package body Samples is
   type Int_Array is array (Positive range <>) of Integer;
   type Byte is mod 2 ** 8;

   -- requires: lo <= hi
   -- ensures: result >= lo && result <= hi
   -- ensures: (x >= lo && x <= hi) ==> result == x
   function Clamp (X, Lo, Hi : Integer) return Integer is
   begin
      if X < Lo then
         return Lo;
      elsif X > Hi then
         return Hi;
      end if;
      return X;
   end Clamp;

   -- requires: len(xs) > 0
   -- ensures: forall(k, 0, len(xs), xs[k] <= result)
   -- ensures: exists(k, 0, len(xs), xs[k] == result)
   function Max_Of (Xs : Int_Array) return Integer is
      M : Integer := Xs (Xs'First);
   begin
      for I in Xs'Range loop
         if Xs (I) > M then
            M := Xs (I);
         end if;
         pragma Loop_Invariant (for all K in Xs'First .. I => Xs (K) <= M);
         pragma Loop_Invariant (for some K in Xs'First .. I => Xs (K) = M);
      end loop;
      return M;
   end Max_Of;

   -- the same without invariants
   -- requires: len(xs) > 0
   -- ensures: forall(k, 0, len(xs), xs[k] <= result)
   function Max_Open (Xs : Int_Array) return Integer is
      M : Integer := Xs (Xs'First);
   begin
      for I in Xs'Range loop
         if Xs (I) > M then
            M := Xs (I);
         end if;
      end loop;
      return M;
   end Max_Open;

   -- wrong at one input only, which generated tests do not find
   -- requires: 0 <= x && x <= 100000
   -- ensures: result > x
   function Rare (X : Integer) return Integer is
   begin
      if X + X + X = 37035 then
         return X - 1;
      end if;
      return X + 1;
   end Rare;

   -- right only for arrays that start at 1, which is how the tester makes them
   -- requires: len(xs) > 0
   -- ensures: result == xs[0]
   function First_Bad (Xs : Int_Array) return Integer is (Xs (1));

   -- requires: x > 5 && x < 3
   -- ensures: result == 77
   function Never (X : Integer) return Integer is (X);

   -- requires: 0 <= x && x <= 10
   -- ensures: result == x + 1
   function Next (X : Integer) return Integer is (X + 1);

   -- requires: 0 <= x && x <= 10
   -- ensures: result == x + 2
   function Use_Next (X : Integer) return Integer is
   begin
      return Next (X) + 1;
   end Use_Next;

   -- ensures: a == old(b) && b == old(a)
   procedure Swap (A, B : in out Integer) is
      T : constant Integer := A;
   begin
      A := B;
      B := T;
   end Swap;

   -- ensures: result == (a + b) % 256
   function Add_Byte (A, B : Byte) return Byte is (A + B);

   -- ensures: result * 2.0 == x
   function Half (X : Long_Float) return Long_Float is (X / 2.0);

   -- the precondition of the function itself would be assumed
   -- ensures: result > 3
   function Has_Pre (X : Integer) return Integer with Pre => X > 3 is
   begin
      return X;
   end Has_Pre;
end Samples;
"""

# Each of these is wrong, does not end, or has a contract without a value; none may be proved.
WRONG = """with Interfaces; use Interfaces;
package body Traps is
   type Int_Array is array (Positive range <>) of Integer;
   type Byte is mod 2 ** 8;
   -- ensures: result == a + b
   function Overflow (A, B : Integer) return Integer is (A + B);
   -- ensures: result == a + b
   function Wrap_Byte (A, B : Byte) return Byte is (A + B);
   -- ensures: result == a + b
   function Wrap_64 (A, B : Unsigned_64) return Unsigned_64 is (A + B);
   -- ensures: x * x * x * x * x < 9223372036854775807
   function Clause_Size (X : Long_Integer) return Integer is (0);
   -- requires: x // 0 == x // 0
   -- ensures: result == 77
   function Zero_Pre (X : Integer) return Integer is (X);
   -- ensures: x // y == x // y
   function Zero_Post (X, Y : Integer) return Integer is (X);
   -- ensures: x % 0 == x % 0
   function Zero_Mod (X : Integer) return Integer is (X);
   -- ensures: rem(x, 0) == rem(x, 0)
   function Zero_Rem (X : Integer) return Integer is (X);
   -- ensures: xs[0] == xs[0]
   function Index_Post (Xs : Int_Array) return Integer is (0);
   -- ensures: 1 == 0
   function Spin (X : Integer) return Integer is
   begin
      while X = X loop
         null;
      end loop;
      return 0;
   end Spin;
   function Rec_B (X : Integer) return Integer;
   -- ensures: result == 5
   function Rec_A (X : Integer) return Integer is (Rec_B (X));
   -- ensures: result == 5
   function Rec_B (X : Integer) return Integer is (Rec_A (X));
   procedure Hang (X : in out Integer) is
   begin
      loop
         X := 0;
      end loop;
   end Hang;
   -- ensures: 1 == 1
   function Use_Hang (X : Integer) return Integer is
      Y : Integer := X;
   begin
      Hang (Y);
      return Y;
   end Use_Hang;
   -- ensures: result == 7
   function Liar (X : Integer) return Integer is (X);
   -- ensures: result == 7
   function Use_Liar (X : Integer) return Integer is (Liar (X));
   -- requires: x > 0
   -- ensures: result == x
   function Needs (X : Integer) return Integer is (X);
   -- ensures: result == x
   function Use_Needs (X : Integer) return Integer is (Needs (X));
   -- ensures: result == x
   function Raises (X : Integer) return Integer is
   begin
      if X = 12345 then
         raise Constraint_Error;
      end if;
      return X;
   end Raises;
   -- ensures: 1 == 1
   function Uninitialised (X : Integer) return Integer is
      Y : Integer;
   begin
      if X /= 12345 then
         Y := X;
      end if;
      return Y;
   end Uninitialised;
   -- ensures: a == old(a) && b == old(a)
   procedure Changed (A, B : in out Integer) is
   begin
      B := A;
      A := 0;
   end Changed;
   -- ensures: result == x
   function Bad_Invariant (X : Integer) return Integer is
      Y : Integer := X;
   begin
      for I in 1 .. 3 loop
         Y := 0;
         pragma Loop_Invariant (Y = X);
      end loop;
      return Y;
   end Bad_Invariant;
end Traps;
"""

# Ways to make GNATprove believe something; the plug-in does not ask, and would not accept the answer
BELIEVE = {
    "Assumed": "is\nbegin\n   pragma Assume (X = 7);\n   return X;\nend Assumed;",
    "Justified": "is\nbegin\n   pragma Assert (X = 7);\n   pragma Annotate (GNATprove, Intentional, \"assertion might fail\", "
                 "\"trust me\");\n   return X;\nend Justified;",
    "Skipped": "with Annotate => (GNATprove, Skip_Proof) is\nbegin\n   return X;\nend Skipped;",
    "Off": "with SPARK_Mode => Off is\nbegin\n   return X;\nend Off;",
}
TEXT = "package body P is\n   -- ensures: result == 7\n   function %s (X : Integer) return Integer %s\nend P;\n"


@unittest.skipUnless(gnatprove.BACKEND.detect(), "GNATprove is not installed")
class GnatProveTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "samples.adb").write_text(SOURCE)
            cls.report = project.check_file(d, "samples.adb", fresh=True, backend="gnatprove")
        cls.f = {x["name"]: x for x in cls.report["functions"]}

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual((f["backend"]["tool"], f["backend"]["method"]), ("gnatprove", "deductive"))
        self.assertIn("termination included", f["reason"])
        return f

    def open(self, name, *words):
        f = self.f[name]
        self.assertNotEqual(f["status"], "tool_proved", (name, f.get("reason")))
        self.assertEqual(f["backend"]["status"], "inconclusive", (name, f["backend"]))
        for w in words:
            self.assertIn(w, f["backend"]["reason"])
        return f

    def test_no_engine_fault(self):
        self.assertIsNone(self.report.get("backend_error"))

    def test_correct_functions_are_proved(self):
        for name in ("Clamp", "Max_Of", "Next", "Add_Byte", "Swap"):
            with self.subTest(name):
                self.proved(name)

    def test_helper_is_proved_in_the_same_run(self):
        self.assertIn("Next with the contract written above it", self.proved("Use_Next")["reason"])

    def test_counterexample_is_run_on_the_real_function(self):
        f = self.f["Rare"]
        self.assertEqual(f["status"], "counterexample_confirmed", (f.get("reason"), f.get("backend")))
        self.assertEqual(f["found_by"], "gnatprove")
        x = f["universal"]["failures"][0]["inputs"]["X"]
        self.assertTrue(0 <= x <= 100000 and x + x + x == 37035 and not x - 1 > x)

    def test_loop_without_invariant_is_open(self):
        self.open("Max_Open", "postcondition")

    def test_every_lower_bound_of_an_array_counts(self):
        self.open("First_Bad", "index")

    def test_contradictory_requires_is_not_a_proof(self):
        self.open("Never", "no input meets them")

    def test_what_is_not_stated_exactly_is_not_asked(self):
        for name in ("Half", "Has_Pre"):
            self.assertNotEqual(self.f[name]["status"], "tool_proved")
            self.assertNotEqual((self.f[name].get("backend") or {}).get("tool"), "gnatprove")


@unittest.skipUnless(gnatprove.BACKEND.detect(), "GNATprove is not installed")
class FalseProofs(unittest.TestCase):
    def ask(self, text, name):
        return gnatprove.BACKEND.check(text, "ada", name, project.source_specs(text, "ada").get(name), {})

    def test_wrong_functions(self):
        names = [f["name"] for f in ada.LANGUAGE.functions(WRONG)]
        names = [n for n in names if n not in ("Hang", "Needs")]
        self.assertEqual(len(names), 20)
        with ThreadPoolExecutor(2) as pool:
            got = dict(zip(names, pool.map(lambda n: self.ask(WRONG, n), names)))
        for name, r in got.items():
            with self.subTest(name):
                self.assertIsNotNone(r)         # the tool was asked and gave no proof
                self.assertIn(r["status"], ("inconclusive", "potential_counterexample"), r.get("reason"))
                self.assertNotIn("did not accept", r["reason"])
        for name, word in (("Zero_Post", "a clause of the contract may have no value"), ("Index_Post", "index"),
                           ("Spin", "terminat"), ("Rec_A", "recursive"), ("Use_Hang", "terminat"), ("Use_Liar", "Traps.Liar"),
                           ("Uninitialised", "initialized"), ("Bad_Invariant", "invariant")):
            with self.subTest(name):
                self.assertIn(word, got[name].get("reason", "") + str(got[name].get("failures", "")))
        for name in ("Wrap_Byte", "Overflow"):
            v = got[name]["failures"][0]["inputs"]
            total = v["A"] + v["B"]
            self.assertFalse(0 <= total < 256 if name == "Wrap_Byte" else -2 ** 31 <= total < 2 ** 31, v)

    def test_text_that_makes_the_tool_believe_is_refused(self):
        for name, body in BELIEVE.items():
            text = TEXT % (name, body)
            with self.subTest(name):
                self.assertIsNone(self.ask(text, name))
                # and if such text did reach the tool, its result files are not read as a proof
                with mock.patch.object(gnatprove, "forbid", lambda f: None), mock.patch.object(
                        gnatprove, "OWN", gnatprove.OWN | {"annotate"}):
                    r = self.ask(text, name)
                self.assertEqual(r["status"], "inconclusive", r)

    def test_specification_file_and_library_function(self):
        text = "package P with SPARK_Mode, Pure is\n   -- requires: x < 100\n   -- ensures: result == x + %d\n" \
               "   function Next (X : Integer) return Integer is (X + 1);\nend P;\n"
        self.assertEqual(self.ask(text % 1, "Next")["status"], "tool_proved")
        self.assertEqual(self.ask(text % 2, "Next")["status"], "potential_counterexample")
        text = "-- requires: b > 0\n-- ensures: result == a // b\nfunction Quot (A, B : Integer) return Integer\n  with SPARK_Mode\nis\n" \
               "begin\n   return %s;\nend Quot;\n"
        self.assertEqual(self.ask(text % "(A - A mod B) / B", "Quot")["status"], "potential_counterexample")   # A - A mod B overflows
        self.assertEqual(self.ask(text % "(if A >= 0 then A / B else -((-(A + 1)) / B) - 1)", "Quot")["status"], "tool_proved")
        self.assertNotEqual(self.ask(text % "A / B", "Quot")["status"], "tool_proved")


class Translation(unittest.TestCase):
    """What is written for GNATprove, without running it."""

    def clause(self, text, **types):
        f = ada.File("package body P is type Arr is array (Natural range <>) of Integer; type W is mod 2 ** 64; end P;")
        known = ada.Types(f)
        params = {p: (t, known.get(t), "in out" if p.startswith("m") else "in") for p, t in types.items()}
        ret = ada.Ty("Integer")
        ret.info = known.get("Integer")
        return gnatprove.Clause(params, ret, "F", True).clause(text)

    def test_exact_arithmetic(self):
        self.assertEqual(self.clause("x + y > 0", x="Integer", y="Integer"), "(((Ap_Conv.L (x) + Ap_Conv.L (y)) > Ap_Conv.L'(0)))")
        # these may leave 64 bits
        for text, types in (("x + y > 0", {"x": "Long_Integer", "y": "Long_Integer"}), ("x * x * x > 0", {"x": "Integer"}),
                            ("x + 1 > x", {"x": "W"}), ("-x > 0", {"x": "Long_Integer"}), ("abs(x) >= 0", {"x": "Long_Integer"})):
            self.assertIn("Ap_Big.", self.clause(text, **types))

    def test_entry_values(self):
        self.assertIn("m'Old", self.clause("result == old(m)", m="Integer"))
        self.assertNotIn("'Old", self.clause("result == m", m="Integer"))
        self.assertIn("m'Old (Natural (", self.clause("old(m[0]) == 1", m="Arr"))

    def test_not_stated(self):
        for text, types in (("x == 1.5", {"x": "Integer"}), ("x", {"x": "Integer"}), ("y == 1", {"x": "Integer"}), ("x == 1", {"x": "Float"}),
                            ("x == [1]", {"x": "Arr"}), ("s[0] == 'a'", {"s": "String"}), ("x == True", {"x": "Integer"}),
                            ("(x == 1 ==> x > 0) && x == 2", {"x": "Integer"}), ("x ** 2 == 1", {"x": "Integer"})):
            with self.assertRaises(gnatprove.No, msg=text):
                self.clause(text, **types)

    def make(self, text, name="F"):
        return gnatprove.generate(text, name, {"ensures": ["result == x"]})

    def test_statements_are_not_changed(self):
        text = "package body P is\n   function G (X : Integer) return Integer is (X);\n\n   function F (X : Integer) return Integer is\n" \
               "   begin\n      return X;  --  as it is\n   end F;\nend P;\n"
        made = self.make(text)["files"]["p.adb"].split("\n")
        self.assertEqual(made[1].strip(), "")          # G is not needed
        self.assertEqual(made[4:], text.split("\n")[4:])
        self.assertIn("return Integer  with Post => ", made[3])

    def test_refused_source(self):
        ok = "package body P is\n%s\n   function F (X : Integer) return Integer %sis (X);\nend P;\n"
        self.make(ok % ("", ""))
        for before, on in (("   function \"+\" (A, B : Integer) return Integer is (0);", ""), ("   pragma SPARK_Mode (Off);", ""),
                           ("   subtype T is Integer with Predicate => T > 3;", ""), ("   State : Integer := 0;", ""),
                           ("   function F (X : Boolean) return Integer is (0);", "")):
            with self.assertRaises(gnatprove.No, msg=before):
                self.make(ok % (before, on))
        text = "package body P is\n   function F (X : Integer) return Integer;\n   pragma Precondition (X = 7);\n" \
               "   function F (X : Integer) return Integer is (X);\nend P;\n"
        with self.assertRaises(gnatprove.No):
            self.make(text)
        with self.assertRaises(gnatprove.No):           # the body of G is in another file
            self.make("package body P is\n   function G (X : Integer) return Integer;\n   function F (X : Integer) return Integer is (G (X));\nend P;\n")
        with self.assertRaises(gnatprove.No):
            self.make("with Ada.Containers.Vectors;\n" + ok % ("", ""))


if __name__ == "__main__":
    unittest.main()
