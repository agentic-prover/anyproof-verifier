"""Ada is tested against its contracts by running the real function, compiled by GNAT with its checks on."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import langtest, project
from ap.engine.backends import find_tool
from ap.engine.langplugins import ada

BODY = """with Interfaces; use Interfaces;
package body Samples is

   type Int_Array is array (Positive range <>) of Integer;
   type Zero_Array is array (Natural range <>) of Long_Integer;
   Limit : constant := 2 ** 4;
   type Percent is range 0 .. 100;
   type Byte is mod 2 ** 8;
   subtype Small is Integer range -Limit .. Limit - 1;
   Too_Small : exception;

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
      for X of Xs loop
         if X > M then
            M := X;
         end if;
      end loop;
      return M;
   end Max_Of;

   -- requires: len(xs) > 0
   -- ensures: exists(k, 0, len(xs), xs[k] == result)
   function Max_Wrong (Xs : Int_Array) return Integer is
      M : Integer := 0;
   begin
      for I in Xs'Range loop
         M := Integer'Max (M, Xs (I));
      end loop;
      return M;
   end Max_Wrong;

   -- the index is not checked against the length
   -- requires: i >= 0
   -- ensures: result == xs[i]
   function Nth (Xs : Zero_Array; I : Natural) return Long_Integer is (Xs (I));

   -- ensures: result == a + b
   function Add (A, B : Integer) return Integer is
   begin
      return A + B;
   end Add;

   -- a modular type wraps silently
   -- ensures: result == a + b
   function Add_Byte (A : Byte; B : Byte) return Byte is (A + B);

   -- ensures: result == a // b
   function Quot (A, B : Integer) return Integer is (A / B);

   -- requires: a >= 0 && b >= 0
   -- ensures: result == a // b
   function Quot_Zero (A, B : Integer) return Integer is (A / B);

   -- wrong at the limit of the type only
   -- ensures: result == x + 1
   function Next_Long (X : Long_Integer) return Long_Integer is (X + 1);

   -- Ada's "/" rounds toward zero
   -- requires: b != 0
   -- ensures: result == tdiv(a, b) && a == b * result + rem(a, b)
   function Quot_Ok (A, B : Integer) return Integer is (A / B);

   -- ensures: result == 100 - p
   function Rest (P : Percent) return Percent is (100 - P);

   -- ensures: result <= 14
   function Bounded (S : Small) return Small is (S);

   -- the function declines negative inputs
   -- ensures: result * result <= n && (result + 1) * (result + 1) > n
   function Root (N : Integer) return Natural is
      R : Natural := 0;
   begin
      if N < 0 then
         raise Too_Small with "no root of" & N'Image;
      end if;
      while (R + 1) <= N / (R + 1) loop
         R := R + 1;
      end loop;
      return R;
   end Root;

   -- ensures: result == n
   function Declines (N : Integer) return Integer is
   begin
      if N mod 2 = 1 then
         raise Constraint_Error;
      elsif N mod 4 = 2 then
         raise Program_Error with "not divisible by four";
      end if;
      return N;
   end Declines;

   -- a value that is not a number is an error of the run-time library, not a decision of the function
   -- ensures: result >= 0
   function Parse (S : String) return Integer is (Integer'Value (S));

   -- ensures: result == n
   function Deep (N : Integer) return Integer is
   begin
      if N <= 0 then
         return N;
      end if;
      return Deep (N + 1) - 1;
   end Deep;

   -- requires: n > 10
   -- ensures: result == n
   function Asserts (N : Integer) return Integer is
   begin
      pragma Assert (N /= 11, "eleven");
      return N;
   end Asserts;

   -- outside the function's own precondition nothing is asked of it
   -- ensures: result > 3
   function Has_Pre (N : Integer) return Integer with Pre => N > 3 is
   begin
      return N;
   end Has_Pre;

   -- ensures: result == n
   function Breaks_Pre (N : Integer) return Integer is
   begin
      return Has_Pre (N);
   end Breaks_Pre;

   -- ensures: a == old(b) && b == old(a)
   procedure Swap (A, B : in out Integer) is
      T : constant Integer := A;
   begin
      A := B;
      B := T;
   end Swap;

   -- requires: len(xs) > 0
   -- ensures: forall(k, 0, len(xs), xs[k] == old(xs[k]) + 1)
   procedure Bump (Xs : in out Int_Array) is
   begin
      for I in Xs'First .. Xs'Last - 1 loop
         Xs (I) := Xs (I) + 1;
      end loop;
   end Bump;

   -- requires: len(s) > 0
   -- ensures: len(result) == 2 * len(s) && result[0] == s[0]
   function Twice (S : String) return String is (S & S);

   -- ensures: result * 2 == x
   function Half (X : Long_Float) return Long_Float is (X / 2.0);

   -- ensures: result == (not a)
   function Negate (A : Boolean) return Boolean is (not A);

   -- ensures: result == x
   function Wide (X : Unsigned_64) return Unsigned_64 is (X);

   -- no clause has a value: x // 0
   -- ensures: result // 0 == 1
   function No_Value (X : Integer) return Integer is (X);

   type Color is (Red, Green);
   -- ensures: result == 0
   function Of_Color (C : Color) return Integer is (Color'Pos (C));

   generic
      type T is range <>;
   -- ensures: result == 0
   function Gen (X : T) return Integer;
   function Gen (X : T) return Integer is (0);

   -- ensures: result == 0
   function Over (X : Integer) return Integer is (0);
   function Over (X : Boolean) return Integer is (0);

   -- ensures: q == x
   procedure Gives (X : Integer; Q : out Integer) is
   begin
      Q := X;
   end Gives;

   function Outer (X : Integer) return Integer is
      -- ensures: result == 0
      function Inner (Y : Integer) return Integer is (0);
   begin
      return Inner (X);
   end Outer;

end Samples;
"""


def report(text):
    return {f["name"]: f for f in project.traced_report(text, "ada", project.source_specs(text, "ada"), 4000)["functions"]}


@unittest.skipUnless(find_tool("gnatmake"), "GNAT is not installed")
class AdaBody(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f = report(BODY)

    def passes(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tested_no_violation", (name, f["reason"]))
        self.assertIn("not a proof", f["reason"])
        self.assertNotIn("not evaluated", f["reason"])
        return f

    def fails(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "counterexample_confirmed", (name, f["reason"]))
        return f["universal"]["failures"][0]

    def test_correct_functions(self):
        for name in ("Clamp", "Max_Of", "Quot_Ok", "Rest", "Root", "Declines", "Has_Pre", "Swap", "Twice", "Half", "Negate", "Wide"):
            with self.subTest(name):
                self.passes(name)

    def test_wrong_result(self):
        xs = self.fails("Max_Wrong")["inputs"]["Xs"]
        self.assertTrue(xs and max(xs) < 0, xs)
        e = self.fails("Quot")                      # "/" rounds toward zero, "//" down
        a, b = e["inputs"]["A"], e["inputs"]["B"]
        self.assertTrue(b != 0 and a % b != 0 and (a < 0) != (b < 0))
        e = self.fails("Bounded")
        self.assertEqual(e["inputs"]["S"], 15)      # the last value of -Limit .. Limit - 1

    def test_changed_parameter(self):
        e = self.fails("Bump")
        self.assertIn("after the call", e["outcome"])
        self.assertTrue(e["inputs"]["Xs"])

    def test_overflow_is_a_failure(self):
        e = self.fails("Add")
        a, b = e["inputs"]["A"], e["inputs"]["B"]
        self.assertFalse(-2 ** 31 <= a + b < 2 ** 31)
        self.assertIn("overflow check failed", e["outcome"])

    def test_wraparound_breaks_the_clause(self):
        e = self.fails("Add_Byte")
        a, b = e["inputs"]["A"], e["inputs"]["B"]
        self.assertGreater(a + b, 255)
        self.assertEqual(e["outcome"], "returns %d" % ((a + b) % 256))

    def test_runtime_errors(self):
        e = self.fails("Nth")
        self.assertGreaterEqual(e["inputs"]["I"], len(e["inputs"]["Xs"]))
        self.assertIn("index check failed", e["outcome"])
        e = self.fails("Quot_Zero")
        self.assertIn("divide by zero", e["outcome"])
        self.assertEqual(e["inputs"]["B"], 0)
        self.assertEqual(self.fails("Next_Long")["inputs"], {"X": 2 ** 63 - 1})
        self.assertIn("bad input", self.fails("Parse")["outcome"])
        e = self.fails("Deep")
        self.assertIn("Storage_Error", e["outcome"])
        self.assertGreater(e["inputs"]["N"], 0)
        self.assertEqual(self.fails("Asserts")["inputs"], {"N": 11})

    def test_failed_precondition_of_a_call_is_a_failure(self):
        e = self.fails("Breaks_Pre")
        self.assertIn("failed precondition", e["outcome"])
        self.assertLessEqual(e["inputs"]["N"], 3)

    def test_clause_without_a_value_is_not_tested(self):
        f = self.f["No_Value"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("no clause of the contract could be evaluated", f["reason"])

    def test_uncallable(self):
        for name, word in (("Of_Color", "Color"), ("Gen", "generic"), ("Over", "more than once"), ("Gives", "mode out"),
                           ("Inner", "declared inside Outer")):
            with self.subTest(name):
                self.assertEqual(self.f[name]["status"], "unsupported")
                self.assertIn(word, self.f[name]["reason"])


@unittest.skipUnless(find_tool("gnatmake"), "GNAT is not installed")
class AdaFiles(unittest.TestCase):
    def one(self, text, name, status, *words):
        f = report(text)[name]
        self.assertEqual(f["status"], status, f["reason"])
        for w in words:
            self.assertIn(w, f["reason"])
        return f

    def test_library_level_function(self):
        text = ("with Ada.Numerics;\n-- requires: x > -1000 && x < 1000\n-- ensures: result == x * x\n"
                "function Square (X : Integer) return Integer is\nbegin\n   return X * X;\nend Square;\n")
        self.one(text, "Square", "tested_no_violation", "not a proof")
        self.one(text.replace("X * X;", "X + X;"), "Square", "counterexample_confirmed")

    def test_specification_file(self):
        text = ("package P with Pure, SPARK_Mode is\n   type Count is private;\n"
                "   -- requires: x < 100\n   -- ensures: result == x + 1\n"
                "   function Next (X : Integer) return Integer is (X + 1);\n%sprivate\n   type Count is new Integer;\nend P;\n")
        # a private type completed in the same list is legal in a specification only
        self.one(text % "", "Next", "unsupported", "does not compile on its own")
        self.one(text.replace("   type Count is private;\n", "") % "", "Next", "tested_no_violation")
        f = report(text % "   -- ensures: result == 0\n   function Other (X : Integer) return Integer;\n")
        self.assertIn("another file", f["Other"]["reason"])
        self.assertEqual(f["Next"]["status"], "unsupported")

    def test_what_reaches_outside_is_not_run(self):
        head = "%s\npackage body P is\n   %s\n   -- ensures: result == x\n   function F (X : Integer) return Integer is (X);\nend P;\n"
        for use, inside in (("with Ada.Text_IO;", ""), ("with Ada.Numerics.Float_Random;", ""), ("with GNAT.OS_Lib;", ""),
                            ("with Ada.Calendar;", ""), ("with My_Unit;", ""), ("", "Count : Integer := 0;"),
                            ("", "pragma Suppress (All_Checks);"),
                            ("", "procedure C with Import, Convention => C;")):
            with self.subTest(use + inside):
                self.one(head % (use, inside), "F", "unsupported", "not run on generated inputs")
        self.one(head % ("-- with Ada.Text_IO;", "--  Count : Integer;"), "F", "tested_no_violation")

    def test_type_of_the_specification_is_not_known(self):
        self.one("package body P is\n   -- ensures: result == 0\n   function F (X : Index) return Integer is (0);\nend P;\n",
                 "F", "unsupported", "Index", "not declared in this file")

    def test_ambiguous_exception_is_not_attributed(self):
        self.one("package body P is\n   -- ensures: result == 1\n   function F (S : String) return Integer is\n   begin\n"
                 "      if S'Length = 1 then raise Constraint_Error with S; end if;\n"
                 "      return Integer'Value (S);\n   end F;\nend P;\n", "F", "unsupported", "may come from")


class AdaReader(unittest.TestCase):
    def test_lines_and_types(self):
        fs = {f["name"]: f for f in ada.LANGUAGE.functions(BODY)}
        rows = BODY.split("\n")
        for f in fs.values():
            self.assertRegex(rows[f["line"] - 1], r"(function|procedure) " + f["name"])
        kinds = lambda n: [ada.LANGUAGE.kind(t) for _, t in fs[n]["params"]]
        self.assertEqual(kinds("Clamp"), ["int"] * 3)
        self.assertEqual(kinds("Nth"), ["list:int", "int"])
        self.assertEqual(kinds("Twice"), ["str"])
        info = fs["Bounded"]["params"][0][1].info
        self.assertEqual((info["lo"], info["hi"]), (-16, 15))
        self.assertEqual(project.source_specs(BODY, "ada")["Swap"], {"ensures": ["a == old(b) && b == old(a)"]})

    def test_characters_and_attributes(self):
        t = ada.tokens("X := Character'('a'); Y := A'First; Z := ''';  S := \"a\"\"--b\"; -- 'c'")
        self.assertEqual([x.text for x in t if x.kind in ("chr", "str")], ["'a'", "'''", '"a""--b"'])

    def test_structure(self):
        f = ada.File("""package body P is
   type R (D : Boolean) is record
      case D is when True => A : Integer; when False => null; end case;
   end record;
   type E is null record;
   function F (X : Integer) return Integer is
   begin
      <<Again>>
      for I in 1 .. 3 loop
         case X is when 1 => null; when others => if X > 2 then null; end if; end case;
      end loop;
      declare Y : Integer := (if X > 1 then 2 else 3); begin null; end;
      return Z : Integer := X do Z := (case X is when 1 => 2, when others => 3); end return;
   exception
      when others => return 0;
   end F;
begin
   null;
end P;
""")
        self.assertEqual([(s.name, s.form, len(s.inside)) for s in f.subs], [("F", "body", 1)])
        self.assertEqual(f.state, [])
        self.assertTrue(f.text[f.begin:].startswith("begin\n   null;"))

    def test_not_read_is_said(self):
        for text, word in (("package body P is\n   function F (X : Integer) return Integer is (X);\n", "does not end"),
                           ("package body P is\n   task T;\n   function F (X : Integer) return Integer is (X);\nend P;\n", "tasks"),
                           ("separate (Q)\nfunction F (X : Integer) return Integer is\nbegin\n   return X;\nend F;\n", "separate")):
            f = ada.LANGUAGE.functions(text)
            self.assertEqual([x["name"] for x in f], ["F"])
            self.assertIn(word, f[0]["params"][0][0])

    def test_names_are_compared_without_case(self):
        e = ada.LANGUAGE.expr(langtest.clause_tree("forall(k, 0, len(xs), XS[k] > lo)"), ["Xs", "Lo"])
        self.assertEqual(e, "forall(k, 0, len(Xs), Xs[k] > Lo)")


if __name__ == "__main__":
    unittest.main()
