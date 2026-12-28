"""Lean must connect both declarations, the actuals and the requested contract."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel

MODULE = "\n".join((ROOT / "ap" / (part + ".lean")).read_text(encoding="utf8") for part in
                   ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "HelperCall"))
C = "static int twice(int x) { return 2 * x; }\nstatic int count(int n, int used) { return twice(n - used); }"
SOURCES = {
    "python": "def twice(x: int): return 2 * x\ndef count(n: int, used: int):\n    return twice(n - used)\n",
    "c": C,
    "cpp": C,
    "java": "class Count { " + C + " }",
    "rust": "fn twice(x: i32) -> i32 { 2 * x }\npub fn count(n: i32, used: i32) -> i32 { twice(n - used) }",
}


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class HelperBindingTests(unittest.TestCase):
    def test_call_source_binding(self):
        names = ["AffineVC.callSound"]
        code = MODULE + """
open AffineVC
def ids : Words := [asciiWord "n", asciiWord "used"]
def params : Words := [asciiWord "x"]
def rules : Words := [asciiWord "0 <= used <= n <= 100000"]
def helperRules : Words := [asciiWord "0 <= x <= 100000"]
def equation := asciiWord "result == 2 * n - 2 * used"
def program : DirectCall := ⟨.minus .x .y, .lit 0, .lit 0, .left 2 .x⟩
"""
        for lang, source in SOURCES.items():
            fixed = "false" if lang == "python" else "true"
            domain = "fits x ∧ fits y ∧ " if fixed == "true" else ""
            callee = "fits a ∧ " if fixed == "true" else ""
            names.append("checked_" + lang)
            code += f"""
set_option maxRecDepth 2048 in
theorem checked_{lang} : callContract .{lang} [] (asciiWord "count") (asciiWord "twice")
    {list(source.encode())} equation rules helperRules := by
  refine ⟨ids, params, program, rfl, ⟨0,0,0,?_⟩, ?_⟩
  · change {"fits 0 ∧ fits 0 ∧ " if fixed == "true" else ""}(0 ≤ (0:Int) ∧ 0 ≤ (0:Int) ∧ (0:Int) ≤ 100000)
    {"simp [fits]" if fixed == "true" else "decide"}
  · intro x y z h
    change {domain}(0 ≤ y ∧ y ≤ x ∧ x ≤ 100000) at h
    change callExec {fixed} x y z program (fun a _ _ => {callee}(0 ≤ a ∧ a ≤ 100000))
      (fun r => r = 2*x - 2*y)
    apply callSound
    simp [callVC, branchSafe, program, value, safe, fits] at * <;> omega
"""
        code += "".join(f"#print axioms {name}\n" for name in names)
        kernel.check_lean_module(code, names)

    def test_call_rejected_sources(self):
        code = MODULE + "\nopen AffineVC\n"
        cases = [
            ("c", C.replace("twice(n", "other(n")),
            ("cpp", C.replace("twice(n", "twice(n, n")),
            ("java", SOURCES["java"].replace("static int count", "int count")),
            ("rust", SOURCES["rust"].replace("twice(n", "count(n")),
            ("python", SOURCES["python"].replace("    return", "return")),
            ("python", SOURCES["python"].replace("def count", "    def count")),
            ("python", SOURCES["python"] + "twice = count\n"),
            ("c", C.replace("int used", "int twice").replace("n - used", "n")),
            ("c", C + "\nint extra() {return 0;}"),
        ]
        names = []
        for i, (lang, src) in enumerate(cases):
            names.append(f"rejected{i}")
            code += f"""set_option maxRecDepth 2048 in
theorem rejected{i} : readCall .{lang} [] (asciiWord "count") (asciiWord "twice")
  {list(src.encode())} = none := by rfl
"""
        code += "".join(f"#print axioms {name}\n" for name in names)
        kernel.check_lean_module(code, names)

    def test_call_obligations(self):
        code = MODULE + """
open AffineVC
def allInputs (_a _b _c : Int) := True
def anyOutput (_r : Int) := True
def inc := Expr.plus .x (.lit 1)
theorem ignoredOverflow : ¬callExec true 2147483647 0 0
    ⟨.x,inc,.lit 0,.x⟩ allInputs anyOutput := by
  intro h
  have bad := h.2.1 rfl
  simp [inc,safe,value,fits] at bad
theorem calleeOverflow : ¬callExec true 2147483647 0 0
    ⟨.x,.lit 0,.lit 0,inc⟩ allInputs anyOutput := by
  intro h
  have bad := h.2.2.2.2.1 rfl
  change safe 2147483647 0 0 inc at bad
  simp [inc,safe,value,fits] at bad
theorem outsideDomain : ¬callExec false 4 9 0
    ⟨.minus .x .y,.lit 0,.lit 0,.x⟩ (fun a _ _ => 0 ≤ a) anyOutput := by
  intro h
  have bad : (0:Int) ≤ 4 - 9 := h.2.2.2.1
  omega
theorem argumentOrder : readCall .c [] (asciiWord "run") (asciiWord "diff")
    (asciiWord "int diff(int a,int b){return a-b;} int run(int n,int m){return diff(m,n);}") =
    some ([asciiWord "n",asciiWord "m"],[asciiWord "a",asciiWord "b"],
      ⟨.y,.x,.lit 0,.minus .x .y⟩) := by rfl
#print axioms ignoredOverflow
#print axioms calleeOverflow
#print axioms outsideDomain
#print axioms argumentOrder
"""
        kernel.check_lean_module(code, ["ignoredOverflow", "calleeOverflow", "outsideDomain", "argumentOrder"])
