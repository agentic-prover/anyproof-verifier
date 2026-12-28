"""Check guarded returns from complete source bytes, including unreachable overflow."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel


MODULE = "\n".join((ROOT / "ap" / (part + ".lean")).read_text() for part in
                   ("Affine", "Syntax", "ContractText", "Bindings", "Bounds", "Machine32", "Branch"))
SOURCES = {
    "python": "def count(n: int, used: int):\n    if n == used:\n        return 0\n    return 2 * (n - used)\n",
    "c": "static int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); }",
    "cpp": "int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); }",
    "java": "class Count { static int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); } }",
    "rust": "pub fn count(n: i32, used: i32) -> i32 { if n == used { 0 } else { 2 * (n - used) } }",
}


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class BranchTests(unittest.TestCase):
    def test_branch_sources(self):
        code = MODULE + """
open AffineVC
def ids : Words := [asciiWord "n", asciiWord "used"]
def rules : Words := [asciiWord "0 <= used <= n <= 100000"]
def resultText := asciiWord "result == 2 * n - 2 * used"
def program : Branch := ⟨⟨.x, .eq, .y⟩, .lit 0, .left 2 (.minus .x .y)⟩
"""
        inventory = ["AffineVC.branchSound"]
        for lang, source in SOURCES.items():
            fixed = "false" if lang == "python" else "true"
            inventory.append("checked_" + lang)
            code += f"""
theorem checked_{lang} : branchContract .{lang} [] (asciiWord "count")
    {list(source.encode())} resultText rules := by
  refine ⟨ids,program,rfl,⟨0,0,0,?_⟩,?_⟩
  · change textRequires {fixed} ids rules 0 0 0
    {"change fits 0 ∧ fits 0 ∧ (0 ≤ (0:Int) ∧ 0 ≤ (0:Int) ∧ (0:Int) ≤ 100000)" if fixed == "true" else "change 0 ≤ (0:Int) ∧ 0 ≤ (0:Int) ∧ (0:Int) ≤ 100000"}
    {"simp [fits]" if fixed == "true" else "decide"}
  · intro x y z h
    change {"fits x ∧ fits y ∧ " if fixed == "true" else ""}(0 ≤ y ∧ y ≤ x ∧ x ≤ 100000) at h
    change branchExec {fixed} x y z program (fun r => r = 2*x - 2*y)
    apply branchSound
    simp [branchVC, branchSafe, program, atomHolds, value, safe, fits] at * <;> omega
"""
        code += "".join(f"#print axioms {name}\n" for name in inventory)
        kernel.check_lean_module(code, inventory)

    def test_branch_safety(self):
        code = MODULE + """
open AffineVC
def guardMax : GuardAtom := ⟨.x,.eq,.lit 2147483647⟩
def increment : Expr := .plus .x (.lit 1)
theorem guardedIncrement (x y z : Int) (hx : fits x) :
    branchExec true x y z ⟨guardMax,.x,increment⟩ fits := by
  apply branchSound
  simp [branchVC, branchSafe, guardMax, increment, atomHolds, value, safe, fits] at * <;> omega
theorem unsafeGuard : ¬branchExec true 2147483647 0 0
    ⟨⟨increment,.gt,.lit 0⟩,.x,.x⟩ fits := by
  intro h
  have bad := h.1 rfl
  simp [increment, safe, value, fits] at bad
theorem unsafeArm : ¬branchExec true 2147483647 0 0 ⟨guardMax,increment,.x⟩ fits := by
  intro h
  have bad := (h.2.2.1 (by change (2147483647:Int) = 2147483647; rfl)).1 rfl
  simp [increment, safe, value, fits] at bad
#print axioms guardedIncrement
#print axioms unsafeGuard
#print axioms unsafeArm
"""
        kernel.check_lean_module(code, ["guardedIncrement", "unsafeGuard", "unsafeArm"])

    def test_branch_malformed(self):
        code = MODULE + "\nopen AffineVC\n"
        cases = [
            ("python", SOURCES["python"].replace("        return", "    return")),
            ("python", SOURCES["python"] + "    return 0\n"),
            ("c", SOURCES["c"].replace("==", "= =")),
            ("cpp", SOURCES["cpp"].replace("n ==", "n++ ==")),
            ("java", SOURCES["java"] + " class Extra {}"),
            ("rust", SOURCES["rust"].replace("else", "otherwise")),
        ]
        names = []
        for index, (lang, source) in enumerate(cases):
            names.append(f"rejected{index}")
            code += f'theorem rejected{index} : readBranch .{lang} [] (asciiWord "count") {list(source.encode())} = none := by rfl\n'
        code += "".join(f"#print axioms {name}\n" for name in names)
        kernel.check_lean_module(code, names)
