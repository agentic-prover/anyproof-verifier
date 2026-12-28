"""Check the induction argument and the byte-level loop grammar together."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel

MODULE = "\n".join((ROOT / "ap" / (part + ".lean")).read_text(encoding="utf8") for part in
                   ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "CountedLoop"))
SOURCES = {
    'python': 'def count(n: int, used: int):\n    total = 0\n    for i in range(n - used):\n        total += 2\n    return total\n',
    'c': 'static int count(int n, int used) { int total = 0; for (int i = 0; i < n-used; i++) total += 2; return total; }',
    'cpp': 'static int count(int n, int used) { int total = 0; for (int i = 0; i < n-used; i++) total += 2; return total; }',
    'java': 'class Count { static int count(int n, int used) { int total = 0; for (int i = 0; i < n-used; i++) total += 2; return total; } }',
    'rust': 'pub fn count(n: i32, used: i32) -> i32 { let mut total = 0; for _ in 0..(n-used) { total += 2; } total }',
}


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class CountedLoopTests(unittest.TestCase):
    def test_loop_induction(self):
        names = {"AffineVC.loopSound", "AffineVC.prefixSound", "AffineVC.traceUnique"}
        code = MODULE + """
open AffineVC
def ids : Words := [asciiWord "n", asciiWord "used"]
def rules : Words := [asciiWord "0 <= used <= n <= 100000"]
def claim := asciiWord "result == 2 * n - 2 * used"
def program : CountedLoop := ⟨.lit 0, .minus .x .y, 2⟩
"""
        for lang, source in SOURCES.items():
            names.add("checked_" + lang)
            fixed = "false" if lang == "python" else "true"
            domain = "" if lang == "python" else "fits x ∧ fits y ∧ "
            code += f"""
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem checked_{lang} : loopContract .{lang} [] (asciiWord "count")
    {list(source.encode())} claim rules := by
  refine ⟨ids,program,rfl,⟨0,0,0,?_⟩,?_⟩
  · change {domain.replace("x", "0").replace("y", "0")}0 ≤ (0:Int) ∧ 0 ≤ (0:Int) ∧ 0 ≤ (100000:Int)
    simp [fits]
  · intro x y z h
    change {domain}0 ≤ (y:Int) ∧ y ≤ x ∧ x ≤ 100000 at h
    change loopExec {fixed} x y z program (fun r => r = 2*x - 2*y)
    apply loopSound
    simp [loopVC, program, branchSafe, safe, plusStep, value, fits] at * <;>
      repeat' first | constructor | (intro) | omega
"""
        kernel.check_lean_module(code + "".join(f"#print axioms {n}\n" for n in names), names)

    def test_loop_source_rejection(self):
        c = SOURCES["c"]
        py = SOURCES["python"]
        rust = SOURCES["rust"]
        cases = [
            ("c", c.replace("i++", "i--")), ("c", c.replace("i++", "i + +")),
            ("cpp", c.replace("i <", "i <=")), ("c", c.replace("i <", "n <")),
            ("c", c.replace("i++", "n++")), ("c", c.replace("n-used", "n-i")),
            ("java", SOURCES["java"].replace("total +=", "n +=")),
            ("c", c.replace("return total", "return used")),
            ("c", c.replace("int total", "int n")), ("c", c.replace("+= 2", "+= n")),
            ("python", py.replace("    return", "        return")),
            ("python", py.replace("for i", "for total")),
            ("python", py.replace("count(", "range(")),
            ("python", py.replace("range(n", "list(n")),
            ("rust", rust.replace("0..", "0..=")),
            ("rust", rust.replace("0..", "1..")),
            ("rust", rust.replace("total += 2;", "total += 2; break;")),
        ]
        names = {f"rejected_{i}" for i in range(len(cases))}
        code = MODULE + "\nopen AffineVC\n"
        for i, (lang, source) in enumerate(cases):
            name = "range" if "def range(" in source else "count"
            code += f"""set_option maxRecDepth 4096 in
theorem rejected_{i} : readLoop .{lang} [] (asciiWord "{name}") {list(source.encode())} = none := by rfl
"""
        kernel.check_lean_module(code + "".join(f"#print axioms {n}\n" for n in names), names)

    def test_loop_boundaries(self):
        code = MODULE + """
open AffineVC
theorem emptyRange : loopExec true 0 3 0 ⟨.lit 7, .minus .x .y, 2⟩ (fun r => r = 7) := by
  apply loopSound
  simp [loopVC, branchSafe, safe, value, fits, plusStep, show max (-3:Int) 0 = 0 by decide] <;> omega
theorem tooLarge : ¬loopVC true 1073741824 0 0 ⟨.lit 0, .x, 2⟩
    (fun r => r = 2147483648) := by
  intro h
  have bad := h.2.2.1 1073741823 (by decide) (by decide)
  simp [branchSafe, safe, value, plusStep, fits] at bad
theorem wrongResult : ¬loopVC true 1 0 0 ⟨.lit 0, .x, 3⟩ (fun r => r = 2) := by
  intro h
  have bad := h.2.2.2
  simp [value, show max (1:Int) 0 = 1 by decide] at bad
#print axioms emptyRange
#print axioms tooLarge
#print axioms wrongResult
"""
        kernel.check_lean_module(code, {"emptyRange", "tooLarge", "wrongResult"})
