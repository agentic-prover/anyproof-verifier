"""Lean declarations are review targets. Lexical discovery never certifies a proof."""
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from ap import contracts, units
from ap.core import Project
from ap.frontends import adapters


def inventory(text):
    language, found = units.extract("File.lean", text.encode())
    assert language == "lean"
    return {unit["name"]: unit for unit in found}


class LeanUnits(unittest.TestCase):
    def test_lean_inventory(self):
        root = Path(__file__).resolve().parents[1] / "ap"
        paths = sorted(root.glob("*.lean"))
        self.assertIn(root / "CallBindings.lean", paths)
        self.assertEqual(list(inventory((root / "CallBindings.lean").read_text())),
                         ["AnyProof.Flow.updatePost", "AnyProof.Flow.boundCall"])
        for path in paths:
            text = path.read_text()
            # Independent inventory for the repo's unindented declaration style.
            expected = re.findall(r"(?m)^(?:noncomputable )?(def|abbrev|theorem|structure|inductive) (\S+)", text)
            if not expected:
                continue
            found = inventory(text)
            self.assertEqual(len(found), len(expected), path)
            for (name, row), (kind, short) in zip(found.items(), expected):
                self.assertTrue(name == short or name.endswith("."+short), (path, name, short))
                self.assertEqual(row["kind"], kind)
                self.assertFalse(row["derived"])

    def test_lean_scopes(self):
        text = """namespace A.B
section Inner
/- Outer /- nested -/
theorem ghost : False := by sorry
-/
@[simp]
private def id' (x : Nat) := (fun k => k) x
-- def nope := 1
def label := r#"inside "
def fake := 1
"#
def marker := '"'
theorem ok : True := by trivial
end Inner
end A.B
namespace C
def label :=
  "theorem stillHidden : False"
end C
"""
        found = inventory(text)
        self.assertEqual(list(found), ["A.B.id'", "A.B.label", "A.B.marker", "A.B.ok", "C.label"])
        self.assertEqual(found["A.B.id'"]["lines"], [6, 7])
        self.assertEqual(found["A.B.label"]["lines"], [9, 11])
        self.assertEqual(found["A.B.ok"]["lines"], [13, 13])
        self.assertEqual(found["C.label"]["lines"], [17, 18])
        self.assertFalse(found["A.B.id'"]["calls"])

    def test_lean_fallback(self):
        for suffix in ["namespace Unclosed", "/- incomplete", 'def x := "oops', "end Missing",
                       "def y := 2", "macro foo : term => sorry", "def «a b» := 2",
                       "def a := `(def bogus := 1)", "mutual", "def\n z := 2",
                       "\n".join(f"def i{i} := 0" for i in range(units.MAX_UNITS))]:
            found = inventory("def y := 1\n"+suffix)
            self.assertEqual(list(found), ["<file>"], suffix)
            self.assertFalse(found["<file>"]["derived"])
        self.assertEqual(units.extract("a.lean", b"\xff")[1][0]["name"], "<file>")

    def test_lean_refresh(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name = "Proof.lean"
            file = db.root / name
            file.write_text("namespace Safe\ndef value := 1\ntheorem ok : value = 1 := rfl\nend Safe\n")
            # Simulate upgrading from a generic index. Never silently move old intent.
            old = units.extract("generic.unknown", b"x")[1]
            with patch.object(units, "extract", return_value=("lean", old)):
                contracts.refresh(db, name)
                contracts.specify(db, name, "<file>", ensures=["preserve original intent"])
            saved, _ = contracts.refresh(db, name)
            self.assertIn("<file>", contracts.removed_claims(saved))
            self.assertFalse(saved["units"]["Safe.ok"]["clauses"])
            contracts.specify(db, name, "Safe.ok", ensures=["value equals one"])
            file.write_text(file.read_text().replace("value := 1", "value := 2"))
            updated, change = contracts.refresh(db, name)
            self.assertIn("Safe.ok", change["changed"])
            theorem = updated["units"]["Safe.ok"]
            self.assertEqual(theorem["clauses"][0]["text"], "value equals one")
            self.assertNotEqual(contracts.state(theorem), "checked")
            self.assertEqual(theorem["body_sha256"], saved["units"]["Safe.ok"]["body_sha256"])
