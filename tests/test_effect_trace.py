"""A frame certificate must cover the exact instructions, domain and clause."""
from pathlib import Path
import sys
import json
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, effects, kernel, planner
from ap.core import Project
from ap.frontends import adapters

RAW = b"""def remaining_width(width: int, shift: int) -> int:
    if shift >= width:
        return 0
    return width - shift
"""
RULES = ["width >= 0", "shift >= 0"]
SYMBOL = "remaining_width"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class FrameTests(unittest.TestCase):
    def test_direct_frame(self):
        source = b"def seconds_to_ms(seconds: int) -> int:\n    return seconds * 1000\n"
        symbol, claim, rules = "seconds_to_ms", "No exceptions for valid inputs", ["seconds >= 0"]
        r = effects.prove(source, symbol, claim, rules)
        self.assertIn("theorem physicalReturn", r["bytecode_proof"]["theorem"])
        self.assertIn("directFrame", r["proof"]["theorem"])
        self.assertEqual(r["end_to_end"], "not established")
        cert = contracts.compact_proof(r)
        for raw in (source.replace(b"1000", b"1001"), source.replace(b"return", b"print(seconds); return"),
                    source.replace(b"return", b"global last; last = seconds; return"),
                    source.replace(b"* 1000", b"// 0")):
            with self.assertRaises(ValueError):
                effects.prove(raw, symbol, claim, rules, replay=cert)
        with self.assertRaises(ValueError):
            effects.prove(source, symbol, claim, [*rules, "seconds < 0"])
        with patch.object(effects, "stream", return_value=[(151, 0), (124, 0), (83, 0)]):
            with self.assertRaises(ValueError):
                effects.prove(source, symbol, claim, rules)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            name = "duration_units.py"
            (root / name).write_bytes(source)
            contracts.refresh(db, name)
            contracts.specify(db, name, symbol, requires=rules, raises=[claim])
            plan = planner.source_plan(db, name, symbol, claim)
            self.assertTrue(contracts.save_proof(db, **plan["certify_args"]).get("saved"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(planner.source_plan(db, name, symbol, claim)["saved_assurance"]["kernel"], "Lean 4")

    def test_recover_stripped_frame(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            name, symbol = "duration_units.py", "seconds_to_ms"
            claim, rules = "No exceptions for valid inputs", ["seconds >= 0"]
            (root / name).write_text("def seconds_to_ms(seconds: int) -> int:\n    return seconds * 1000\n")
            contracts.refresh(db, name)
            contracts.specify(db, name, symbol, requires=rules, raises=[claim])
            args = dict(path=name, symbol=symbol, claim=claim, requires=rules)
            self.assertTrue(contracts.save_proof(db, **args).get("saved"))
            path = contracts.file_for(db, name)
            data = json.loads(path.read_bytes())
            record = data["units"][symbol]["clauses"][-1]["evidence"]
            record["certificate"]["theorem_sha256"] = "0" * 64
            path.write_text(json.dumps(data))
            corrupt = path.read_bytes()
            self.assertNotIn("save_args", contracts.source_proof(db, **args))
            self.assertEqual(path.read_bytes(), corrupt)
            stripped = contracts.load(db, name)
            unit = stripped["units"][symbol]
            self.assertEqual(contracts._tag(unit, unit["clauses"][-1]), "stale")
            path.write_text(json.dumps(stripped))
            before = path.read_bytes()
            checked = contracts.source_proof(db, **args)
            self.assertEqual(checked.get("save_args"), args)
            self.assertEqual(path.read_bytes(), before)
            with patch.object(effects, "prove", side_effect=ValueError("proof unavailable")):
                self.assertNotIn("saved", contracts.save_proof(db, **args))
            self.assertEqual(path.read_bytes(), before)
            self.assertTrue(contracts.save_proof(db, **checked["save_args"]).get("saved"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(planner.source_plan(db, name, symbol, claim)["saved_assurance"]["kernel"], "Lean 4")
            self.assertNotIn("save_args", contracts.source_proof(db, **args))

    def test_frame_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "width.py"
            (root / name).write_bytes(RAW)
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][SYMBOL]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            contracts.add(unit, "effects", effects.CLAIM, "agent")
            contracts.store(db, saved)
            before = contracts.file_for(db, name).read_bytes()
            report = contracts.certify_file(db, name)
            self.assertEqual(report["status"], "partial", str(report)[:500])
            row = report["results"][-1]
            self.assertEqual(row["certificate_format"], effects.FORMAT)
            self.assertEqual(contracts.file_for(db, name).read_bytes(), before)
            self.assertTrue(contracts.save_proof(db, **row["save_args"])["saved"])
            contracts.replay_lean.cache_clear()
            plan = planner.source_plan(db, name, SYMBOL, effects.CLAIM)
            self.assertEqual(plan["saved_assurance"]["kernel"], "Lean 4")
            self.assertEqual(plan["status"], "pending")
            saved = contracts.load(db, name)
            unit = saved["units"][SYMBOL]
            clause = unit["clauses"][-1]
            record = clause["evidence"]
            for key, value in (("format", "wrong"), ("feasible_input", [-1, 0, 0])):
                changed = dict(record, certificate=dict(record["certificate"], **{key: value}))
                with self.assertRaises(ValueError):
                    contracts.restore_lean(RAW, name, saved["sha256"], SYMBOL, unit, clause, changed, saved)
            other = dict(clause, kind="ensures")
            changed = dict(record, obligation_sha256=contracts.obligation(unit, other))
            with self.assertRaises(ValueError):
                contracts.restore_lean(RAW, name, saved["sha256"], SYMBOL, unit, other, changed, saved)
            (root / name).write_bytes(RAW.replace(b">=", b">"))
            self.assertEqual(contracts.source_proof(db, **row["save_args"])["status"], "proof_withheld")

    def test_frame_fail_closed(self):
        for raw in (b"@watch\n" + RAW, RAW.replace(b"return 0", b"print(width)\n        return 0"),
                    RAW.replace(b"return 0", b"width.value = 1\n        return 0")):
            with self.assertRaises(ValueError):
                effects.prove(raw, SYMBOL, effects.CLAIM, RULES)
        with patch.object(effects, "stream", return_value=[(83, 0)]), self.assertRaises(ValueError):
            effects.prove(RAW, SYMBOL, effects.CLAIM, RULES)
        with self.assertRaises(ValueError):
            effects.prove(RAW, SYMBOL, effects.CLAIM, RULES + ["width < 0"])
        self.assertFalse(effects.supported("x.py", dict(kind="effects", text="no mutation")))

    def test_frame_forbidden_words(self):
        prelude = (Path(effects.__file__).parent / "EffectTrace.lean").read_text()
        code = "abbrev WordBytes := List Nat\n" + prelude.split("def frameReturn")[0]
        for op, arg in [(97, 0), (95, 0), (171, 1), (122, 13), (255, 0), (0, 1)]:
            code += f"example : localIntegerWord 12 ({op},{arg}) = false := by decide\n"
        code += """example : localIntegerWord 11 (121,0) = false := by decide
example : ¬framePreserved 12 [(83,0),(97,0)] := by
  intro h
  have run : ExternalTrace 12 [(83,0),(97,0)] (0 : Nat) 1 [true] :=
    .unknownStep (w := (97,0)) (by decide) (by decide) [true] (.empty 1)
  exact Nat.zero_ne_one (h Nat Bool 0 1 [true] run).1.symm
end AffineVC
#print axioms AffineVC.frameSound
"""
        kernel.check_lean_module(code, {"AffineVC.frameSound"})

    def test_frame_branch_decode(self):
        # Both CPython encodings must recover the same source-level guarded term.
        root = Path(effects.__file__).parent
        parts = ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32",
                 "Branch", "CountedLoop", "LoopCode", "EffectTrace")
        code = "\n".join((root / (part + ".lean")).read_text() for part in parts)
        code += """
open AffineVC
def expectedBranch : Branch := ⟨⟨.y,.ge,.x⟩,.lit 0,.minus .x .y⟩
def decode12 (k delta index : Nat) :=
  frameBranch 12 2 [none,some 0] [(151,0),(124,1),(124,0),(107,k),(0,0),(114,delta),
    (121,index),(124,0),(124,1),(122,10),(0,0),(83,0)]
theorem decodeAgreement : decode12 92 1 1 = some expectedBranch ∧
    frameBranch 11 2 [none,some 0] [(151,0),(124,1),(124,0),(107,5),(0,0),(0,0),(114,2),
      (100,1),(83,0),(124,0),(124,1),(122,10),(0,0),(83,0)] = some expectedBranch :=
  ⟨rfl,rfl⟩
example : decode12 92 2 1 = none := by rfl
example : decode12 92 1 0 = none := by rfl
example : decode12 93 1 1 = none := by rfl
example : decode12 68 1 1 ≠ some expectedBranch := by
  intro h
  have bad : GuardOp.gt = GuardOp.ge := congrArg (fun b => b.test.op) (Option.some.inj h)
  contradiction
#print axioms decodeAgreement
"""
        kernel.check_lean_module(code, {"decodeAgreement"})

    def test_frame_substituted_constants(self):
        original = effects.module

        def altered(*args):
            code, inventory = original(*args)
            self.assertIn("[none,some (0 : Int)]", code)
            return code.replace("[none,some (0 : Int)]", "[none,some (1 : Int)]"), inventory

        with patch.object(effects, "module", altered), patch.object(kernel, "check") as second:
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                effects.prove(RAW, SYMBOL, effects.CLAIM, RULES)
            second.assert_not_called()

    def test_normal_frame(self):
        claim = "No exceptions for valid inputs"
        checked = effects.prove(RAW, SYMBOL, claim, RULES)
        self.assertEqual(checked["status"], "kernel_checked")
        self.assertEqual(checked["end_to_end"], "not established")
        self.assertIn("branchNormal program", checked["proof"]["theorem"])
        self.assertIn("physicalReturn", checked["bytecode_proof"]["theorem"])
        cert = contracts.compact_proof(checked)
        with self.assertRaises(ValueError):
            effects.prove(RAW, SYMBOL, "No side effects", RULES, replay=cert)
        with self.assertRaises(ValueError):
            effects.prove(RAW.replace(b"return 0", b"raise ValueError()"), SYMBOL, claim, RULES)
        with self.assertRaises(ValueError):
            effects.prove(RAW.replace(b"width - shift", b"width // shift"), SYMBOL, claim, RULES)

    def test_frame_claim_kind(self):
        for claim, kind in effects.KINDS.items():
            self.assertTrue(effects.supported("a.py", dict(kind=kind, text=claim)))
            self.assertFalse(effects.supported("a.ts", dict(kind=kind, text=claim)))
            opposite = "raises" if kind == "effects" else "effects"
            self.assertFalse(effects.supported("a.py", dict(kind=opposite, text=claim)))
        self.assertFalse(effects.supported("a.py", dict(kind="effects", text="No side effects except logging.")))
        self.assertFalse(effects.supported("a.py", dict(kind="raises", text="No exceptions for float inputs.")))
