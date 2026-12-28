"""The imported symbol, arguments, helper and caller must agree with both files."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, linked_call
from ap.core import Project
from ap.frontends import adapters
from anyproof import proof_response

FILES = {"pages.py": b"from units import offset as start\ndef page(n: int): return start(n - 1, 2)\n",
         "units.py": b"def offset(i: int, pad: int): return 32 * i + pad\n"}
CLAIM = "result == 32 * n - 30"
DECLARED = {"units.py:offset": ["i >= 0"]}


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class LinkedTests(unittest.TestCase):
    def check(self, files, rules=DECLARED):
        return linked_call.check(files, "pages.py", "page", CLAIM, ["n >= 1"], rules)

    def test_linked_docstrings(self):
        docs = b'"' * 3 + b"Exact durations." + b'"' * 3
        files = {p: docs + b"\n\n\n" + data.replace(b"\ndef ", b"\n\n\ndef ").replace(b": return", b":\n    " + docs + b"\n    return")
                 for p,data in FILES.items()}
        self.assertIn("checkedLinked", self.check(files)["theorem"])
        candidate = linked_call.proposal(files, "pages.py", "page")
        for extra in (b"; n = 0", b" + run()", b"\n    n = 0"):
            changed = dict(files)
            changed["pages.py"] = files["pages.py"].replace(b"    " + docs, b"    " + docs + extra)
            with patch.object(linked_call, "proposal", return_value=candidate):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.check(changed)

    def test_linked_source(self):
        link = self.check(FILES)
        self.assertEqual(link["helper_requires"], ["i >= 0"])
        self.assertIn("theorem checkedLinked", link["theorem"])
        self.assertNotIn("forwardRoute", link["theorem"])
        self.assertEqual(link["end_to_end"], "not established")
        short = proof_response(dict(status="kernel_checked", source_link_proof=link))
        self.assertNotIn("theorem", short["source_link_proof"])
        with self.assertRaises(ValueError):
            self.check(FILES, {"units.py:offset": ["i > 0"]})
        with self.assertRaises(ValueError):
            self.check(FILES, {})
        with self.assertRaises(ValueError):
            self.check(dict(FILES, **{"pages.py": FILES["pages.py"].replace(b"units", b"wrong")}))

    def test_linked_mistranslation(self):
        candidate = linked_call.proposal(FILES, "pages.py", "page")
        with patch.object(linked_call, "proposal", return_value=candidate):
            for path, old, new in (("pages.py", b"n - 1, 2", b"2, n - 1"),
                                   ("pages.py", b"units", b"wrong"),
                                   ("units.py", b"32", b"31")):
                files = dict(FILES)
                files[path] = files[path].replace(old, new)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.check(files)

    def test_linked_effects_replay(self):
        from ap import linked_return, planner
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            for path, code in FILES.items():
                (root / path).write_bytes(code)
            contracts.refresh(db, "units.py")
            contracts.specify(db, "units.py", "offset", requires=["i >= 0"], ensures=["result == 32 * i + pad"])
            contracts.refresh(db, "pages.py")
            claim = "No side effects"
            contracts.specify(db, "pages.py", "page", requires=["n >= 1"], ensures=[CLAIM])
            # Start with a new obligation before the automatic model check runs.
            data = contracts.load(db, "pages.py")
            contracts.add(data["units"]["page"], "effects", claim, "agent")
            contracts.store(db, data)
            r = contracts.source_proof(db, "pages.py", "page", claim, ["n >= 1"])
            self.assertTrue(r.get("save_args"), r.get("reason"))
            self.assertIn("theorem checkedNamedEffects", r["proof"]["theorem"])
            saved = contracts.save_proof(db, **r["save_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            self.assertEqual(len(saved["proof"]["feasible_input"]), 3)
            linked_return.checked.cache_clear()
            def plan():
                return planner.source_plan(db, "pages.py", "page", claim) or {}
            self.assertEqual(plan()["saved_assurance"]["kernel"], "Lean 4")
            (root / "units.py").write_text("def offset(i: int, pad: int): print(i); return 32 * i + pad")
            self.assertNotIn("saved_assurance", plan())

    def test_linked_effects_unknown(self):
        args = FILES, "pages.py", "page", "units.py", "offset"
        minor, arity, caller, helper = linked_call.effect_words(*args)
        for words in ((caller + [(97, 0)], helper), (caller, helper + [(171, 1)])):
            with patch.object(linked_call, "effect_words", return_value=(minor, arity, *words)):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    linked_call.check(FILES, "pages.py", "page", CLAIM, ["n >= 1"],
                                      DECLARED, normal="No side effects")

    def test_linked_witness(self):
        args = FILES, "pages.py", "page", CLAIM, ["n >= 1"], DECLARED
        checked = linked_call.check(*args, normal="No exceptions for valid inputs", witness=(77, 0, 0))
        self.assertEqual(checked["feasible_input"], [77, 0, 0])
        self.assertIn("inputs (77 : Int)", checked["theorem"])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            linked_call.check(*args, normal="No exceptions for valid inputs", witness=(0, 0, 0))
        for bad in ((True, 0, 0), (1, 1, 0), (1, 0), (2**513, 0, 0)):
            with self.assertRaises(ValueError):
                linked_call.check(*args, normal="No exceptions for valid inputs", witness=bad)
        # A valid witness for n=2 cannot excuse a false universal requirement at n=1.
        with self.assertRaises(ValueError):
            linked_call.check(*args[:-1], {"units.py:offset": ["i > 0"]}, witness=(2, 0, 0))

    def test_linked_normal_replay(self):
        from ap import linked_return, planner
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            for path, code in FILES.items():
                (root / path).write_bytes(code)
            contracts.refresh(db, "units.py")
            contracts.specify(db, "units.py", "offset", requires=["i >= 0"], ensures=["result == 32 * i + pad"])
            contracts.refresh(db, "pages.py")
            claim = "No exceptions for valid inputs"
            contracts.specify(db, "pages.py", "page", requires=["n >= 1"], ensures=[CLAIM], raises=[claim])
            contracts.refresh(db, "pages.py")
            args = db, "pages.py", "page", claim, ["n >= 1"]
            before = contracts.file_for(db, "pages.py").read_bytes()
            r = contracts.source_proof(*args)
            self.assertIn("save_args", r, r.get("reason"))
            self.assertEqual(contracts.file_for(db, "pages.py").read_bytes(), before)
            saved = contracts.save_proof(db, **r["save_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            self.assertEqual(len(saved["proof"]["feasible_input"]), 3)
            linked_return.checked.cache_clear()
            def plan():
                return planner.source_plan(db, "pages.py", "page", claim) or {}
            self.assertEqual(plan()["saved_assurance"]["kernel"], "Lean 4")
            helper = root / "units.py"
            helper.write_bytes(FILES["units.py"].replace(b"32", b"31"))
            self.assertNotIn("saved_assurance", plan())
            helper.write_bytes(FILES["units.py"])
            self.assertIn("saved_assurance", plan())
            contracts.specify(db, "units.py", "offset", requires=["i > 0"])
            self.assertNotIn("saved_assurance", plan())
            self.assertEqual(contracts.source_proof(*args)["status"], "proof_withheld")

    def test_linked_normal_rejects_drift(self):
        from ap import linked_return
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            for path, code in FILES.items():
                (root / path).write_bytes(code)
            contracts.refresh(db, "units.py")
            contracts.specify(db, "units.py", "offset", requires=["i >= 0"])
            contracts.refresh(db, "pages.py")
            contracts.specify(db, "pages.py", "page", requires=["n >= 1"], ensures=[CLAIM],
                              raises=[linked_return.CLAIMS[0]])
            unit = contracts.load(db, "pages.py")["units"]["page"]
            args = (root, "pages.py", FILES["pages.py"], "page", unit, linked_return.CLAIMS[0], ["n >= 1"])
            linked_return.checked.cache_clear()
            original = kernel.check

            def race(*args, **kwargs):
                physical = original(*args, **kwargs)
                (root / "units.py").write_bytes(FILES["units.py"] + b"\n")
                return physical

            with patch.object(kernel, "check", side_effect=race):
                with self.assertRaisesRegex(ValueError, "changed|supported"):
                    linked_return.prove(*args)

    def test_linked_freshness(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            for path, code in FILES.items():
                (root / path).write_bytes(code)
            contracts.refresh(db, "units.py")
            contracts.specify(db, "units.py", "offset", requires=["i >= 0"], ensures=["result == 32 * i + pad"])
            contracts.refresh(db, "pages.py")
            contracts.specify(db, "pages.py", "page", requires=["n >= 1"], ensures=[CLAIM])
            contracts.refresh(db, "pages.py")
            args = db, "pages.py", "page", CLAIM, ["n >= 1"]
            r = contracts.source_proof(*args)
            self.assertEqual(r.get("source_link"), "kernel_checked", r.get("reason"))
            self.assertEqual(r["source_link_proof"]["files"], r["source_files"])
            original = linked_call.check

            def race(*args):
                link = original(*args)
                (root / "units.py").write_bytes(FILES["units.py"].replace(b"32", b"31"))
                return link

            with patch.object(linked_call, "check", side_effect=race):
                result = contracts.source_proof(*args)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertNotIn("source_link_proof", result)

    def test_forward_source_chain(self):
        files = {**FILES, "orders.py": b"from pages import page as lookup\ndef order(n: int): return lookup(n)\n",
                 "quotes.py": b"from orders import order\ndef quote(n: int): return order(n)\n"}
        declared = {**DECLARED, "pages.py:page": ["n >= 1"], "orders.py:order": ["n >= 0"]}
        proof = linked_call.check(files, "quotes.py", "quote", CLAIM, ["n >= 1"], declared)
        self.assertEqual(proof["format"], "anyproof-lean-forward-route-v1")
        self.assertEqual([row["target"] for row in proof["forwarding"]], ["orders.py:order", "pages.py:page"])
        self.assertIn("theorem checkedRoute", proof["theorem"])
        self.assertEqual(set(proof["files"]), set(files))
        self.assertEqual(proof["end_to_end"], "not established")
        with self.assertRaisesRegex(ValueError, "forwarding requirement"):
            linked_call.check(files, "quotes.py", "quote", CLAIM, ["n >= 1"],
                              {**declared, "orders.py:order": ["n > 1"]})

    def test_forward_translation_drift(self):
        files = {**FILES, "orders.py": b"from pages import page as lookup\ndef order(n: int): return lookup(n)\n"}
        declared = {**DECLARED, "pages.py:page": ["n >= 1"]}
        proposal = linked_call.forwarding(files, "orders.py", "order", declared)
        with patch.object(linked_call, "forwarding", return_value=proposal):
            for old, new in [(b"lookup(n)", b"lookup(n+1)"), (b"from pages", b"from other")]:
                changed = {**files, "orders.py": files["orders.py"].replace(old, new)}
                with self.subTest(new=new), self.assertRaisesRegex(ValueError, "Lean rejected"):
                    linked_call.check(changed, "orders.py", "order", CLAIM, ["n >= 1"], declared)
            with self.assertRaisesRegex(ValueError, "requirements changed"):
                linked_call.check(files, "orders.py", "order", CLAIM, ["n >= 1"],
                                  {**declared, "pages.py:page": ["n > 1"]})
            with self.assertRaisesRegex(ValueError, "Incomplete forwarding chain"):
                linked_call.check({**files, "extra.py": b"pass"}, "orders.py", "order", CLAIM, ["n >= 1"], declared)

    def test_forward_stored_contract(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            files = {**FILES, "orders.py": b"from pages import page as lookup\ndef order(n: int): return lookup(n)\n"}
            for name, raw in files.items():
                (root / name).write_bytes(raw)
                contracts.refresh(db, name)
            contracts.specify(db, "units.py", "offset", requires=["i >= 0"])
            contracts.specify(db, "pages.py", "page", requires=["n >= 1"])
            rules = ["1 <= n <= 50"]
            contracts.specify(db, "orders.py", "order", requires=rules, ensures=[CLAIM])
            contracts.refresh(db, "orders.py")
            result = contracts.source_proof(db, "orders.py", "order", CLAIM, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["source_link"], "kernel_checked")
            self.assertEqual(result["source_link_proof"]["files"], result["source_files"])
            self.assertEqual(result["end_to_end"], "not established")
