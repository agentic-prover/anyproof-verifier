import ast
import copy
import json
from pathlib import Path
import subprocess
from unittest.mock import patch
import z3
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, daily, planner, examples, finite_certificate
from ap.core import Project
from ap.frontends import adapters


class ComposedExamples(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.db = Project(self.root, adapters())
        self.helper = self.root/"units.py"
        self.helper.write_text('''def offset(index: int):
    """
    >>> offset(0)
    0
    >>> offset(1)
    32
    >>> offset(3)
    96
    """
    return 32 * index
''')
        contracts.refresh(self.db, self.helper)
        self.caller = self.root/"pages.py"
        self.caller.write_text("from units import offset as start\ndef page(n: int): return start(n - 1)\n")
        self.tests = self.root/"test_pages.py"
        self.tests.write_text("from pages import page\ndef test_values():\n"
                              "    assert page(1) == 0\n    assert page(2) == 32\n    assert page(5) == 128\n")

    def unit(self):
        return contracts.refresh(self.db, self.caller)[0]["units"]["page"]

    def relative_fixture(self, parent=False):
        folder = self.root / "pkg"
        (folder / "sub").mkdir(parents=True)
        # The root-level units.py is deliberately present as a competing name.
        self.helper = folder / "units.py"
        self.helper.write_text("def offset(n: int): return n * 16\n")
        contracts.refresh(self.db, self.helper)
        contracts.specify(self.db, self.helper, "offset", ensures=["result == n * 16"])
        self.caller = (folder / "sub" if parent else folder) / "pages.py"
        dots = ".." if parent else "."
        self.caller.write_text(f"from {dots}units import offset as start\ndef page(n: int): return start(n-1)\n")
        self.tests = self.caller.with_name("test_pages.py")
        self.tests.write_text("from .pages import page as lookup\ndef test_page():\n"
                              "    assert lookup(1) == 0\n    assert lookup(2) == 16\n    assert lookup(5) == 64\n")
        return self.unit()

    def test_relative_package(self):
        from ap import kernel
        unit = self.relative_fixture()
        rule, = unit["clauses"]
        self.assertEqual(rule["text"], "result == n * 16 - 16")
        self.assertEqual(unit["uses"][0]["path"], "pkg/units.py")
        r = contracts.source_proof(self.db, self.caller, "page", rule["text"], [])
        if kernel.LEAN.is_file():
            self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
            self.assertEqual(r["import_bindings"], {"start": "pkg/units.py:offset"})
            self.assertEqual(r["end_to_end"], "not established")

    def test_relative_parent(self):
        from ap import kernel
        unit = self.relative_fixture(True)
        cert = unit["clauses"][0]["evidence"]["certificate"]
        self.assertEqual(set(cert["files"]), {"pkg/sub/pages.py", "pkg/units.py"})
        finite_certificate.verify(self.root, "pkg/sub/pages.py", "page", [], cert["claim"], cert)
        r = contracts.certify_file(self.db, self.caller)
        if kernel.LEAN.is_file():
            self.assertEqual(r["status"], "all_claims_checked", r)

    def test_relative_examples(self):
        self.relative_fixture()
        self.assertIn("pkg/pages.py", examples.affected(self.db, {"pkg/test_pages.py"}))
        test = contracts.refresh(self.db, self.tests)[0]
        report = examples.assertion_reports(self.db, test)["test_page"]
        self.assertEqual(report["matched"], 3)
        self.tests.write_text(self.tests.read_text().replace("== 64", "== 63"))
        r = contracts.certify_file(self.db, self.caller)
        self.assertIn("Example inputs changed", r["reason"])
        self.assertIn("returns 64", self.unit()["example_conflict"])

    def test_layout_snapshot(self):
        use = dict(path="units.py", state="checked")
        def fixture():
            return {"units": {k: dict(uses=[dict(use)], clauses=[]) for k in ("first", "second")}}
        with patch.object(finite_certificate, "check_module_path", wraps=finite_certificate.check_module_path) as check:
            contracts.replay_saved(self.db, "pages.py", fixture())
            check.assert_called_once()
            package = self.root / "units"
            package.mkdir()
            (package / "__init__.py").touch()
            changed = fixture()
            contracts.replay_saved(self.db, "pages.py", changed)
            self.assertEqual(check.call_count, 2)
            for u in changed["units"].values():
                self.assertIn("Ambiguous import", u["translation_issue"])
                self.assertEqual(u["uses"][0]["state"], "stale")

    def test_import_shadow(self):
        from ap import kernel
        rule, = self.unit()["clauses"]
        saved = contracts.file_for(self.db, "pages.py")
        before = saved.read_bytes()
        package = self.root / "units"
        package.mkdir()
        (package / "__init__.py").write_text("raise RuntimeError('must not import')\n")
        with patch.object(kernel, "check") as check:
            r = contracts.source_proof(self.db, self.caller, "page", rule["text"], [])
            self.assertEqual(r["status"], "proof_withheld")
            self.assertIn("units/__init__.py", r["reason"])
            check.assert_not_called()
        self.assertEqual(saved.read_bytes(), before)
        with self.assertRaisesRegex(ValueError, "Ambiguous import"):
            finite_certificate.verify(self.root, "pages.py", "page", [], rule["text"],
                                      rule["evidence"]["certificate"])
        self.assertEqual(contracts.state(self.unit()), "review")
        (package / "__init__.py").unlink()
        self.assertEqual(contracts.state(self.unit()), "checked")

    def test_import_layout(self):
        from importlib.machinery import EXTENSION_SUFFIXES
        self.relative_fixture(True)
        for name in ["pkg.py", "pkg/units/__init__.pyc", "pkg/units" + EXTENSION_SUFFIXES[0]]:
            target = self.root / name
            target.parent.mkdir(exist_ok=True)
            target.touch()
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Ambiguous import"):
                finite_certificate.read_sources(self.root, ["pkg/sub/pages.py", "pkg/units.py"])
            target.unlink()

    def test_relative_level(self):
        from ap import composition, kernel
        for entry, dots in [("pages.py", "."), ("pkg/pages.py", ".."), ("pkg/sub/pages.py", "...")]:
            raw = f"from {dots}units import offset\n".encode()
            node = ast.parse(raw).body[0]
            self.assertIsNone(composition.module_path(entry, node))
            with self.assertRaises(ValueError):
                kernel.import_bindings(ast.parse(raw), entry)
            with self.assertRaises(ValueError):
                finite_certificate.resolve_import(entry, node)

    def test_relative_compiled_level(self):
        from ap import affine_certificate, kernel
        self.relative_fixture(True)
        original = affine_certificate.checked_compilation
        def redirected(raw, label):
            tree, code = original(raw, label)
            if label == "<caller>":
                code = code.replace(co_consts=tuple(1 if x == 2 else x for x in code.co_consts))
            return tree, code
        sources = dict(finite_certificate.read_sources(self.root, ["pkg/sub/pages.py", "pkg/units.py"]))
        with patch.object(affine_certificate, "checked_compilation", redirected), self.assertRaisesRegex(
                ValueError, "compiled import"):
            kernel.link_modules(sources["pkg/sub/pages.py"], "pkg/sub/pages.py", sources)

    def test_imported_helper(self):
        from ap import kernel
        rule, = self.unit()["clauses"]
        with patch.object(z3, "Solver", side_effect=AssertionError("solver during certification")):
            result = contracts.source_proof(self.db, self.caller, "page", rule["text"], [])
        if not kernel.LEAN.is_file():
            self.assertEqual(result["status"], "proof_withheld")
            return
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["import_bindings"], {"start": "units.py:offset"})
        self.assertEqual(result["source_files"], rule["evidence"]["certificate"]["files"])
        self.assertIn("theorem physicalReturn", result["proof"]["theorem"])
        self.assertIn("no runtime import effects", result["proof"]["trusted_boundary"])
        self.assertEqual(result["end_to_end"], "not established")

    def test_imported_guard(self):
        from ap import kernel
        contracts.specify(self.db, self.helper, "offset", requires=["0 <= index < 128"])
        self.unit()
        rules = ["1 <= n <= 128"]
        contracts.specify(self.db, self.caller, "page", requires=rules)
        rule, = [c for c in self.unit()["clauses"] if c["kind"] == "ensures"]
        result = contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)
        if kernel.LEAN.is_file():
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["source_cases"], 128)
            self.assertEqual(result["calls"]["units.py:offset"]["requires"], ["0 <= index < 128"])
            self.assertEqual(result["proof"]["helper_guard_proofs"], [
                dict(helper="units.py:offset", parameters=["index"], position=0,
                     requirement="0 <= index < 128", theorem="guardAgreement0")])
        contracts.specify(self.db, self.helper, "offset", requires=["index > 0"])
        with patch.object(kernel, "check") as check:
            r = contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)
            self.assertEqual(r["status"], "proof_withheld")
            check.assert_not_called()

    def test_imported_unbounded(self):
        from ap import kernel
        self.tests.unlink()
        self.helper.write_text("def offset(index: int): return index - 4\n")
        contracts.refresh(self.db, self.helper)
        contracts.specify(self.db, self.helper, "offset", requires=["index > 4"])
        self.caller.write_text('from units import offset as start\ndef page(n: int):\n    """\n'
                               + ''.join(f"    >>> page({n})\n    {max(0,n-4)}\n" for n in (0,2,4,5,9,64))
                               + '    """\n    return start(n) if n > 4 else 0\n')
        self.unit()
        rules = ["n >= 0"]
        contracts.specify(self.db, self.caller, "page", requires=rules)
        rule, = [c for c in self.unit()["clauses"] if c["kind"] == "ensures"]
        self.assertIn("kernel_request", rule["evidence"])
        self.assertNotIn("certificate", rule["evidence"])
        r = contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)
        if kernel.LEAN.is_file():
            self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
            self.assertEqual(r["helper_requirements"], {"units.py:offset": ["index > 4"]})
            self.assertNotIn("source_cases", r)
        self.helper.write_text(self.helper.read_text().replace(" - 4", " - 5"))
        self.assertEqual(contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)["status"],
                         "proof_withheld")

    def test_invalid_imports(self):
        from ap import kernel
        good = self.caller.read_bytes()
        for raw, dependency in [
            (good.replace(b"units", b"other"), self.helper.read_bytes()),
            (good.replace(b"from units", b"from .units"), self.helper.read_bytes()),
            (good.replace(b"offset as start", b"*"), self.helper.read_bytes()),
            (good + b"def start(n: int): return 0\n", self.helper.read_bytes()),
            (good, b"def offset(i: int): return nested(i)\n"),
            (good, b"def offset(i: int): return i\noffset = other\n"),
            (good, b"setup()\ndef offset(i: int): return i\n")]:
            with self.subTest(raw=raw, dependency=dependency), self.assertRaises(ValueError):
                kernel.link_modules(raw, "pages.py", {"pages.py": raw, "units.py": dependency})

    def test_import_opcode(self):
        from ap import affine_certificate, kernel
        original = affine_certificate.checked_compilation
        def redirected(raw, label):
            tree, code = original(raw, label)
            if label == "<caller>":
                code = code.replace(co_names=tuple("wrong" if n == "offset" else n for n in code.co_names))
            return tree, code
        raw = self.caller.read_bytes()
        with patch.object(affine_certificate, "checked_compilation", redirected), self.assertRaisesRegex(
                ValueError, "compiled import"):
            kernel.link_modules(raw, "pages.py", {"pages.py": raw, "units.py": self.helper.read_bytes()})

    def test_import_definition(self):
        from ap import affine_certificate, kernel
        original = affine_certificate.checked_compilation
        def redirected(raw, label):
            tree, code = original(raw, label)
            if label == "<imported helper>":
                code = code.replace(co_names=tuple("wrong" if n == "offset" else n for n in code.co_names))
            return tree, code
        raw = self.caller.read_bytes()
        with patch.object(affine_certificate, "checked_compilation", redirected), self.assertRaisesRegex(
                ValueError, "different name"):
            kernel.link_modules(raw, "pages.py", {"pages.py": raw, "units.py": self.helper.read_bytes()})

    def test_imported_bad_guard(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        rule, = self.unit()["clauses"]
        artifact = copy.deepcopy(rule["evidence"]["certificate"])
        # The equality still holds but the direct call now fails its input guard at n=0.
        artifact["calls"]["units.py:offset"]["requires"] = ["index >= 0"]
        raw = self.caller.read_bytes()
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check(raw, "page", rule["text"], [], artifact,
                         sources={"pages.py": raw, "units.py": self.helper.read_bytes()})

    def test_import_contract_drift(self):
        from ap import kernel
        rule, = self.unit()["clauses"]
        def changed(*args, **kwargs):
            contracts.specify(self.db, self.helper, "offset", requires=["index >= 0"])
            return {"trusted_boundary": "test"}
        with patch.object(kernel, "check", changed):
            r = contracts.source_proof(self.db, self.caller, "page", rule["text"], [])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertIn("changed during", r["reason"])
        self.assertNotIn("proof", r)

    def test_import_drift(self):
        from ap import kernel
        rule, = self.unit()["clauses"]
        def changed(*args, **kwargs):
            self.helper.write_text(self.helper.read_text().replace("32 * index", "33 * index"))
            return {"trusted_boundary": "test"}
        with patch.object(kernel, "check", changed):
            r = contracts.source_proof(self.db, self.caller, "page", rule["text"], [])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertIn("changed during", r["reason"])
        self.assertNotIn("proof", r)

    def test_local_first_pass(self):
        self.tests.unlink()
        for size in (64, 32):
            self.caller.write_text(f"def start(n: int): return {size} * n\n"
                                   'def page(n: int):\n    """\n'
                                   f"    >>> page(0)\n    {size}\n    >>> page(1)\n    {2*size}\n"
                                   f'    >>> page(4)\n    {5*size}\n    """\n    return start(n) + {size}\n')
            saved = contracts.file_for(self.db, "pages.py")
            before = saved.read_bytes() if saved.exists() else None
            contracts.refresh(self.db, self.caller, write=False)
            self.assertEqual(saved.read_bytes() if saved.exists() else None, before)
            unit = self.unit()
            evidence = next(c["evidence"] for c in unit["clauses"]
                            if c["text"] == f"result == n * {size} + {size}")
            self.assertEqual(evidence["fingerprint"], unit["fingerprint"])
            self.assertEqual(evidence["certificate"]["format"], finite_certificate.LINEAR_FORMAT)
            self.assertEqual(evidence["certificate"]["calls"]["pages.py:start"]["requires"], [])

    def test_local_calls(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def diff(a: int, b: int): return a - b\n"
                               "def offset(i: int): return 32*i\n"
                               "def page(n: int):\n    previous = diff(n, 1)\n    return offset(previous)\n")
        claim = "result == 32 * n - 32"
        self.unit()
        contracts.specify(self.db, self.caller, "page", ensures=[claim])
        cert = self.unit()["clauses"][-1]["evidence"]["certificate"]
        result = contracts.source_proof(self.db, self.caller, "page", claim, [])
        if not kernel.LEAN.is_file():
            self.assertEqual(result["status"], "proof_withheld")
            return
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        original = kernel.lift

        def swapped(code, *args, **kwargs):
            body = original(code, *args, **kwargs)
            if code.co_name == "diff":
                return body.replace("a0_0", "tmp").replace("a0_1", "a0_0").replace("tmp", "a0_1")
            return body

        with patch.object(kernel, "lift", swapped), self.assertRaisesRegex(ValueError, "operand bindings"):
            kernel.check(self.caller.read_bytes(), "page", claim, [], cert)

    def test_operand_binding(self):
        from ap import kernel
        args = (b"def difference(a: int, b: int): return a - b\n", "difference", "result == b - a", [], {})
        alternate = kernel.statement(args[0].replace(b"a - b", b"b - a"), *args[1:])
        # Restore the real bytecode but swap the argument table. The alternate
        # formula and stack model still agree with each other.
        forged = alternate.replace("(124,1),(124,0)", "(124,0),(124,1)").replace(
            "[some (x0 : Int),some (x1 : Int)]", "[some (x1 : Int),some (x0 : Int)]")
        self.assertIn("(124,0),(124,1)", forged)
        with patch.object(kernel, "statement", return_value=forged), patch.object(kernel.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "operand bindings"):
                kernel.check(*args)
            run.assert_not_called()
        good = kernel.statement(*args)
        kernel.check_streams(*args, good)
        wrong = good.replace("[some (r : Int),some (x1 : Int),some (x0 : Int)]",
                             "[some (r : Int),some (x0 : Int),some (x1 : Int)]")
        self.assertNotEqual(wrong, good)
        with self.assertRaisesRegex(ValueError, "operand bindings"):
            kernel.check_streams(*args, wrong)

        # The same substitution can move to the outer declaration while
        # leaving every table, name and instruction slot in the body intact.
        source = next(line for line in good.splitlines() if line.startswith("def sourceProgram "))
        other = next(line for line in alternate.splitlines() if line.startswith("def sourceProgram "))
        forged = alternate.replace(other, source.replace("(x0 x1 : Int)", "(x1 x0 : Int)"))
        with self.assertRaisesRegex(ValueError, "Program parameters"):
            kernel.check_streams(*args, forged)
        for original in ("sourceProgram x0 x1", "claimProgram x0 x1 r"):
            prefix, conclusion = good.split("theorem verifiedReturn ")
            forged = prefix + "theorem verifiedReturn " + conclusion.replace(original, original.replace("x0 x1", "x1 x0"))
            with self.assertRaisesRegex(ValueError, "Final theorem"):
                kernel.check_streams(*args, forged)

    def test_helper_binding(self):
        from ap import kernel
        raw = (b"def left(i: int): return i + 1\ndef right(i: int): return i + 2\n"
               b"def page(n: int): return left(n) - right(n)\n")
        cert = dict(entry="pages.py", files={"pages.py": ""}, format=finite_certificate.LINEAR_FORMAT,
                    calls={"pages.py:" + n: dict(requires=[]) for n in ("left", "right")})
        args = (raw, "page", "result == -1", [], cert)
        good = kernel.statement(*args)
        kernel.check_streams(*args, good)
        for old, new in (("let h0_0 :=", "let h0_1 :="), ("some (.one h0_0)", "some (.one h0_1)"),
                         ("fun (a0_0 : Int)", "fun (a0_1 : Int)")):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "fresh compilation"):
                kernel.check_streams(*args, good.replace(old, new))

    def test_stream_binding(self):
        from ap import kernel
        if sys.version_info[:2] not in ((3, 11), (3, 12)):
            self.skipTest("Requires supported bytecode")
        args = (b"def page(n: int): return n if n > 8 else n\n", "page", "result == n", [], {})
        theorem = kernel.statement(*args)
        kernel.check_streams(*args, theorem)
        # Both versions prove the same output. A consistent substitution of
        # bytecode and translation must still fail before Lean is launched.
        other = kernel.statement(args[0].replace(b"> 8", b">= 8"), *args[1:])
        constant = kernel.statement(args[0].replace(b"> 8", b"> 9"), *args[1:])
        for altered in (other, constant, theorem + "checkedProgram "):
            with patch.object(kernel, "statement", return_value=altered), patch.object(kernel.subprocess, "run") as run:
                with self.assertRaisesRegex(ValueError, "fresh compilation"):
                    kernel.check(*args)
                run.assert_not_called()

    def test_guard_feasibility(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def page(n: int): return n - 8\n")
        claim, rules = "result == n - 8", ["n > 8"]
        self.unit()
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        cert = self.unit()["clauses"][-1]["evidence"]["certificate"]
        self.assertNotIn("feasible_input", cert)
        raw = self.caller.read_bytes()
        with self.assertRaisesRegex(ValueError, "Missing feasibility"):
            kernel.statement(raw, "page", claim, rules + ["n <= 8"], cert)
        with self.assertRaisesRegex(ValueError, "Missing feasibility"):
            kernel.statement(raw, "page", claim, rules, dict(cert, feasible_input=None))
        if kernel.LEAN.is_file():
            result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            with patch.object(kernel, "domain_candidate", return_value=[8]):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check(raw, "page", claim, rules, cert)

    def test_conditional_feasibility(self):
        from ap import affine_certificate, kernel
        self.tests.unlink()
        self.caller.write_text("def page(capacity: int, used: int):\n"
                               "    remaining = capacity - used\n"
                               "    return remaining if remaining > 0 else 0\n")
        claim = "result == (capacity - used if capacity > used else 0)"
        rules = ["capacity >= 0", "used >= 0"]
        self.unit()
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        cert = self.unit()["clauses"][-1]["evidence"]["certificate"]
        self.assertEqual(cert["format"], affine_certificate.BRANCH)
        self.assertNotIn("feasible_input", cert)
        raw = self.caller.read_bytes()
        with self.assertRaisesRegex(ValueError, "Missing feasibility"):
            kernel.statement(raw, "page", claim, rules + ["capacity < 0"], cert)
        with self.assertRaisesRegex(ValueError, "Missing feasibility"):
            kernel.statement(raw, "page", claim, rules, dict(cert, feasible_input=None))
        if kernel.LEAN.is_file():
            result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn("theorem physicalDomain", result["proof"]["theorem"])

    def test_instruction_semantics(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        raw = b"def page(n: int): return n - 8\n"
        args = (raw, "page", "result == n - 8", [],
                dict(entry="f.py", files={"f.py": ""}, format=finite_certificate.LINEAR_FORMAT, calls={}))
        original = Path.read_text

        def reversed_operands(path, *a, **kw):
            code = original(path, *a, **kw)
            if path.name == "Stack.lean":
                self.assertEqual(code.count("cont ((a - b) :: xs)"), 1)
                return code.replace("cont ((a - b) :: xs)", "cont ((b - a) :: xs)")
            return code

        # Keep both previous proof paths intact. Only the direct machine differs.
        with patch.object(Path, "read_text", reversed_operands):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(*args)

    def test_guard_binding(self):
        from ap import kernel
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        raw = b"def identity(i: int): return i\ndef caller(n: int): return identity(n)\n"
        cert = dict(entry="f.py", files={"f.py": ""}, format=finite_certificate.LINEAR_FORMAT,
                    calls={"f.py:identity": dict(requires=["i > 0"])})
        args = (raw, "caller", "result == n", [], cert)
        original = kernel.helper_guard

        def weakened(*params):
            # Keep the predicate bytecode intact and force the branch to succeed.
            return original(*params).replace("(if run ", "(if True ∨ run ")

        with patch.object(kernel, "helper_guard", weakened):
            lifted = kernel.statement(*args)
            self.assertIn("True ∨ run", lifted)
            direct = kernel.check_streams(*args, lifted)
            self.assertNotIn("True ∨ run", direct)
            self.assertIn("theorem decodedReturn", direct)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(*args)

    def test_guard_structure(self):
        from ap import kernel
        raw = (b"def offset(i: int): return i - 1\n"
               b"def page(n: int): return offset(n) if n > 0 else 0\n")
        cert = dict(entry="f.py", files={"f.py": ""}, format=finite_certificate.CALL_FORMAT,
                    calls={"f.py:offset": dict(count=4, requires=["i > 0", "i <= 4"])})
        args = (raw, "page", "result == (n - 1 if n > 0 else 0)", ["0 <= n <= 4"], cert)
        direct = kernel.check_streams(*args, kernel.statement(*args))
        self.assertEqual(direct.count("if run "), 2)
        self.assertNotIn("checkedProgram", direct)
        self.assertIn("theorem decodedDomain", direct)
        self.assertIn("theorem physicalDomain", direct)
        self.assertIn("theorem physicalReturn", direct)
        for name in ("Source", "Input0", "Claim"):
            self.assertIn("theorem agree" + name, direct)
            body = direct.split("def physical" + name, 1)[1].splitlines()[0]
            self.assertIn("executeWords", body)
            self.assertNotIn("decodeAt", body)
            self.assertNotIn("run ", body)
        self.assertIn("run (decodedClaim x0 r)", direct)
        if kernel.LEAN.is_file():
            proof = kernel.check(*args)
            self.assertTrue(proof["theorem"].endswith(direct))

    def test_local_guard(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int):\n    index = n-1\n    return offset(index)\n")
        claim, rules = "result == 32 * n - 32", ["1 <= n <= 100"]
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["0 <= i < 100"], ensures=["result == 32*i"])
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        cert = copy.deepcopy(self.unit()["clauses"][-1]["evidence"]["certificate"])
        result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
        if kernel.LEAN.is_file():
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            cert["calls"]["pages.py:offset"]["requires"] = ["0 < i < 100"]
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(self.caller.read_bytes(), "page", claim, rules, cert)
        contracts.specify(self.db, self.caller, "offset", requires=["0 < i < 100"], ensures=["result == 32*i"])
        self.unit()
        rejected = contracts.source_proof(self.db, self.caller, "page", claim, rules)
        self.assertEqual(rejected["status"], "proof_withheld")
        self.assertIn("page(n=1) calls offset(i=0)", rejected["reason"])
        self.assertIn("0 < i < 100", rejected["reason"])

    def test_call_slot(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def left(i: int): return i + 1\n"
                               "def right(i: int): return i + 1\n"
                               "def page(n: int): return left(n) + right(n)\n")
        claim = "result == 2*n + 2"
        self.unit()
        contracts.specify(self.db, self.caller, "page", ensures=[claim])
        cert = self.unit()["clauses"][-1]["evidence"]["certificate"]
        args = (self.caller.read_bytes(), "page", claim, [], cert)
        if not kernel.LEAN.is_file():
            self.skipTest("Requires the private Lean toolchain")
        proof = kernel.check(*args)
        self.assertIn("callCorrect", proof["theorem"])
        original = kernel.lift

        def redirected(code, *args, **kwargs):
            body = original(code, *args, **kwargs)
            if code.co_name == "page":
                self.assertIn(".callOne 1 h0_1", body)
                return body.replace(".callOne 1 h0_1", ".callOne 0 h0_0")
            return body

        with patch.object(kernel, "lift", redirected), self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check(*args)

    def test_nested_slots(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def shift(i: int): return i-1\n"
                               "def combine(a: int, b: int, c: int): return a-2*b+3*c\n"
                               "def page(n: int): return combine(n, shift(n), 2)\n")
        claim = "result == 8 - n"
        self.unit()
        contracts.specify(self.db, self.caller, "page", ensures=[claim])
        self.unit()
        result = contracts.source_proof(self.db, self.caller, "page", claim, [])
        if kernel.LEAN.is_file():
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn(".callThree 0 h0_0", result["proof"]["theorem"])
        else:
            self.assertEqual(result["status"], "proof_withheld")

    def test_distant_regression(self):
        self.tests.unlink()
        original = ("def spare(i: int): return i - 4\n"
                    'def page(n: int):\n    """\n'
                    + ''.join(f"    >>> page({n})\n    {max(0,n-4)}\n" for n in (0,2,4,5,9,64))
                    + '    """\n    return spare(n) if n > 4 else 0\n')
        self.caller.write_text(original)
        self.unit()
        contracts.specify(self.db, self.caller, "spare", requires=["i > 4"])
        contracts.specify(self.db, self.caller, "page", requires=["n >= 0"])
        rule, = [c for c in self.unit()["clauses"] if c["kind"] == "ensures"]
        self.assertIn("kernel_request", rule["evidence"])
        self.caller.write_text(original.replace("    return spare(n)",
                               "    if n == 1000000000000: return -1\n    return spare(n)"))
        unit = self.unit()
        self.assertFalse(unit.get("example_conflict"))
        current, = [c for c in unit["clauses"] if c["kind"] == "ensures"]
        self.assertEqual(current["id"], rule["id"])
        self.assertEqual(current["evidence"]["status"], "refuted")
        self.assertEqual(current["evidence"]["witness"]["inputs"], [1000000000000])
        r = contracts.source_proof(self.db, self.caller, "page", rule["text"], ["n >= 0"])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertIn("inferred rule", r["reason"])
        self.assertIn("returned -1, expected 999999999996", r["reason"])
        self.caller.write_text(original)
        self.assertIn("kernel_request", next(c for c in self.unit()["clauses"] if c["kind"] == "ensures")["evidence"])

    def test_unbounded_guards(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def spare(limit: int, used: int): return limit - used\n"
                               'def page(limit: int, used: int):\n    """\n'
                               + ''.join(f"    >>> page({a}, {b})\n    {max(a-b,0)}\n"
                                         for a,b in [(0,0),(1,1),(0,1),(0,2),(2,7),(2,1),(3,1),(7,0)])
                               + '    """\n    return spare(limit, used) if limit > used else 0\n')
        self.unit()
        rules = ["limit >= 0", "used >= 0"]
        guards = ["used >= 0", "limit > used"]
        contracts.specify(self.db, self.caller, "spare", requires=guards)
        contracts.specify(self.db, self.caller, "page", requires=rules)
        unit = self.unit()
        rule, = [c for c in unit["clauses"] if c["kind"] == "ensures"]
        self.assertEqual(rule["text"], "result == (0 if limit <= used else limit - used)")
        self.assertNotIn("certificate", rule["evidence"])
        self.assertEqual(contracts.assurance(rule["evidence"], rule["evidence"]["module_digest"],
                                             "page", rule["text"])["certificate"], "none")
        with patch.object(z3, "Solver", side_effect=AssertionError("solver during replay")):
            result = contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)
        if kernel.LEAN.is_file():
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertNotIn("source_cases", result)
            self.assertNotIn("calls", result)
            self.assertTrue(result["review_intent"])
            self.assertEqual(result["helper_requirements"], {"pages.py:spare": guards})
            self.assertIn("theorem decodedReturn", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")
        else:
            self.assertEqual(result["status"], "proof_withheld")

    def test_unbounded_rejections(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return i - 1\n"
                               "def page(n: int): return offset(n) if n > 0 else 0\n")
        self.unit()
        rules, claim = ["n >= 0"], "result == (n - 1 if n > 0 else 0)"
        contracts.specify(self.db, self.caller, "offset", requires=["i > 0"])
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        self.unit()
        p = contracts.file_for(self.db, "pages.py")
        saved = json.loads(p.read_text())
        for change in ("request", "declaration", "removed", "missing"):
            altered = copy.deepcopy(saved)
            units = altered["units"]
            record = units["page"]["clauses"][-1]["evidence"]
            if change == "request":
                record["kernel_request"]["calls"]["pages.py:offset"]["requires"] = []
            elif change == "declaration":
                units["offset"]["clauses"][0]["text"] = "i > 1"
            elif change == "removed":
                del units["offset"]
            else:
                del record["kernel_request"]
            p.write_text(json.dumps(altered))
            with self.subTest(change=change), patch.object(kernel, "check") as check:
                r = contracts.source_proof(self.db, self.caller, "page", claim, rules)
                self.assertEqual(r["status"], "proof_withheld")
                check.assert_not_called()
        p.write_text(json.dumps(saved))
        with patch.object(kernel, "LEAN", self.root/"missing-lean"):
            result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertIn("unavailable", result["reason"])

    def test_unbounded_nested(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def delta(i: int): return i - 1\n"
                               "def offset(i: int): return delta(i) * 4\n"
                               "def page(n: int):\n    if n > 0: return offset(n)\n    return 0\n")
        self.unit()
        claim = "result == (4 * n - 4 if n > 0 else 0)"
        contracts.specify(self.db, self.caller, "delta", requires=["i >= 1"])
        contracts.specify(self.db, self.caller, "offset", requires=["i > 0"])
        contracts.specify(self.db, self.caller, "page", ensures=[claim])
        self.unit()
        r = contracts.source_proof(self.db, self.caller, "page", claim, [])
        if kernel.LEAN.is_file():
            self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
            self.assertEqual(set(r["helper_requirements"]), {"pages.py:offset", "pages.py:delta"})
        else:
            self.assertEqual(r["status"], "proof_withheld")

    def test_mixed_inference(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def remaining(i: int): return i - 4\n"
                               'def page(n: int):\n    """\n'
                               + ''.join(f"    >>> page({n})\n    {max(0,n-4)}\n" for n in (0,2,4,5,9,64))
                               + '    """\n    spare = remaining(n)\n    return spare if spare > 0 else 0\n')
        self.assertFalse(self.unit()["clauses"])
        rules = ["0 <= n <= 64"]
        contracts.specify(self.db, self.caller, "page", requires=rules)
        unit = self.unit()
        rule, = [c for c in unit["clauses"] if c["kind"] == "ensures"]
        self.assertEqual(rule["text"], "result == (0 if n <= 4 else n - 4)")
        certificate = rule["evidence"]["certificate"]
        self.assertEqual(certificate["cases"], 65)
        self.assertEqual(certificate["calls"]["pages.py:remaining"]["count"], 65)
        result = contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)
        self.assertEqual(result["status"], "kernel_checked" if kernel.LEAN.is_file() else "proof_withheld",
                         result.get("reason"))
        self.caller.write_text(self.caller.read_text().replace("i - 4", "i - 5"))
        self.assertEqual(contracts.source_proof(self.db, self.caller, "page", rule["text"], rules)["status"],
                         "proof_withheld")
        self.assertTrue(self.unit().get("example_conflict"))

    def test_conditional_calls(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int): return offset(n-1) if n > 0 else 0\n")
        rules = ["0 <= n <= 10"]
        claim = "result == (32*n - 32 if n > 0 else 0)"
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["0 <= i < 10"])
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        unit = self.unit()
        self.assertEqual(unit["boundaries"][0]["status"], "proved")
        cert = copy.deepcopy(unit["clauses"][-1]["evidence"]["certificate"])
        self.assertEqual(cert["cases"], 11)
        self.assertEqual(cert["calls"]["pages.py:offset"]["count"], 10)
        result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
        self.assertEqual(result["status"], "kernel_checked" if kernel.LEAN.is_file() else "proof_withheld",
                         result.get("reason"))
        cert["calls"]["pages.py:offset"]["count"] = 0
        with self.assertRaises(ValueError):
            finite_certificate.verify(self.root, "pages.py", "page", rules, claim, cert)
        if kernel.LEAN.is_file():
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(self.caller.read_bytes(), "page", claim, rules, cert)

    def test_conditional_failure(self):
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int): return offset(n-1) if n >= 0 else 0\n")
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["0 <= i < 10"])
        contracts.specify(self.db, self.caller, "page", requires=["0 <= n <= 10"])
        row, = self.unit()["boundaries"]
        self.assertEqual(row["status"], "refuted")
        self.assertIn("page(n=0) calls offset(i=-1)", row["note"])

    def test_branch_scopes(self):
        self.tests.unlink()
        self.caller.write_text("def positive(i: int): return i\n"
                               "def negative(i: int): return -i\n"
                               "def page(n: int): return positive(n) if n > 0 else negative(n)\n")
        self.unit()
        contracts.specify(self.db, self.caller, "positive", requires=["i > 0"])
        contracts.specify(self.db, self.caller, "negative", requires=["i < 0"])
        contracts.specify(self.db, self.caller, "page", requires=["-2 <= n <= 2"],
                          ensures=["result == (n if n > 0 else -n)"])
        rows = self.unit()["boundaries"]
        self.assertEqual([r["status"] for r in rows], ["proved", "refuted"])
        self.assertIn("page(n=0) calls negative(i=0)", rows[-1]["note"])

    def test_unreachable_call(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int): return offset(n) if n > 0 else 0\n")
        rules, claim = ["-4 <= n <= 0"], "result == 0"
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["i > 0"])
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        unit = self.unit()
        self.assertEqual(unit["boundaries"], [])
        cert = unit["clauses"][-1]["evidence"]["certificate"]
        self.assertEqual(cert["calls"]["pages.py:offset"]["count"], 0)
        result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
        if kernel.LEAN.is_file():
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn("if False then", result["proof"]["theorem"])

    def test_conditional_witness(self):
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int): return offset(n-1) if n > 0 else 1\n")
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["i >= 0"])
        claim = "result == (32*n - 32 if n > 0 else 0)"
        contracts.specify(self.db, self.caller, "page", requires=["0 <= n <= 10"], ensures=[claim])
        evidence = self.unit()["clauses"][-1]["evidence"]
        self.assertEqual(evidence["status"], "refuted")
        witness = evidence["witness"]
        self.assertEqual(witness["inputs"], [0])
        self.assertEqual(witness["calls"], {})
        self.assertEqual((witness["actual"], witness["expected"]), (1, 0))

    def test_early_call(self):
        from ap import kernel
        self.tests.unlink()
        self.caller.write_text("def offset(i: int): return 32*i\n"
                               "def page(n: int):\n    if n > 0: return offset(n-1)\n    return 0\n")
        rules, claim = ["0 <= n <= 8"], "result == (32*n - 32 if n > 0 else 0)"
        self.unit()
        contracts.specify(self.db, self.caller, "offset", requires=["i >= 0"])
        contracts.specify(self.db, self.caller, "page", requires=rules, ensures=[claim])
        unit = self.unit()
        self.assertEqual(unit["clauses"][-1]["evidence"]["certificate"]["calls"]["pages.py:offset"]["count"], 8)
        result = contracts.source_proof(self.db, self.caller, "page", claim, rules)
        self.assertEqual(result["status"], "kernel_checked" if kernel.LEAN.is_file() else "proof_withheld",
                         result.get("reason"))

    def test_module_scope(self):
        from ap import kernel
        base = "def page(n: int): return n\n"
        for prefix in ["@wrap\n", base, "setup()\n", "from other import page\n",
                       "def other(x=setup()): pass\n", "def other(x: setup()): pass\n"]:
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                kernel.statement((prefix + base).encode(), "page", "result == n", [], {})
        for body in ["page(n)", "n(1)", "unknown(n)"]:
            with self.subTest(body=body), self.assertRaises(ValueError):
                kernel.statement(("def page(n: int): return " + body).encode(), "page", "result == n", [], {})

    def paired_fixture(self, restricted=True):
        self.tests.unlink()
        self.left = self.root/"fill.py"
        self.right = self.root/"tail.py"
        self.left.write_text("def fill(n: int, /, *, size: int = 5): return min(n, size)\n")
        self.right.write_text("def tail(n: int, size: int): return n-size if n > size else 0\n")
        self.caller.write_text("from fill import fill as take\nfrom tail import tail\n"
                               "def page(n: int, size: int): return take(n, size=size) + tail(n, size)\n")
        self.rules = ["n >= 0", "size > 0"] if restricted else []
        for path, name in [(self.left,"fill"), (self.right,"tail")]:
            contracts.refresh(self.db, path)
            contracts.specify(self.db, path, name, requires=self.rules, ensures=["type(result) is int"])
        self.unit()
        if restricted:
            contracts.specify(self.db, self.caller, "page", requires=self.rules)
        return self.unit()

    def test_paired_locals(self):
        self.paired_fixture(False)
        self.caller.write_text("from fill import fill as take\nfrom tail import tail\n"
                               "def page(n: int, size: int):\n"
                               "    first = take(n, size=size)\n"
                               "    rest = tail(n, size)\n"
                               "    return rest + first\n")
        # Start without a prior rule, so a stale inference cannot mask missing discovery.
        fresh = self.root/"fresh.py"
        fresh.write_bytes(self.caller.read_bytes())
        unit = contracts.refresh(self.db, fresh)[0]["units"]["page"]
        self.assertEqual(contracts.state(unit), "checked")
        clause, = unit["clauses"]
        self.assertEqual(clause["text"], "result == n")
        self.assertEqual(clause["evidence"]["certificate"]["format"], finite_certificate.PAIR_FORMAT)

    def test_paired_local_replay(self):
        self.paired_fixture()
        self.caller.write_text("from fill import fill as take\nfrom tail import tail\n"
                               "def page(n: int, size: int):\n"
                               "    amount = n\n    limit = size\n"
                               "    first = take(amount, size=limit)\n"
                               "    subtotal = first + tail(amount, limit)\n"
                               "    answer = subtotal\n    return answer\n")
        self.assertEqual(contracts.state(self.unit()), "checked")
        cert = planner.plan(self.db, self.caller, "page")["inferred_results"][0]["certificate"]
        finite_certificate.verify(self.root, "pages.py", "page", self.rules, "result == n", cert)
        self.caller.write_text(self.caller.read_text().replace("limit = size", "limit = n"))
        # Even replacing the digest cannot make a prior binding valid.
        import hashlib
        cert["files"]["pages.py"] = cert["sha256"] = hashlib.sha256(self.caller.read_bytes()).hexdigest()
        with self.assertRaises(ValueError):
            finite_certificate.verify(self.root, "pages.py", "page", self.rules, "result == n", cert)

    def test_paired_duplicate(self):
        self.paired_fixture()
        daily.confirm(self.db, self.caller.name, "page", "result == n")
        self.caller.write_text("from fill import fill as take\nfrom tail import tail\n"
                               "def page(n: int, size: int):\n"
                               "    first = take(n, size=size)\n    rest = tail(n, size)\n"
                               "    alias = first\n    return first + alias\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "refuted")
        clause = next(c for c in unit["clauses"] if c["kind"] == "ensures")
        note = clause["evidence"]["note"]
        self.assertIn("take twice", note)
        self.assertIn("omits tail", note)
        self.assertNotIn("certificate", clause["evidence"])

    def test_composed_witness(self):
        self.test_paired_duplicate()
        plan = planner.plan(self.db, self.caller, "page")
        data = plan["witness"]
        report = contracts.source_proof(self.db, self.caller, "page", "result == n", self.rules)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report["counterexample_check"], "source_replayed")
        # The planner may choose another valid input on a fresh solver run.
        saved = contracts.load(self.db, "pages.py")["units"]["page"]["clauses"]
        stored = next(c["evidence"]["witness"] for c in saved if c["kind"] == "ensures")
        self.assertEqual(report["counterexample"], stored)
        finite_certificate.verify_witness(self.root, "pages.py", "page", self.rules, "result == n", stored)
        self.assertNotIn("counterexample_proof", report)
        self.assertEqual(data["expected"], data["inputs"][0])
        self.assertNotEqual(data["actual"], data["expected"])
        self.assertEqual(len(data["calls"]), 2)
        n, size = data["inputs"]
        self.assertEqual(data["calls"]["fill.py:fill"]["examples"],
                         [{"inputs": [n, size], "output": min(n, size)}])
        self.assertEqual(data["calls"]["tail.py:tail"]["examples"],
                         [{"inputs": [n, size], "output": max(0, n-size)}])
        self.assertIn("Source replay", plan["steps"][0]["reason"])
        artifact = self.root/"witness.json"
        def replay(item, rules=self.rules, flag=True):
            artifact.write_text(json.dumps(item))
            return subprocess.run([sys.executable, "-I", "-S", finite_certificate.__file__,
                *(["--witness"] if flag else []), str(self.root), "pages.py", "page",
                json.dumps(rules), "result == n", str(artifact)], capture_output=True).returncode
        self.assertEqual(replay(plan), 0)
        self.assertEqual(replay(data, flag=False), 2)
        altered = copy.deepcopy(data)
        altered["calls"]["tail.py:tail"]["examples"][0]["output"] += 1
        self.assertEqual(replay(altered), 2)
        for key, value in [("inputs", [True, 1]), ("inputs", [-1, 1]), ("actual", 99),
                           ("calls", {}), ("expected", 99), ("requires", []), ("claim", "result == size")]:
            self.assertEqual(replay(dict(data, **{key:value})), 2, key)
        self.assertEqual(replay(data, []), 2)
        self.right.write_text(self.right.read_text()+"# changed\n")
        self.assertEqual(replay(data), 2)

    def test_witness_corruption(self):
        self.test_paired_duplicate()
        record = contracts.file_for(self.db, self.caller.name)
        raw = json.loads(record.read_bytes())
        ev = next(c["evidence"] for c in raw["units"]["page"]["clauses"] if c["kind"] == "ensures")
        ev["note"] = "invented report"
        record.write_text(json.dumps(raw))
        def saved():
            unit = contracts.load(self.db, self.caller.name)["units"]["page"]
            return next(c["evidence"] for c in unit["clauses"] if c["kind"] == "ensures")
        self.assertIn("take twice", saved()["note"])
        ev["witness"]["actual"] += 1
        record.write_text(json.dumps(raw))
        self.assertNotIn("witness", saved())
        self.assertEqual(saved()["fingerprint"], "certificate-replay-failed")

    def test_witness_translation_error(self):
        self.paired_fixture()
        original = examples.expression
        def wrong(node, env):
            if isinstance(node, ast.IfExp):
                return original(node, env) + 1
            return original(node, env)
        with patch.object(examples, "expression", wrong):
            with self.assertRaisesRegex(ValueError, "counterexample"):
                planner.plan(self.db, self.caller, "page", "result == n")

    def test_witness_guard(self):
        self.tests.unlink()
        self.caller.write_text("from units import offset\ndef page(n: int):\n"
                               "    if n == 0: return 1\n    return offset(n)\n")
        self.unit()
        contracts.specify(self.db, self.caller, "page", requires=["n >= 0"], ensures=["result == n * 32"])
        data = planner.plan(self.db, self.caller, "page", "result == n * 32")["witness"]
        self.assertEqual(data["inputs"], [0])
        self.assertEqual(data["calls"], {})
        self.assertEqual(data["actual"], 1)

    def test_paired_bad_local(self):
        self.paired_fixture(False)
        prefix = ("from fill import fill as take\nfrom tail import tail\n"
                  "def page(n: int, size: int):\n    first = take(n, size=size)\n")
        for stmt in ["first = tail(n, size)\n    return first + first",
                     "other = tail(n, size)\n    return first + other + 1",
                     "ignored = print(n)\n    return first + tail(n, size)",
                     "take = n\n    return first + tail(n, size)",
                     "rest = tail(n, size)\n    return missing + first"]:
            self.caller.write_text(prefix + "    " + stmt + "\n")
            self.assertNotEqual(contracts.state(self.unit()), "checked", stmt)

    def test_paired_without_examples(self):
        unit = self.paired_fixture(False)
        self.assertEqual(contracts.state(unit), "checked")
        rule, = unit["clauses"]
        self.assertEqual(rule["text"], "result == n")
        self.assertIn("confirm intent", rule["origin"])
        self.assertEqual(planner.plan(self.db, self.caller, "page")["assurance"]["certificate"], "checked")
        daily.confirm(self.db, self.caller.name, "page", rule["text"])
        self.assertEqual(self.unit()["clauses"][0]["origin"], "confirmed via CLI")

    def test_paired_replay(self):
        unit = self.paired_fixture()
        self.assertEqual([b["status"] for b in unit["boundaries"]], ["proved","proved"])
        plan = planner.plan(self.db, self.caller, "page")
        self.assertEqual(plan["claim"], "result == n")
        self.assertEqual(plan["assurance"]["certificate"], "checked")
        self.assertIn("requirements", plan["assurance"]["source_domain"])
        cert = plan["inferred_results"][0]["certificate"]
        path = self.root/"certificate.json"
        def replay(artifact, rules):
            path.write_text(json.dumps(artifact))
            return subprocess.run([sys.executable, "-I", "-S", finite_certificate.__file__,
                str(self.root), "pages.py", "page", json.dumps(rules), "result == n", str(path)],
                capture_output=True).returncode
        self.assertEqual(replay(cert, self.rules), 0)
        self.assertEqual(replay(cert, []), 2)
        changed = copy.deepcopy(cert)
        changed["encoding"][0][1][1][0] = "lt"
        self.assertEqual(replay(changed, self.rules), 2)
        self.assertEqual(replay(dict(cert, calls={}), self.rules), 2)
        contracts.specify(self.db, self.right, "tail", requires=["n > 0"])
        self.assertEqual(replay(cert, self.rules), 2)
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_paired_helper_edit(self):
        self.paired_fixture()
        daily.confirm(self.db, self.caller.name, "page", "result == n")
        self.right.write_text(self.right.read_text().replace("else 0", "else 1"))
        self.assertNotEqual(contracts.state(self.unit()), "checked")
        contracts.refresh(self.db, self.right)
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_paired_binding(self):
        self.paired_fixture()
        self.caller.write_text(self.caller.read_text().replace("tail(n, size)", "tail(size, n)"))
        self.assertNotEqual(contracts.state(self.unit()), "checked")

    def test_paired_model_mismatch(self):
        self.paired_fixture()
        original = examples.encoded_decision
        def damaged(term, env):
            tree = original(term, env)
            if tree[0] == "if":
                tree[1][0] = "eq"
            return tree
        with patch.object(examples, "encoded_decision", damaged):
            with self.assertRaisesRegex(ValueError, "translation mismatch"):
                planner.plan(self.db, self.caller, "page")

    def test_no_authored_contract(self):
        u = self.unit()
        self.assertEqual(contracts.state(u), "checked")
        self.assertEqual(len(u["clauses"]), 1)
        rule = u["clauses"][0]
        self.assertEqual(rule["text"], "result == n * 32 - 32")
        self.assertIn("confirm intent", rule["origin"])
        self.assertEqual(rule["evidence"]["tool"], "z3-compose")
        self.assertEqual(planner.plan(self.db, "pages.py", "page")["status"], "proved")
        self.assertEqual(planner.plan(self.db, "pages.py", "page", "result == 32 * arg0")["status"], "refuted")
        self.tests.unlink()
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_doc_and_confirmed_rule(self):
        self.tests.unlink()
        self.caller.write_text('''from units import offset
def page(n: int):
    """
    >>> page(1)
    0
    >>> page(2)
    32
    >>> page(5)
    128
    """
    return offset(n - 1)
''')
        self.assertEqual(contracts.state(self.unit()), "checked")
        daily.confirm(self.db, "pages.py", "page", "result == n * 32 - 32")
        self.caller.write_text("from units import offset\ndef page(n: int): return offset(n)\n")
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_counterexample_outside_samples(self):
        self.caller.write_text("from units import offset\ndef page(n: int):\n"
                               "    if n == 999: return 0\n    return offset(n - 1)\n")
        self.assertEqual(contracts.state(self.unit()), "unspecified")

    def test_unittest_inference(self):
        self.tests.write_text("from unittest import TestCase as Case\nfrom pages import page as at\n"
                              "class Pages(Case):\n    def test_sizes(self):\n"
                              "        self.assertEqual(at(1), 0)\n        self.assertEqual(32, at(2))\n"
                              "        self.assertEqual(at(n=5), 128)\n")
        unit = self.unit()
        self.assertEqual(contracts.state(unit), "checked")
        self.assertIn("confirm intent", unit["clauses"][0]["origin"])
        row = daily.review(self.db, [self.tests])[0]
        self.assertEqual(row["symbol"], "Pages.test_sizes")
        self.assertEqual(row["assertion_check"]["matched"], 3)
        self.tests.write_text(self.tests.read_text().replace("128", "129"))
        self.assertEqual(contracts.state(self.unit()), "refuted")
        report = daily.review(self.db, [self.tests])[0]["assertion_check"]
        self.assertEqual(report["mismatched"], 1)
        self.assertIn("test_pages.py:7", report["message"])
        self.assertIn("returns 128", report["message"])

    def test_unittest_refusal(self):
        text = ("import unittest as ut\nfrom pages import page\nclass Pages(ut.TestCase):\n"
                "    def test_sizes(self):\n        self.assertEqual(page(5), 129)\n")
        for altered in [text.replace("    def test", "    @ut.skip('later')\n    def test"),
                        text + "    def assertEqual(self, a, b): pass\n",
                        text.replace("129)", "129, 'msg')"),
                        text.replace("    def test", "    def setUp(self): pass\n    def test")]:
            with self.subTest(code=altered):
                self.tests.write_text(altered)
                self.assertFalse(examples.collect(self.db, "pages.py"))
                report = next(row["assertion_check"] for row in daily.review(self.db, [self.tests])
                              if row["symbol"] == "Pages.test_sizes")
                self.assertEqual(report["unchecked"], 1)
                self.assertEqual(report["mismatched"], 0)

    def test_unittest_no_execution(self):
        marker = self.root / "executed"
        self.tests.write_text("import unittest\nfrom pages import page\n"
                              f"open({str(marker)!r}, 'w')\nclass Pages(unittest.TestCase):\n"
                              "    def test_page(self):\n        actual = page(5)\n"
                              "        self.assertEqual(actual, 129)\n")
        self.assertIn("returns 128", self.unit()["example_conflict"])
        with patch("ap.kernel.check") as check:
            report = contracts.certify_file(self.db, "pages.py")
            self.assertEqual(report["status"], "proof_withheld")
            check.assert_not_called()
        self.assertFalse(marker.exists())

    def test_bad_test_is_reported_without_execution(self):
        self.unit()
        marker = self.root/"ran"
        self.tests.write_text(self.tests.read_text().replace("== 128", "== 129") +
                              f"open({str(marker)!r}, 'w')\n")
        u = self.unit()
        self.assertEqual(contracts.state(u), "refuted")
        self.assertIn("test_pages.py:5", u["example_conflict"])
        self.assertIn("returns 128", u["example_conflict"])
        self.assertEqual(planner.plan(self.db, "pages.py", "page")["status"], "refuted")
        self.assertFalse(marker.exists())

    def test_requested_conflict(self):
        self.unit()
        self.tests.write_text(self.tests.read_text().replace("== 128", "== 129"))
        claim = "result == 32 * (arg0 - 1)"
        result = planner.run(self.db, self.caller, "page", claim)
        self.assertEqual(result["status"], "review_required")
        self.assertEqual(result["plan"]["inferred_results"][0]["status"], "proved")
        self.assertIn("test_pages.py:5", result["attempts"][0]["obligation"])
        self.assertIn("returns 128", result["plan"]["example_conflict"])

    def test_no_silent_domain_restriction(self):
        contracts.specify(self.db, "units.py", "offset", requires=["0 <= index < 128"])
        u = self.unit()
        self.assertEqual(contracts.state(u), "refuted")
        self.assertFalse(u["clauses"])
        contracts.specify(self.db, "pages.py", "page", requires=["1 <= n <= 128"])
        u = self.unit()
        self.assertEqual(contracts.state(u), "checked")
        self.assertEqual(u["clauses"][-1]["evidence"]["certificate"]["cases"], 128)

    def test_same_module_and_inferred_requirement_free_helper(self):
        self.caller.write_text("def offset(i: int): return 32 * i\n"
                               "def page(n: int): return offset(n - 1)\n")
        u = self.unit()
        self.assertEqual(contracts.state(u), "checked")
        self.assertEqual(u["clauses"][0]["text"], "result == n * 32 - 32")

    def test_insufficient_points_and_disappearing_helper(self):
        original = self.tests.read_text()
        self.tests.write_text(original.split("    assert page(5)")[0])
        self.assertEqual(contracts.state(self.unit()), "unspecified")
        self.tests.write_text(original)
        self.assertEqual(contracts.state(self.unit()), "checked")
        self.helper.unlink()
        self.assertEqual(contracts.state(self.unit()), "stale")

    def test_effect_request_uses_body_checker(self):
        claim = "no mutation, state write or I/O"
        plan = planner.plan(self.db, "units.py", "offset", claim)
        self.assertEqual(plan["status"], "proved")
        self.assertEqual(plan["order"], ["integer-body"])
        self.assertFalse(plan["requires_execution"])
        self.assertIsNone(planner.inferred_plan(self.db, "units.py", "offset", claim + " except logging"))
        self.helper.write_text("def offset(index: int): return log(index)\n")
        self.assertIsNone(planner.inferred_plan(self.db, "units.py", "offset", claim))

    def test_unbounded_replay_without_solver(self):
        self.unit()
        c = contracts.load(self.db, "pages.py")
        row = contracts.view(c)["units"]["page"]["clauses"][0]
        self.assertEqual(row["assurance"]["translation"], "validated")
        self.assertEqual(row["assurance"]["end_to_end"], "not established")
        cert = row["certificate"]
        self.assertEqual(cert["coefficients"], [32, -32])
        self.assertEqual(set(cert["files"]), {"units.py", "pages.py"})
        checker = Path(finite_certificate.__file__)
        path = self.root/"cert.json"
        def replay(artifact, requires="[]"):
            path.write_text(json.dumps(artifact))
            return subprocess.run([sys.executable, "-I", "-S", str(checker), str(self.root),
                "pages.py", "page", requires, row["text"], str(path)], capture_output=True, text=True)
        self.assertEqual(replay(cert).returncode, 0)
        self.assertNotEqual(replay(cert, '["n >= 0"]').returncode, 0)
        self.assertNotEqual(replay(dict(cert, coefficients=[32, 0])).returncode, 0)
        self.assertNotEqual(replay(dict(cert, encoding=[["const", 0], ["const", 0]])).returncode, 0)
        damaged = copy.deepcopy(cert)
        damaged["encoding"][0] = ["arg", False]
        self.assertNotEqual(replay(damaged).returncode, 0)
        self.helper.write_text(self.helper.read_text().replace("32 * index", "33 * index"))
        self.assertNotEqual(replay(cert).returncode, 0)
        self.assertEqual(contracts.state(contracts.load(self.db, "pages.py")["units"]["page"]), "stale")

    def test_shared_translation_error(self):
        self.unit()
        original = examples.expression
        # Apply the same error to the model and the right side of its claim.
        # Both sides still agree, and all three literal examples pass.
        def wrong(node, env):
            value = original(node, env)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
                return value + z3.If(value == (32000 if "index" in env else 32032), 1, 0)
            return value
        with patch.object(examples, "expression", wrong):
            u = self.unit()
            self.assertNotEqual(contracts.state(u), "checked")

    def test_unbounded_multi_input_and_constant_order(self):
        self.caller.write_text("from units import offset\ndef total(x: int, y: int):\n"
                              "    a = offset(x)\n    b = offset(y)\n    return b - a + 7\n")
        contracts.refresh(self.db, self.caller)
        contracts.specify(self.db, self.caller, "total", ensures=["result == 32 * y - x * 32 + 7"])
        u = contracts.refresh(self.db, self.caller)[0]["units"]["total"]
        self.assertEqual(u["clauses"][0]["evidence"]["certificate"]["coefficients"], [-32, 32, 7])

    def resize(self):
        self.unit()
        self.helper.write_text(self.helper.read_text().replace("32", "64").replace("96", "192"))
        self.tests.write_text(self.tests.read_text().replace("32", "64").replace("128", "256"))
        contracts.refresh(self.db, self.helper)
        return contracts.refresh(self.db, self.caller)[0]

    def test_changed_rule_witness(self):
        import contextlib
        import io
        import os
        from ap import automatic, review
        c = self.resize()
        u = contracts.view(c)["units"]["page"]
        self.assertEqual(u["state"], "stale")
        change, = u["inference_changes"]
        self.assertEqual(change["inputs"], {"n": 2})
        self.assertEqual((change["previous_result"], change["current_result"]), (32, 64))
        self.assertEqual((change["previous_id"], change["current_id"]), ("c1", "c2"))
        self.assertIn("n=2", contracts.headline(c))
        self.assertIn("n=2", str(contracts.guidance(c)))
        rows = daily.review(self.db, ["pages.py"])
        self.assertEqual(daily.verdict(rows), 2)
        for display in (daily.display, review.compact):
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                display(rows)
            self.assertIn("n=2", output.getvalue())
            self.assertNotIn("Rerun the affected checks", output.getvalue())
        with patch.dict(os.environ, ANYPROOF_HOME=str(self.root/"cache")):
            for cache in (False, True):
                if cache:
                    automatic.settle(self.db, "pages.py")
                row = next(r for r in automatic.work(self.db)["items"] if r["path"] == "pages.py")
                self.assertTrue(row["attention"])
                self.assertIn("n=2", str(row["details"]))
                self.assertEqual(row["inference_changes"]["page"], [change])
            original = self.helper.read_text()
            self.helper.write_text(original.replace("64 * index", "65 * index"))
            rows = automatic.work(self.db)["items"]
            self.assertNotIn("inference_changes", str(rows))
            self.assertNotIn("n=2", str(rows))
            self.helper.write_text(original)
        with self.assertRaises(ValueError):
            daily.confirm(self.db, self.caller, "page", u["clauses"][1]["text"])
        self.assertEqual(len(self.unit()["clauses"]), 2)

    def test_no_unsupported_change_witness(self):
        c = self.resize()
        raw = json.loads(json.dumps(c))
        self.assertNotIn("inference_changes", contracts.view(raw)["units"]["page"])
        unit = c["units"]["page"]
        old = unit["clauses"][0]
        for origin, formula in (("confirmed via CLI", old["text"]), (examples.ORIGIN, "result == missing"),
                                (examples.ORIGIN, "result == 64 * (n - 1)")):
            old.update(origin=origin, text=formula)
            self.assertNotIn("inference_changes", contracts.view(c)["units"]["page"])
        old["text"] = "result == n * 32 - 32"
        contracts.add(unit, "requires", "n == 1", "agent")
        self.assertNotIn("inference_changes", contracts.view(c)["units"]["page"])

    def test_direct_change_witness(self):
        self.resize()
        c = contracts.load(self.db, "units.py")
        change, = contracts.view(c)["units"]["offset"]["inference_changes"]
        self.assertEqual(change["current_result"], 2 * change["previous_result"])
        self.assertNotEqual(change["previous_result"], 0)
        c["units"]["offset"]["clauses"][1]["evidence"]["certificate"]["coefficients"][0] = 0
        self.assertNotIn("inference_changes", contracts.view(c)["units"]["offset"])

    def test_docstring_coverage_in_chain(self):
        self.tests.unlink()
        self.caller.write_text('''from units import offset
def page(n: int, /, *, header: int = 1):
    """
    >>> page(1)
    1
    >>> page(2)
    33
    >>> page(5)
    129
    >>> page(1, header=0)
    0
    >>> page(0, header=2)
    -30
    >>> page(n=2)
    33
    """
    return offset(n - 1) + header
''')
        unit = self.unit()
        report = unit["docstring_check"]
        self.assertEqual((report["matched"], report["unchecked"]), (5, 1))
        self.assertEqual(unit["clauses"][0]["evidence"]["certificate"]["coefficients"], [32, 1, -32])
        self.assertEqual(planner.plan(self.db, "pages.py", "page")["docstring_check"], report)
        contracts.specify(self.db, self.caller, "page", requires=["n >= 1"])
        report = self.unit()["docstring_check"]
        self.assertEqual((report["matched"], report["unchecked"]), (4, 2))

    def test_inline_arithmetic_checks_each_helper(self):
        self.tests.unlink()
        self.caller.write_text("from units import offset\ndef page(n: int):\n"
                              "    return 2 * offset(n) - offset(n - 1) + 7\n")
        contracts.specify(self.db, self.caller, "page", ensures=["result == n * 32 + 39"])
        unit = self.unit()
        proof = unit["clauses"][0]["evidence"]["certificate"]
        self.assertEqual(proof["coefficients"], [32, 39])
        self.assertEqual(proof["calls"]["units.py:offset"]["count"], 2)
        contracts.specify(self.db, self.helper, "offset", requires=["index >= 0"])
        contracts.specify(self.db, self.caller, "page", requires=["n >= 0"])
        unit = self.unit()
        self.assertEqual([r["status"] for r in unit["boundaries"]], ["proved", "refuted"])
        self.assertEqual(contracts.state(unit), "refuted")

    def test_changed_examples_between_passes(self):
        self.unit()
        record = contracts.file_for(self.db, "pages.py")
        before = record.read_bytes()
        original = self.tests.read_text()
        infer = examples.infer

        def edit(*args, **kwargs):
            infer(*args, **kwargs)
            self.tests.write_text(original.replace("page(2) == 32", "page(2) == 31"))

        with patch.object(examples, "infer", side_effect=edit):
            with self.assertRaisesRegex(ValueError, "test_pages.py"):
                self.unit()
        self.assertEqual(record.read_bytes(), before)
        self.assertEqual(contracts.state(self.unit()), "refuted")

    def test_test_file_replays_chain(self):
        self.unit()
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["matched"], 3)
        self.helper.write_text(self.helper.read_text().replace("32 * index", "64 * index"))
        row = daily.review(self.db, [self.tests])[0]
        self.assertEqual(row["assertion_check"]["matched"], 0)
        contracts.refresh(self.db, self.helper)
        row = daily.review(self.db, [self.tests])[0]
        self.assertEqual(row["assertion_check"]["mismatched"], 2)

    def test_composed_type_needs_replay(self):
        self.tests.write_text(self.tests.read_text() + "    assert type(page(2)) is int\n")
        self.unit()
        report = daily.review(self.db, [self.tests])[0]["assertion_check"]
        self.assertEqual(report["matched"], 4)
        self.assertEqual(report["comparisons"][-1]["basis"], "replayed integer certificate")
        self.helper.write_text(self.helper.read_text().replace("32 * index", "index > 0"))
        self.assertEqual(daily.review(self.db, [self.tests])[0]["assertion_check"]["unchecked"], 4)
