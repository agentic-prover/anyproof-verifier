"""Check the declaring scope of each compiled helper across multiple modules."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import affine_certificate, kernel

FILES = {
    "entry.py": b"from mid import step as use\ndef price(n: int): return use(n)\n",
    "mid.py": (b"from leaf import double as twice\ndef bump(x: int): return x+1\n"
               b"def step(x: int): return bump(twice(x))\n"),
    "leaf.py": b"def double(v: int): return v*2\n",
}


@unittest.skipUnless(sys.version_info[:2] in ((3, 11), (3, 12)), "CPython version")
class TransitiveTests(unittest.TestCase):
    def prove(self, guard):
        rules = ["0 <= n <= 10"]
        declarations = (("entry.py", "price", rules), ("mid.py", "step", ["x >= 0"]),
                        ("mid.py", "bump", ["x >= 0"]), ("leaf.py", "double", [guard]))
        raw = FILES["entry.py"]
        artifact = kernel.local_obligation(raw, "entry.py", "price", declarations, FILES)
        return kernel.check(raw, "price", "result == n * 2 + 1", rules, artifact, sources=FILES)

    def test_nested_guard_chain(self):
        proof = self.prove("v >= 0")
        self.assertIn("physicalReturn", proof["theorem"])
        self.assertEqual(len(proof["helper_guard_proofs"]), 3)
        self.assertFalse(kernel._nested_imports.get())
        with self.assertRaises(ValueError):
            self.prove("v > 0")
        self.assertFalse(kernel._nested_imports.get())

    def test_nested_namespace_isolation(self):
        for change in [
            {"entry.py": FILES["entry.py"].replace(b"return use(n)", b"return use(n)+twice(n)")},
            {"mid.py": FILES["mid.py"].replace(b"twice(x)", b"price(x)")},
            {"mid.py": b"from unused import extra\n" + FILES["mid.py"]},
            {"leaf.py": b"from mid import step\ndef double(v: int): return step(v)\n"},
            {"leaf.py": b"setup()\n" + FILES["leaf.py"]},
            {"extra.py": b"pass\n"},
            {"entry.py": b"from leaf import double as bump\n" + FILES["entry.py"]},
        ]:
            sources = {**FILES, **change}
            with self.subTest(change=change), self.assertRaises(ValueError):
                kernel.link_modules(sources["entry.py"], "entry.py", sources)

    def test_nested_compiled_import_drift(self):
        compile_source = affine_certificate.checked_compilation

        def changed(raw, filename):
            tree, module = compile_source(raw, filename)
            if raw == FILES["mid.py"]:
                module = module.replace(co_names=tuple("wrong" if name == "double" else name
                                                       for name in module.co_names))
            return tree, module

        with patch.object(affine_certificate, "checked_compilation", changed), self.assertRaises(ValueError):
            kernel.link_modules(FILES["entry.py"], "entry.py", FILES, definitions_only=True)

    def test_nested_source_freshness(self):
        from tempfile import TemporaryDirectory
        from ap import contracts
        from ap.core import Project
        from ap.frontends import adapters

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for name in reversed(FILES):
                path = root / name
                path.write_bytes(FILES[name])
                contracts.refresh(db, path)
            contracts.specify(db, root / "leaf.py", "double", requires=["v >= 0"])
            for name in ("step", "bump"):
                contracts.specify(db, root / "mid.py", name, requires=["x >= 0"])
            path = root / "entry.py"
            claim, rules = "result == n * 2 + 1", ["0 <= n <= 10"]
            contracts.specify(db, path, "price", requires=rules, ensures=[claim])
            contracts.refresh(db, path)
            saved = contracts.record_digest(db, "entry.py")

            def certify():
                return contracts.source_proof(db, path, "price", claim, rules)

            result = certify()
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(set(result["source_files"]), set(FILES))
            self.assertEqual(result["source_link"], "not established")
            self.assertEqual(result["end_to_end"], "not established")

            def drift(*args, **kwargs):
                (root / "leaf.py").write_bytes(FILES["leaf.py"].replace(b"*2", b"*3"))
                return dict(result["proof"])

            with patch.object(kernel, "check", drift):
                changed = certify()
            self.assertEqual(changed["status"], "proof_withheld")
            self.assertIn("changed during kernel checking", changed["reason"])
            self.assertEqual(contracts.record_digest(db, "entry.py"), saved)
            clauses = contracts.load(db, "entry.py")["units"]["price"]["clauses"]
            output, = (c for c in clauses if c["kind"] == "ensures")
            self.assertEqual(output["evidence"]["fingerprint"], "certificate-replay-failed")
