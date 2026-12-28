"""Conditional proof checks must never certify arbitrary import effects."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel
from ap.core import Project
from ap.frontends import adapters


class DefinitionTests(unittest.TestCase):
    def test_definition_binding(self):
        raw = b"from helper import inc\ndef caller(x: int): return inc(x)\n"
        good = "def inc(x: int): return x + 1\n"
        def link(body, caller=raw):
            return kernel.link_modules(caller, "caller.py",
                                       {"caller.py": caller, "helper.py": body.encode()},
                                       definitions_only=True)
        self.assertIn("inc", link("unrelated = 42\n" + good))
        for body in (good * 2, good + "del inc", good + "inc = other",
                     good + "from m import other as inc", good + "from m import *",
                     "@wrapper\n" + good, "def inc(x: int = run()): return x",
                     "def inc(x: int): return x + global_value",
                     "def inc(x: int): return other(x)", "def inc(x: int): yield x"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                link(body)
        with self.assertRaises(ValueError):
            link(good, b"setup()\n" + raw)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Lean required")
    def test_definition_scope(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            helper = root / "units.py"
            helper.write_text("setup()\ndef offset(i: int): return i * 32\n")
            caller = root / "pages.py"
            caller.write_text("from units import offset as start\ndef page(n: int): return start(n - 1)\n")
            contracts.refresh(db, helper)
            contracts.specify(db, helper, "offset", requires=["0 <= i < 128"], ensures=["result == i * 32"])
            claim, rules = "result == 32 * n - 32", ["1 <= n <= 128"]
            contracts.refresh(db, caller)
            contracts.specify(db, caller, "page", requires=rules, ensures=[claim])
            contracts.refresh(db, caller)
            saved = contracts.load(db, "pages.py")
            def proof(enabled):
                return contracts.source_proof(db, caller, "page", claim, rules, definitions_only=enabled)
            self.assertEqual(proof(False)["status"], "proof_withheld")
            result = proof(True)
            self.assertEqual(result["status"], "conditional_kernel_checked", result.get("reason"))
            self.assertEqual(result["module_initialization"], "unchecked")
            self.assertIn("exact listed function", result["assumption"])
            self.assertEqual(contracts.load(db, "pages.py"), saved)
            helper.write_text(helper.read_text() + "# changed\n")
            self.assertEqual(proof(True)["status"], "proof_withheld")
