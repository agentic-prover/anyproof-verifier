"""Cross-file proofs require stable package bindings at every import level."""
import copy
from importlib.machinery import EXTENSION_SUFFIXES
from pathlib import Path
import py_compile
import subprocess
import sys
import unittest
from unittest.mock import patch

import test_composed_examples as examples
from ap import contracts, finite_certificate as cert, kernel


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.case = examples.ComposedExamples()
        self.addCleanup(self.case.doCleanups)
        self.case.setUp()
        self.root = self.case.root
        self.pkg = self.root / "pkg"
        self.paths = ["pkg/sub/pages.py", "pkg/units.py"]

    def test_package_rebinding(self):
        case = self.case
        unit = case.relative_fixture(True)
        rule, = unit["clauses"]
        self.assertEqual(rule["text"], "result == n * 16 - 16")
        receipt = contracts.file_for(case.db, self.paths[0])
        before = receipt.read_bytes()
        for folder, dots in [(self.pkg, "."), (self.pkg / "sub", "..")]:
            with self.subTest(folder=folder):
                init = folder / "__init__.py"
                init.write_text(f"from {dots} import units\nunits.offset = lambda n: 99\n")
                out = subprocess.check_output([
                    sys.executable, "-I", "-B", "-c",
                    "import sys;sys.path.insert(0,sys.argv[1]);from pkg.sub.pages import page;print(page(2))",
                    str(self.root)], timeout=10)
                self.assertEqual(out.strip(), b"99")
                with patch.object(kernel, "check") as check:
                    result = contracts.source_proof(case.db, case.caller, "page", rule["text"], [])
                    self.assertEqual(result["status"], "proof_withheld")
                    self.assertIn(str(init.relative_to(self.root)), result["reason"])
                    check.assert_not_called()
                with self.assertRaisesRegex(ValueError, "initializer"):
                    cert.verify(self.root, self.paths[0], "page", [], rule["text"], rule["evidence"]["certificate"])
                saved = {"units": {"page": copy.deepcopy(unit)}}
                contracts.replay_saved(case.db, self.paths[0], saved)
                self.assertEqual(saved["units"]["page"]["uses"][0]["state"], "stale")
                self.assertEqual(receipt.read_bytes(), before)
                init.unlink()
        cert.verify(self.root, self.paths[0], "page", [], rule["text"], rule["evidence"]["certificate"])

    def test_package_metadata(self):
        self.case.relative_fixture(True)
        init = self.pkg / "__init__.py"
        init.write_text('"""Units."""\n# local\npass\n__version__ = (1, 2)\n__all__ = ["units", "a", "b"]\n')
        (self.pkg / "sub" / "__init__.py").touch()
        cert.read_sources(self.root, self.paths)
        py_compile.compile(str(init), doraise=True)
        cert.read_sources(self.root, self.paths)
        for raw in [b'__path__ = []', b'__version__ = version()', b'from .units import offset',
                    b'__all__ = [f()]', b'raise SystemExit', b'# coding: bogus\n', b'#' * 16385]:
            with self.subTest(raw=raw[:30]), self.assertRaisesRegex(ValueError, "initializer"):
                init.write_bytes(raw)
                cert.read_sources(self.root, self.paths)

    def test_package_cache(self):
        self.case.relative_fixture(True)
        init = self.pkg / "__init__.py"
        init.write_text("from . import units\nunits.offset = lambda n: 99\n")
        cache = Path(py_compile.compile(str(init), doraise=True,
                     invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH))
        init.write_text("pass\n")
        with self.assertRaisesRegex(ValueError, "Cached bytecode"):
            cert.read_sources(self.root, self.paths)
        cache.unlink()
        cert.read_sources(self.root, self.paths)

    def test_package_layout(self):
        self.case.relative_fixture(True)
        for suffix in [".pyc", EXTENSION_SUFFIXES[0]]:
            binary = self.pkg / ("__init__" + suffix)
            binary.touch()
            with self.assertRaisesRegex(ValueError, "Ambiguous import"):
                cert.read_sources(self.root, self.paths)
            binary.unlink()
        init = self.pkg / "__init__.py"
        init.symlink_to("missing.py")
        with self.assertRaisesRegex(ValueError, "initializer"):
            cert.read_sources(self.root, self.paths)
