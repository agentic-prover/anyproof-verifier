"""Exercise the local CPython loader boundary using only fixed test modules."""
import importlib.util
import os
from pathlib import Path
import py_compile
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, finite_certificate, kernel, recheck
from ap.core import Project
from ap.frontends import adapters


class CacheChecks(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.db = Project(self.root, adapters())
        self.helper = self.root / "units.py"
        self.caller = self.root / "pages.py"
        self.caller.write_text("from units import offset\ndef page(n: int): return offset(n)\n")
        self.helper.write_text("def offset(n: int): return n * 32\n")
        self.cache = self.root / "__pycache__" / f"units.{sys.implementation.cache_tag}.pyc"

    def compile_cache(self, mode="TIMESTAMP"):
        py_compile.compile(str(self.helper), cfile=str(self.cache), doraise=True, optimize=0,
                           invalidation_mode=py_compile.PycInvalidationMode[mode])

    def change(self):
        stamp = self.helper.stat()
        self.helper.write_text("def offset(n: int): return n * 33\n")
        os.utime(self.helper, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))

    def read(self):
        return finite_certificate.read_sources(self.root, ["pages.py", "units.py"])

    def test_cache_timestamp(self):
        self.compile_cache()
        self.read()
        self.change()
        # A new interpreter really imports the stale value even with -B.
        cmd = [sys.executable, "-I", "-B", "-c",
               "import sys;sys.path.insert(0,sys.argv[1]);from pages import page;print(page(1))", str(self.root)]
        self.assertEqual(subprocess.check_output(cmd, timeout=10).strip(), b"32")
        before = self.cache.read_bytes()
        with self.assertRaisesRegex(ValueError, "Cached bytecode for units.py"):
            self.read()
        self.assertEqual(self.cache.read_bytes(), before)
        self.compile_cache()
        self.read()
        self.assertEqual(subprocess.check_output(cmd, timeout=10).strip(), b"33")

    def test_cache_hash_policy(self):
        self.compile_cache("UNCHECKED_HASH")
        self.read()
        self.change()
        with self.assertRaisesRegex(ValueError, "Cached bytecode"):
            self.read()
        self.compile_cache("CHECKED_HASH")
        self.read()
        self.helper.write_text("def offset(n: int): return n * 34\n")
        self.read()  # CPython rejects the outdated checked hash.
        self.compile_cache()
        stamp = self.helper.stat()
        os.utime(self.helper, (stamp.st_atime, stamp.st_mtime + 5))
        self.cache.write_bytes(self.cache.read_bytes()[:16] + b"ignored")
        self.read()

    def test_cache_untrusted(self):
        self.compile_cache()
        self.cache.write_bytes(self.cache.read_bytes()[:16] + b"invalid")
        with patch("marshal.loads", side_effect=AssertionError("untrusted payload")):
            with self.assertRaisesRegex(ValueError, "Cached bytecode"):
                self.read()
        self.cache.unlink()
        self.cache.symlink_to(self.caller)
        with self.assertRaisesRegex(ValueError, "linked Python cache"):
            self.read()

    def test_cache_replay(self):
        contracts.refresh(self.db, self.helper)
        contracts.specify(self.db, self.helper, "offset", ensures=["result == n * 32"])
        self.caller.with_name("test_pages.py").write_text(
            "from pages import page\ndef test_page():\n    assert page(0)==0\n    assert page(1)==32\n    assert page(2)==64\n")
        unit = contracts.refresh(self.db, self.caller)[0]["units"]["page"]
        clause, = unit["clauses"]
        proof = clause["evidence"]["certificate"]
        record = contracts.file_for(self.db, "pages.py")
        before = record.read_bytes()
        def poison():
            self.compile_cache()
            self.cache.write_bytes(self.cache.read_bytes()[:16] + b"invalid")
        poison()
        with patch.object(kernel, "check", side_effect=AssertionError("unexpected proof")):
            r = contracts.source_proof(self.db, self.caller, "page", clause["text"], [])
            self.assertEqual(r["status"], "proof_withheld")
            self.assertIn("Cached bytecode", r["reason"])
        with self.assertRaisesRegex(ValueError, "Cached bytecode"):
            finite_certificate.verify(self.root, "pages.py", "page", [], clause["text"], proof)
        self.assertEqual(record.read_bytes(), before)
        self.compile_cache()
        finite_certificate.verify(self.root, "pages.py", "page", [], clause["text"], proof)
        def race(*args, **kwargs):
            poison()
            return dict(status="all_claims_checked", checked=1)
        with patch.object(contracts, "certify_file", side_effect=race):
            report = recheck.run(self.db)
        self.assertEqual(report["checked"], 0)
        self.assertIn("Discarding", report["reason"])
