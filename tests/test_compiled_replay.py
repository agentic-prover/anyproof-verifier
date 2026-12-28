"""Verify portable compiled receipts against the caller's exact inputs."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from test_arm_adjust import OBJECTS, update, native_fill, kernel
from ap import compiled_replay, contracts, verified
from ap.core import Project
from ap.frontends import adapters
from anyproof import proof_response


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class CompiledReplayTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        self.file = self.root / "result.json"
        self.source = self.root / "fill.c"
        self.binary = self.root / "fill.o"
        raw = update("c", "+=", "leading")
        self.source.write_bytes(raw)
        self.binary.write_bytes(OBJECTS["c-leading-f+"])
        *_, rules, claim = native_fill.inspect_fill(raw, "c", "fill")
        self.args = self.db, "fill.c", "fill", claim, rules

    def replay(self):
        return compiled_replay.check(*self.args, object_file="fill.o", replay_path=self.file.name)

    def test_compiled_object_replay(self):
        fresh = compiled_replay.check(*self.args, object_file="fill.o")
        self.assertEqual(fresh["status"], "kernel_checked", fresh.get("reason"))
        for report in (fresh, proof_response(fresh)):
            self.file.write_text(json.dumps(report))
            result = self.replay()
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertIn("replay", result)
            self.assertEqual(result["proof"], fresh["proof"])
            self.assertNotIn("save_args", result)
            self.assertEqual(result["end_to_end"], "not established")
        source = verified.check(*self.args, replay_path=self.file.name)
        self.assertEqual(source["status"], "proof_withheld")
        self.assertIn("--object-file", source["reason"])
        self.assertFalse((self.root / ".anyproof/contracts").exists())

    @unittest.skipUnless(shutil.which("javac"), "Requires javac")
    def test_compiled_class_replay(self):
        raw = update("java", "-=")
        (self.root / "Fills.java").write_bytes(raw)
        subprocess.run(["javac", "--release", "17", "-proc:none", "-g:none", "Fills.java"],
                       cwd=self.root, check=True, timeout=30)
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        rules = rules[:-1] + ["0 <= each(values, start, stop) <= 100", "0 <= value <= 50"]
        args = self.db, "Fills.java", "Fills.fill", claim, rules
        result = compiled_replay.check(*args, class_file="Fills.class")
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        compact = proof_response(result)
        self.file.write_text(json.dumps(compact))
        replay = compiled_replay.check(*args, class_file="Fills.class", replay_path=self.file.name)
        self.assertIn("replay", replay, replay.get("reason"))
        self.assertEqual(replay["domain_proof"], result["domain_proof"])
        compact["domain_proof"]["theorem_sha256"] = "0"*64
        with self.assertRaises(ValueError):
            compiled_replay.compare(compact, result)
        (self.root / "Fills.class").write_bytes(b"changed")
        stale = compiled_replay.check(*args, class_file="Fills.class", replay_path=self.file.name)
        self.assertEqual(stale["hash_mismatch"], ["class_sha256"])
        self.assertNotIn("proof", stale)

    def test_compiled_replay_drift(self):
        fresh = compiled_replay.check(*self.args, object_file="fill.o")
        self.assertEqual(fresh["status"], "kernel_checked", fresh.get("reason"))
        for key in ("theorem", "theorem_sha256", "format", "axioms", "trusted_boundary"):
            changed = copy.deepcopy(fresh)
            changed["proof"][key] = "forged"
            with self.assertRaises(ValueError):
                compiled_replay.compare(changed, fresh)
        for key in ("path", "object_file", "requires", "claim", "symbol", "status", "object_sha256", "sha256"):
            self.file.write_text(json.dumps(dict(fresh, **{key: "wrong"})))
            self.assertEqual(self.replay()["status"], "proof_withheld")
        self.file.write_text(json.dumps(fresh))
        for file in (self.source, self.binary, self.file):
            original = file.read_bytes()
            def replace(*args):
                file.write_bytes(original + b" ")
                return fresh
            with patch.object(compiled_replay.arm_object, "check", side_effect=replace):
                self.assertEqual(self.replay()["status"], "proof_withheld")
            file.write_bytes(original)
        self.file.write_text('{"proof":{"k":0,"k":1}}')
        self.assertIn("Duplicate", self.replay()["reason"])
        self.file.write_bytes(b" " * 256001)
        self.assertIn("Oversized", self.replay()["reason"])
        self.file.unlink()
        self.file.symlink_to(self.source)
        self.assertEqual(self.replay()["status"], "proof_withheld")

    def test_compiled_contract_pin(self):
        from test_arm_call import CASES
        _, raw, image = CASES["cpp"]
        (self.root / "prices.cpp").write_bytes(raw)
        (self.root / "prices.o").write_bytes(image)
        args = (self.db, "prices.cpp", "apply", "data == mul_range(old(data), 0, n, rate)",
                ["0 <= n", "writable(data, n)", "-2 <= rate <= 3",
                 "-100000 <= each(data, 0, n) <= 100000"])
        contracts.refresh(self.db, "prices.cpp")
        record = contracts.file_for(self.db, "prices.cpp")
        weak = record.read_bytes()
        contracts.specify(self.db, "prices.cpp", "scale",
                          requires=["0 <= count", "writable(prices, count)", "factor > 0"])
        strong = record.read_bytes()
        normal = compiled_replay.check(*args, object_file="prices.o")
        self.assertEqual(normal["status"], "proof_withheld")
        self.assertIn("factor > 0", normal["reason"])
        original = verified.check

        def install(data):
            if data is None:
                record.unlink(missing_ok=True)
            else:
                record.write_bytes(data)

        for before, during in ((strong, None), (strong, weak), (None, weak)):
            with self.subTest(absent=before is None, removed=during is None):
                install(before)

                def transient(*a, **kw):
                    install(during)
                    try:
                        return original(*a, **kw)
                    finally:
                        install(before)

                with patch.object(verified, "check", side_effect=transient):
                    result = compiled_replay.check(*args, object_file="prices.o")
                self.assertEqual(result["status"], "proof_withheld")
                self.assertIn("contract", result["reason"].lower())
                self.assertNotIn("proof", result)
                self.assertNotIn("domain_proof", result)

    def test_compiled_replay_contract(self):
        result = compiled_replay.check(*self.args, object_file="fill.o")
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.file.write_text(json.dumps(proof_response(result)))
        compare = compiled_replay.compare

        def change_after_comparison(saved, fresh):
            compare(saved, fresh)
            contracts.refresh(self.db, self.source.name)

        with patch.object(compiled_replay, "compare", side_effect=change_after_comparison):
            stale = self.replay()
        self.assertEqual(stale["status"], "proof_withheld")
        self.assertIn("Contract", stale["reason"])
        self.assertNotIn("replay", stale)
        self.assertNotIn("proof", stale)

    @unittest.skipUnless(shutil.which("javac"), "Requires javac")
    def test_compiled_class_contract(self):
        raw = update("java", "-=")
        (self.root / "Fills.java").write_bytes(raw)
        subprocess.run(["javac", "--release", "17", "-proc:none", "-g:none", "Fills.java"],
                       cwd=self.root, check=True, timeout=30,
                       env={"PATH": str(Path(shutil.which("javac")).parent)})
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        rules = rules[:-1] + ["0 <= each(values, start, stop) <= 100", "0 <= value <= 50"]
        original = verified.check

        def change_after_source(*a, **kw):
            result = original(*a, **kw)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            contracts.refresh(self.db, "Fills.java")
            return result

        with patch.object(verified, "check", side_effect=change_after_source):
            stale = compiled_replay.check(self.db, "Fills.java", "Fills.fill", claim, rules,
                                          class_file="Fills.class")
        self.assertEqual(stale["status"], "proof_withheld")
        self.assertIn("Contract", stale["reason"])
        for key in ("proof", "domain_proof", "derived_requires"):
            self.assertNotIn(key, stale)
