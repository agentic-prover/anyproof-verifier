"""Relate a Java caller and its static helper to the same full class image."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_array_call import example
from test_array_guard import guarded
from ap import compiled_replay, contracts, jvm_array, jvm_call, kernel
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
class JvmCaller(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())

    def compile(self, mode, condition=b"", op=b"-", debug=False):
        name, raw, sym, access, claim = example("java", mode)
        raw = raw.replace(b"-=", op+b"=")
        claim = claim.replace("sub_range", {b"+": "add_range", b"-": "sub_range", b"*": "mul_range"}[op])
        if condition.startswith(b"if"):
            raw = raw.replace(b"{ fill(", b"{ "+condition+b" fill(")
        elif condition:
            raw = guarded(raw, b"fill", condition)
        if debug:
            raw = b"package org.cart;\npublic " + raw
        (self.root / name).write_bytes(raw)
        opts = ["-g", "-parameters"] if debug else ["-g:none"]
        subprocess.run(["javac", "--release", "17", "-proc:none", *opts, name], cwd=self.root,
                       env={"PATH": str(Path(shutil.which("javac")).parent)}, check=True, timeout=30)
        lo = "start" if mode == "interval" else "0"
        hi = "len(values)" if mode == "whole" else "stop"
        rules = access + ["-2 <= value <= 3", f"-100 <= each(values, {lo}, {hi}) <= 100"]
        return raw, (self.root / "Fills.class").read_bytes(), sym, claim, rules

    def test_jvm_call_layouts(self):
        for args in [("interval",), ("leading", b"if (stop == 0) return;", b"*", True),
                     ("whole", b"values.length > 0", b"+"), ("interval", b"if (start >= stop) { return; }", b"-", True),
                     ("leading", b"0 < stop", b"+"), ("whole", b"if (0 == values.length) return;", b"*")]:
            with self.subTest(args=args):
                raw, image, symbol, claim, _ = self.compile(*args)
                text, names = jvm_call.module(raw, image, symbol, claim)
                self.assertIn("checkedInvoke", names)
                self.assertNotIn("sorryAx", kernel.check_lean_module(text, names))

    def test_jvm_call_drift(self):
        raw, image, symbol, claim, _ = self.compile("leading", b"if (stop == 0) return;", b"*")
        for old, new in [(b"\x1b\x9a\x00\x04", b"\x1b\x9a\x00\x03"),
                         (b"\x2a\x1b\x1c\xb8", b"\x2a\x1c\x1b\xb8"),
                         (b"\xb8\x00\x07\xb1", b"\xb8\x00\x01\xb1"),
                         (b"\x68\x4f\x84", b"\x60\x4f\x84")]:
            self.assertEqual(image.count(old), 1)
            with self.assertRaises(ValueError):
                kernel.check_lean_module(*jvm_call.module(raw, image.replace(old, new), symbol, claim))

    def test_jvm_call_replay(self):
        raw, image, symbol, claim, rules = self.compile("interval", b"start < stop", b"*", True)
        args = self.db, "Fills.java", symbol, claim, rules
        result = compiled_replay.check(*args, class_file="Fills.class")
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["end_to_end"], "not established")
        self.assertIn("scaleCell", result["domain_proof"]["theorem"])
        self.assertIn("invokeAgreement", result["proof"]["theorem"])
        (self.root / "proof.json").write_text(json.dumps(result))
        replay = compiled_replay.check(*args, class_file="Fills.class", replay_path="proof.json")
        self.assertTrue(replay.get("replay"), replay.get("reason"))
        contracts.refresh(self.db, "Fills.java")
        contracts.specify(self.db, "Fills.java", "Fills.fill", requires=rules[:-2]+["value > 0"])
        changed = compiled_replay.check(*args, class_file="Fills.class", replay_path="proof.json")
        self.assertEqual(changed["status"], "proof_withheld")

    def test_jvm_helper_entry(self):
        for condition in (b"", b"if (stop == 0) return;"):
            with self.subTest(condition=condition):
                _, image, _, claim, rules = self.compile("leading", condition, b"*", True)
                args = self.db, "Fills.java", "Fills.fill", claim
                def check(inputs, **kw):
                    return compiled_replay.check(*args, inputs, class_file="Fills.class", **kw)

                if condition:
                    stale = check(rules)
                    self.assertEqual(stale["status"], "proof_withheld")
                    self.assertIn("Source changed", stale["reason"])
                    contracts.refresh(self.db, "Fills.java")
                result = check(rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["proof"]["format"], "anyproof-java-class-helper-v1")
                self.assertIn("JAdjustMeaning layout .mul jCode", result["proof"]["theorem"])
                self.assertEqual(result["domain_proof"]["derived_requires"], result["derived_requires"])
                (self.root / "proof.json").write_text(json.dumps(result))
                self.assertTrue(check(rules, replay_path="proof.json").get("replay"))
                contracts.refresh(self.db, "Fills.java")
                contracts.specify(self.db, "Fills.java", "Fills.apply", requires=rules)
                self.assertNotEqual(check(rules[:-2])["status"], "kernel_checked")
                self.assertEqual(image.count(b"\x68\x4f\x84"), 1)
                (self.root / "Fills.class").write_bytes(image.replace(b"\x68\x4f\x84", b"\x60\x4f\x84"))
                self.assertEqual(check(rules)["status"], "proof_withheld")
