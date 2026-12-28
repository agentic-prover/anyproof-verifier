"""Check native list stores, exact input domains and post-state agreement."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters

CASES = {"c": ("fill.c", "fill"), "cpp": ("fill.cpp", "fill"),
         "java": ("Fills.java", "Fills.fill"), "rust": ("fill.rs", "fill")}


def fixture(lang, mode="interval", condition=False, post=False):
    args = {"whole": [], "leading": ["stop"], "interval": ["start", "stop"]}[mode]
    start = "start" if mode == "interval" else "0"
    if lang == "rust":
        extra = "".join(f"{n}: usize, " for n in args)
        limit = "stop" if args else "values.len()"
        loop = (f"let mut i = {start}; while i < {limit} {{ values[i] = value; i += 1; }}"
                if condition else f"for i in {start}..{limit} {{ values[i] = value; }}")
        return (f"pub fn fill(values: &mut [i32], {extra}value: i32) {{ {loop} }}").encode()
    java = lang == "java"
    head = "class Fills { public static void fill(int[] values, " if java else "void fill(int *values, "
    extra = "".join(f"int {arg}, " for arg in args)
    limit = "stop" if args else "values.length"
    inc = "i++" if post else "++i"
    loop = (f"int i = {start}; while (i < {limit}) {{ values[i] = value; {inc}; }}"
            if condition else f"for (int i = {start}; i < {limit}; {inc}) {{ values[i] = value; }}")
    return (head + extra + "int value) { " + loop + " }" + (" }" if java else "")).encode()


class NativeFillTests(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_cached_fill(self):
        raw = (b"class Fills { public static void fill(int[] a, int val) { "
               b"for (int i = 0, len = a.length; i < len; i++) a[i] = val; } }")
        sym = "Fills.fill"
        parsed = native_fill.inspect_fill(raw, "java", sym)
        rules, claim = parsed[-2:]
        self.assertEqual(rules, ["a != null"])
        self.assertEqual(claim, "a == fill_range(old(a), 0, len(a), val)")
        result = verified.prove(raw, "java", sym, claim, rules)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertIn("cachedLengthSound⟩", result["proof"]["theorem"])
        for old, new in [(b"len =", b"i ="), (b"len =", b"val ="), (b"< len", b"<= len"),
                         (b"a.length", b"a.length - 1"), (b"i++", b"len++"),
                         (b"a[i]", b"a[0]"), (b"val; }", b"val; a[0] = 1; }")]:
            with self.assertRaises(ValueError):
                native_fill.inspect_fill(raw.replace(old, new), "java", sym)
        text, names = native_fill.module(raw.replace(b"a.length", b"val"), "java", sym, claim, rules, parsed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text, names)

    def test_native_fill_domain(self):
        for lang, (_, symbol) in CASES.items():
            for mode in (["whole"] if lang in ("java", "rust") else []) + ["leading", "interval"]:
                for cond in (True, False):
                    for post in ((False,) if lang == "rust" else (False, True)):
                        raw = fixture(lang, mode, cond, post)
                        with self.subTest(raw=raw):
                            _, shape, _, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
                            self.assertEqual(shape, mode)
                            self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                            with self.assertRaises(ValueError):
                                native_fill.prepare(raw, lang, symbol, "No side effects", rules)
                            with self.assertRaises(ValueError):
                                native_fill.prepare(raw, lang, symbol, claim, rules + ["stop > 0"])
            raw = fixture(lang)
            for old, new in [(b"[i]", b"[start]"), (b"= value;", b"= 1;"),
                             (b"start..stop", b"start..=stop") if lang == "rust" else (b"< stop", b"<= stop")]:
                self.assertIn(old, raw)
                with self.assertRaises(ValueError):
                    native_fill.inspect_fill(raw.replace(old,new), lang, symbol)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_fill_proof(self):
        for lang, (_, symbol) in CASES.items():
            for mode in (["whole"] if lang in ("java", "rust") else []) + ["leading", "interval"]:
                with self.subTest(lang=lang, mode=mode):
                    raw = fixture(lang, mode, mode == "leading", lang == "java")
                    *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
                    report = verified.prove(raw, lang, symbol, claim, rules)
                    self.assertEqual(report["status"], "kernel_checked")
                    self.assertEqual(report["end_to_end"], "not established")
                    self.assertIn("storeSimulation", report["proof"]["theorem"])
                    with self.assertRaises(ValueError):
                        verified.prove(raw + b" ", lang, symbol, claim, rules, replay=report)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_fill_drift(self):
        for lang, (_, symbol) in CASES.items():
            raw = fixture(lang)
            parsed = native_fill.inspect_fill(raw, lang, symbol)
            rules, claim = parsed[-2:]
            changed = raw.replace(b"[i]", b"[0]")
            text, names = native_fill.module(changed, lang, symbol, claim, rules, parsed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_fill_save(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name, symbol = CASES["c"]
            path = db.root / name
            path.write_bytes(fixture("c"))
            contract, _ = contracts.refresh(db, name)
            writes, candidate = native_fill.review(db, contract)
            self.assertTrue(writes)
            self.assertEqual(candidate["status"], "proposal_only")
            self.assertEqual(candidate["requires"], ["0 <= start <= stop", "writable(values, stop)"])
            contracts.specify(db, name, symbol, requires=candidate["requires"], ensures=candidate["ensures"])
            args = db, name, symbol, candidate["ensures"][0]
            plan = planner.source_plan(*args)
            self.assertIsNotNone(plan)
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            c = contracts.load(db, name)
            self.assertEqual(contracts.state(c["units"][symbol]), "checked")
            self.assertEqual(native_fill.review(db, c), (True, {}))
            path.write_bytes(fixture("c").replace(b"[i]", b"[0]"))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})
