"""Prove the final contents of a single mutable list under explicit bounds."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, fill, kernel, planner, sequence, verified
from ap.core import Project
from ap.frontends import adapters


def fixture(mode):
    args, span = {"whole": ("", "len(values)"), "leading": ("stop: int, ", "stop"),
                  "interval": ("start: int, stop: int, ", "start, stop")}[mode]
    return (f"def fill(values: list[int], {args}value: int) -> None:\n"
            f"    for i in range({span}):\n        values[i] = value\n").encode()


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires Lean and CPython 3.12")
class FillTests(unittest.TestCase):
    def test_fill_regions(self):
        for mode in ("whole", "leading", "interval"):
            raw = fixture(mode)
            *_, rules, claim = fill.inspect_fill(raw, "fill")
            self.assertEqual(verified.infer(raw, "python", "fill", rules), claim)
            result = verified.prove(raw, "python", "fill", claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            self.assertEqual(result["end_to_end"], "not established")
            self.assertIn("fillSimulation", result["proof"]["theorem"])
            scope = {}
            exec(compile(raw, "<reviewed fixture>", "exec"), scope)
            for length in range(9):
                for lo in range(length+1) if mode == "interval" else (0,):
                    for hi in range(lo, length+1) if mode != "whole" else (length,):
                        args = {"whole": (), "leading": (hi,), "interval": (lo, hi)}[mode]
                        buf = list(range(length))
                        alias = buf
                        expected = buf.copy()
                        expected[lo:hi] = [-2**180] * (hi-lo)
                        self.assertIsNone(scope["fill"](buf, *args, -2**180))
                        self.assertEqual(alias, expected)
            with self.assertRaises(ValueError):
                verified.prove(raw.rstrip(), "python", "fill", claim, rules, replay=result)

    def test_fill_drift(self):
        raw = fixture("interval")
        parsed = fill.inspect_fill(raw, "fill")
        rules, claim = parsed[-2:]
        for bad in (rules[:-1], rules[::-1], [], [*rules[:-1], "stop <= len(values)"]):
            with self.assertRaises(ValueError):
                verified.prove(raw, "python", "fill", claim, bad)
        for bad in ("No side effects", claim.replace("< stop", "<= stop"), "result is None"):
            with self.assertRaises(ValueError):
                verified.prove(raw, "python", "fill", bad, rules)
        for old, new in [(b"start, stop", b"stop, start"), (b"[i]", b"[0]"),
                         (b"= value", b"= start"), (b"stop):", b"stop + 1):")]:
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                fill.inspect_fill(raw.replace(old, new), "fill")
        # Simulate an incorrect host proposal independently of the parser.
        for changed, conditions in [(raw.replace(b"[i]", b"[0]"), rules), (raw, rules[:-1])]:
            text, inventory = fill.module(changed, "fill", claim, conditions, parsed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text, inventory)
        text, inventory = fill.module(raw, "fill", claim, rules, parsed)
        for old in ("(60, 0)", "(140, 9)", "(124, 3)"):
            self.assertIn(old, text)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, "(9, 0)"), inventory)

    def test_fill_contract(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Project(Path(tmp).resolve(), adapters())
            name = "fill.py"
            path = db.root / name
            path.write_bytes(fixture("interval"))
            c, _ = contracts.refresh(db, name)
            proposal = sequence.suggestion(db, c)
            self.assertEqual(proposal["status"], "proposal_only")
            self.assertFalse(c["units"]["fill"]["clauses"])
            contracts.specify(db, name, "fill", requires=proposal["requires"], ensures=proposal["ensures"])
            args = db, name, "fill", proposal["ensures"][0]
            plan = planner.source_plan(*args)
            self.assertIsNotNone(plan)
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            current = contracts.load(db, name)
            self.assertEqual(contracts.state(current["units"]["fill"]), "checked")
            self.assertEqual(sequence.suggestion(db, current), {})
            path.write_bytes(fixture("interval").replace(b"[i]", b"[0]"))
            self.assertNotIn("saved_assurance", planner.source_plan(*args) or {})

    def test_fill_mcp(self):
        import asyncio
        import json
        from mcp import ClientSession, StdioServerParameters
        from mcp.client.stdio import stdio_client

        async def check(root):
            script = Path(__file__).resolve().parents[1] / "anyproof.py"
            params = StdioServerParameters(command=sys.executable, args=["-I", str(script), "mcp"],
                                           cwd=str(root), env={"CLAUDE_PROJECT_DIR": str(root)})
            async with stdio_client(params) as streams:
                async with ClientSession(*streams) as client:
                    await client.initialize()
                    response = await client.call_tool("contract", {"path": "fill.py"})
                    self.assertFalse(response.isError)
                    info = json.loads(response.content[0].text)
                    self.assertEqual(info["intent_examples"]["effects"], [])
                    self.assertEqual(info["inferred_traversal"]["status"], "proposal_only")
                    self.assertIn("old(values)", info["inferred_traversal"]["ensures"][0])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "fill.py").write_bytes(fixture("interval"))
            asyncio.run(check(root))
