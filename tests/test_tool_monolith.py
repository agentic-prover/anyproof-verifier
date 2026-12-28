"""Monolith as a chosen method for OCaml: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import test_tool_crowbar as base
from ap.engine.toolplugins import monolith


@unittest.skipUnless(monolith.BACKEND.detect(), "Monolith is not installed")
class TestMonolith(base.Shared, unittest.TestCase):
    tool = monolith.BACKEND
    BREAK = (("let () =\n  Monolith.declare", "let () = exit 0\nlet () =\n  Monolith.declare"),
             ("let () =\n  Monolith.declare", "let () = failwith \"broken\"\nlet () =\n  Monolith.declare"),
             ('| "failed" -> Monolith.Invalid (fun _ -> Monolith.Print.int 0)', '| "failed" -> Monolith.Valid ()'),
             ('| "held" | "skip" -> Monolith.Valid ()', '| "held" | "skip" -> Monolith.Invalid (fun _ -> Monolith.Print.int 0)'),
             ("let ap_reference", "let does not compile"))

    def test_the_bytes_can_run_out(self):
        self.tool.BYTES = 600
        try:
            got = self.ask("biggest", ["len(xs) > 0"], ["result >= xs[0]"])
        finally:
            del self.tool.BYTES
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertLess(got["examples"], 200)                   # what was run is what is said
        self.assertIn("on %d distinct generated inputs" % got["examples"], got["reason"])


if __name__ == "__main__":
    unittest.main()
