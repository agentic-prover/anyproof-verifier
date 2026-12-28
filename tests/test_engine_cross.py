"""Cross-check of C safety verdicts against CBMC on random scalar functions.

Any function this engine calls safe that CBMC can break is a false proof.
Evidence for the C lowering and VC generation, not a proof of either.
"""
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import api, cross
from tests.test_engine_semantics import C_TYPES, gen

LOOPS = '''
int sum_to(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
int count(unsigned char n) { int s = 0; for (int i = 0; i < n; i++) s += 2; return s; }
unsigned wrap(unsigned n) { unsigned s = 1; while (n > 0) { s = s * 3u; n = n / 2u; } return s; }
int halve(int n) { int k = 0; while (n > 1) { n = n / 2; k++; } return k; }
int neg(int x) { return -x; }
int absdiff(int a, int b) { return a > b ? a - b : b - a; }
int shl(int a, int b) { if (b < 0 || b > 31) return 0; return a << b; }
int shl_ok(unsigned a, int b) { if (b < 0 || b > 31) return 0; return (int)((a << b) & 0x7fffffffu); }
int rem(int a, int b) { if (b == 0) return 0; return a % b; }
int rem_ok(int a, int b) { if (b == 0 || b == -1) return 0; return a % b; }
long widen(int a, int b) { return (long)a * b; }
int narrow(long a) { if (a > 1000 || a < -1000) return 0; return (int)a * 1000; }
'''


@unittest.skipUnless(cross.available(), "cbmc is not installed")
class CbmcCrossCheck(unittest.TestCase):
    def compare(self, text):
        report = api.verify_source(text, "c", {}, None, 4000)
        self.assertNotIn("error", report)
        cross.annotate(text, "c", report, unwind=6, timeout=40)
        tally = {}
        for f in report["functions"]:
            c = f.get("cross_check")
            if not c:
                tally["not eligible"] = tally.get("not eligible", 0) + 1
                continue
            key = "unavailable" if c["result"].startswith("unavailable") else c["result"]
            tally[key] = tally.get(key, 0) + 1
            self.assertNotEqual(c["result"], "disagrees", "%s: %s" % (f["name"], c.get("detail")))
        return tally

    def test_curated_loops_and_edges(self):
        tally = self.compare(LOOPS)
        self.assertGreaterEqual(tally.get("agrees", 0) + tally.get("no contradiction", 0), 10, tally)

    def test_random_expressions(self):
        rng = random.Random(20261226)
        funcs = []
        for k in range(120):
            ps = [(rng.choice(C_TYPES)[0], n) for n in "abc"]
            ret = rng.choice(C_TYPES)[0]
            funcs.append("%s f%d(%s) { return %s; }" % (
                ret, k, ", ".join("%s %s" % p for p in ps), gen(rng, list("abc"), 3, False)))
        tally = self.compare("\n".join(funcs) + "\n")
        print("\ncbmc cross-check:", tally)
        self.assertGreaterEqual(tally.get("agrees", 0), 80, tally)


if __name__ == "__main__":
    unittest.main()
