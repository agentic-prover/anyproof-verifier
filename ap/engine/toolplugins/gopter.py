"""gopter (github.com/leanovate/gopter): property-based testing with shrinking, for Go. A test, never a proof.

The test program is the one of testing_quick.py, with gopter's generators and `prop.ForAll` in place of `quick.Check`. gopter
shrinks a failing input, one argument after the other; the last failing input it runs is the smallest it reached.

Integers are gopter's own over the whole type, small ones, literals of the file and the ends of the type, with gopter's
shrinker for all of them (a mix made with its `OneGenOf` would shrink by the rules of whichever part made the first element
of a list, and drop lists that mix two parts). Strings are gopter's `AnyString` or short ASCII ones.

The module is taken from the folder it was installed in; nothing is fetched. Its go.mod names goconvey, which only its own
tests use: an empty local module stands in for it. The seed is fixed.
"""
import json
import os

from .. import backends
from . import testing_quick

DRIVE = r"""func ap_gp_gen[T any](shrink ap_gopter.Shrinker, make func(p *ap_gopter.GenParameters, r *ap_gp_rand.Rand) T) ap_gopter.Gen {
	return func(p *ap_gopter.GenParameters) *ap_gopter.GenResult {
		return ap_gopter.NewGenResult(make(p, p.Rng), shrink)
	}
}

func ap_gp_any[T any](g ap_gopter.Gen, p *ap_gopter.GenParameters) T {
	for i := 0; i < 1000; i++ {
		if v, ok := g(p).Retrieve(); ok {
			return v.(T)
		}
	}
	panic("gopter makes no value of this type")
}

var _ = ap_gp_any[int64]

func TestContract(t *ap_gp_testing.T) {
	ap_p := ap_gopter.DefaultTestParametersWithSeed(%(seed)d)
	ap_p.MinSuccessfulTests = %(tries)d
	ap_p.MaxSize = 13
	ap_r := ap_prop.ForAll(ap_gp_one%(gens)s).Check(ap_p)
	if ap_r.Passed() != (ap_gp_out.Failure == nil) || ap_r.Error != nil {
		ap_gp_out.Trouble = ap_gp_fmt.Sprint("the library and the test program do not agree on whether a call failed: ", ap_r.Status, " ", ap_r.Error)
	}
}
"""


class Gopter(testing_quick.TestingQuick):
    name = "gopter"
    trust = ("generated inputs only: gopter's generators for the parameter types mixed with small and extreme values, the requires "
             "clauses used as a filter, and the contract as printed in Go by AnyProof, with integers in clauses as checked "
             "64-bit values; a passing run says nothing about other inputs")
    install = "the Go toolchain, and the module github.com/leanovate/gopter (go mod download) copied to ~/.anyproof/tools/gopter/src"
    TOOL, SHRUNK = "gopter", " and shrunk by it"
    IMPORTS = ('\tap_gopter "github.com/leanovate/gopter"\n\tap_gen "github.com/leanovate/gopter/gen"\n'
               '\tap_prop "github.com/leanovate/gopter/prop"\n')
    DRIVE = DRIVE
    ANY = {"int": "func() int64 { return ap_gp_any[int64](ap_gen.Int64(), p) }",
           "str": "func() string { return ap_gp_any[string](ap_gen.AnyString(), p) }",
           "bool": "ap_gp_any[bool](ap_gen.Bool(), p)", "float": "ap_gp_any[float64](ap_gen.Float64(), p)"}
    SHRINK = {"int": ("int64", "ap_gen.Int64Shrinker"), "bool": ("bool", "ap_gopter.NoShrinker"), "str": ("string", "ap_gen.StringShrinker"),
              "float": ("float64", "ap_gen.Float64Shrinker"), "list:int": ("[]int64", "ap_gen.SliceShrinker(ap_gen.Int64Shrinker)")}

    def source(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            d = os.path.join(base, "gopter", "src")
            if os.path.exists(os.path.join(d, "gen", "slice_shrink.go")) and os.path.exists(os.path.join(d, "go.mod")):
                return d
        return None

    def detect(self):
        d, go = self.source(), super().detect()
        if not d or not go:
            return None
        try:
            with open(os.path.join(os.path.dirname(d), "VERSION"), encoding="utf-8") as fh:
                return "gopter %s with %s" % (fh.read().strip()[:20], go)
        except OSError:
            return "gopter (version not recorded) with %s" % go

    def generator(self, i, t, k, wide, pool):
        kind, shrinker = self.SHRINK[k]
        return ",\n\t\tap_gp_gen(%s, func(p *ap_gopter.GenParameters, r *ap_gp_rand.Rand) %s { return %s })" % (
            shrinker, kind, self.value(t, k, wide, pool))

    def module(self, folder):
        os.mkdir(os.path.join(folder, "goconvey"))
        with open(os.path.join(folder, "goconvey", "go.mod"), "w", encoding="utf-8") as fh:
            fh.write("module github.com/smartystreets/goconvey\n\ngo 1.12\n")
        return ("module ap_unit\n\ngo 1.23\n\nrequire github.com/leanovate/gopter v0.0.0\n\nrequire github.com/smartystreets/goconvey "
                "v1.8.1 // indirect\n\nreplace github.com/leanovate/gopter => %s\n\nreplace github.com/smartystreets/goconvey => ./goconvey\n"
                % json.dumps(self.source()))


BACKEND = Gopter()
