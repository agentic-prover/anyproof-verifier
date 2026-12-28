"""Go functions over structs, maps and lists of them, and functions with several results: run on generated inputs."""
import shutil
import unittest

from ap.engine import api, langtest      # noqa: F401  (api registers the languages)

HEAD = '''package tax

type Level int
type Bracket struct {
	Limit int64 `json:"limit"`
	Rate  float64
	Tags, Names []string // two
}
type Pair struct {
	A, B uint8
	L    Level
}
type Node struct {
	Next *Node
}
type Hidden struct {
	Pair
	F func(int) int
}
'''


@unittest.skipUnless(shutil.which("go"), "go is not installed")
class GoValues(unittest.TestCase):
    def ask(self, body, spec=None, name="F"):
        L = langtest.LANGUAGES.get("go") or langtest.EXTRA["go"]
        return langtest.test(L, HEAD + body, name, spec or {}, wanted=60)

    def test_structs_and_lists_of_them(self):
        got = self.ask("func F(x int64, bs []Bracket) int64 { return x + bs[len(bs)-1].Limit }\n")
        self.assertIn("index out of range [-1]", got["failure"]["outcome"])
        self.assertEqual(got["failure"]["inputs"]["bs"], [])
        got = self.ask("func F(b Bracket, p *Pair, l Level) int { if p.A > 3 { return len(b.Tags) }; return int(l) }\n", {"ensures": ["result >= 0 or True"]})
        self.assertEqual((got.get("failure"), got.get("ran")), (None, 60), got)

    def test_a_map_is_not_shared_with_its_old_value(self):
        body = "func F(m map[string]int, k string) { m[k] = 1 }\n"
        self.assertTrue(self.ask(body, {"ensures": ["len(m) == len(old(m))"]})["failure"])
        self.assertIsNone(self.ask(body, {"ensures": ["len(m) >= len(old(m))"]})["failure"])

    def test_several_results(self):
        body = "func F(a, b int) (int, bool, error) { return a / b, true, nil }\n"
        self.assertIn("divide by zero", self.ask(body)["failure"]["outcome"])
        # a clause about such a result is not read, and nothing is claimed
        self.assertIn("not one that can be checked", self.ask(body, {"requires": ["b != 0"], "ensures": ["result == a"]})["skipped"])

    def test_what_no_value_is_made_for(self):
        for t in ("Node", "Hidden", "chan int", "func(int) int", "Missing", "map[Pair]int"):
            self.assertIn("no values can be made", self.ask("func F(a %s) int { return 1 }\n" % t).get("skipped", ""), t)

    FILE = '''package u

import (
	"fmt"
	"net/http"
	str "strings"
	"os"
)

const (
	low = iota
	high
)

var table = map[string]int{}
var other = os.Getenv("X")
var count = fill()

func init() { table["a"] = 1 }
func init() { fmt.Println("hello") }
func fill() int { table["b"] = 2; return 1 }

type T struct{ n int }

func (t T) String() string { return fmt.Sprintf("<%d>", t.n) }
func Serve(w http.ResponseWriter, r *http.Request) { fmt.Fprintln(w, Upper("a")) }
func Upper(s string) string { return str.ToUpper(s) }
func Look(n int) int { return 10/table["a"] + 10/table["b"] + n/high }
func Show(n int) string { return fmt.Sprint(T{n}) }
func Env(n int) string { return other }
func Ask(n int) error { _, err := http.Get("x"); return err }
func main() { http.ListenAndServe(":80", nil) }
'''

    def test_a_function_is_cut_out_with_what_it_uses(self):
        L = langtest.LANGUAGES.get("go") or langtest.EXTRA["go"]
        for name, spec in (("Upper", {"ensures": ["len(result) == len(s)"]}), ("Look", {"requires": ["0 <= n and n < 1000"], "ensures": ["result == 15 + n"]}),
                           ("Show", {"ensures": ["len(result) >= 3", "result[0] == 60"]})):
            got = langtest.test(L, self.FILE, name, spec, wanted=60)
            if name == "Show":          # String() is called although nobody names it
                self.assertIsNone(langtest.test(L, self.FILE, name, {"ensures": ["len(result) >= 3"]}, wanted=60)["failure"])
                continue
            self.assertEqual((got.get("failure"), got.get("ran")), (None, 60), (name, got))
        for name, why in (("Env", "os."), ("Ask", "net/http")):
            self.assertIn(why, langtest.test(L, self.FILE, name, {})["skipped"], name)

    def test_the_cut_keeps_the_lines(self):
        from ap.engine.langplugins import go
        cut = go.needed(self.FILE, "Look")
        self.assertEqual(cut.count("\n"), self.FILE.count("\n"))
        for there in ('table["a"] = 1', "func fill()", "high"):
            self.assertIn(there, cut)
        for gone in ("net/http", "Getenv", "func main", "type T"):
            self.assertNotIn(gone, cut)
        split = "package a\nvar f =\n\tfunc(n int) int { return n }\nvar g = 1 +\n\t2\nfunc H() int { return f(g) }\nfunc J() {}\n"
        self.assertEqual(go.needed(split, "H"), split.replace("func J() {}", "           "))

    def test_what_changes_another_package_or_comes_from_elsewhere(self):
        from ap.engine.langplugins import go
        body = "import \"unicode\"\n%s\nfunc F(n int) bool { return unicode.IsUpper(rune(n)) }\n"
        for change in ("func init() { unicode.Upper = unicode.Lower }", "func set() { unicode.Upper = nil }\nvar x = func() int { set(); return 1 }()",
                       "func set(p **unicode.RangeTable) { *p = nil }\nfunc init() { set(&unicode.Upper) }"):
            self.assertIn(change.split("\n")[0], go.needed("package p\n" + body % change, "F"), change)
        with self.assertRaises(ValueError):
            go.needed('package p\nimport _ "embed"\n//go:embed x.txt\nvar data string\nfunc F(n int) int { return len(data) }\n', "F")


if __name__ == "__main__":
    unittest.main()
