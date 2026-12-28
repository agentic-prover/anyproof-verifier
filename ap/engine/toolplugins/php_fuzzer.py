"""PHP-Fuzzer (github.com/nikic/PHP-Fuzzer): coverage-guided fuzzing for PHP. A test, never a proof.

Two php processes. The first runs PHP-Fuzzer's own instrumenter over the user's file and writes the file with its branch
counters in it; it only reads the text and runs nothing of it. The second is the program of the PHP language plug-in,
unchanged but for its last part, as for Eris (eris.py): the instrumented file loaded once, the exact evaluation of the
clauses, and the one function that runs a case and judges it. PHP-Fuzzer's loop makes the inputs: its bytes are decoded to
values of the declared parameter types, and an input that reaches a new branch is kept and changed further. PHP runs with
the plug-in's own settings (no files, no processes), so the loop keeps its corpus in memory only.

PHP-Fuzzer follows branches and not comparisons; the literals of the file are given to the decoder for that reason. A failing
input is made smaller here (PHP-Fuzzer's own command for it needs one process more and changes bytes, not values). The seed
is fixed. Running out of memory in a call is a failure, as in the plug-in; its input is written before php ends.
"""
import json
import os
import re
import tempfile

from .. import backends, langtest, procs
from ..langplugins import php as plug
from . import eris

FILES = ("Util.php FuzzerException.php FuzzingContext.php CorpusEntry.php Corpus.php Mutation/RNG.php Mutation/Dictionary.php "
         "Mutation/Mutator.php Config.php Fuzzer.php").split()

INSTRUMENT = r"""<?php
declare(strict_types=1);
\spl_autoload_register(static function (string $c): void {
    foreach (@ROOTS@ as $space => $dir) {
        if (\str_starts_with($c, $space)) require_once $dir . \str_replace('\\', '/', \substr($c, \strlen($space))) . '.php';
    }
});
$tool = new \PhpFuzzer\Instrumentation\Instrumentor(\PhpFuzzer\FuzzingContext::class, \PhpParser\PhpVersion::getHostVersion());
echo $tool->instrument(\file_get_contents(__DIR__ . '/plain_src.php'), new \PhpFuzzer\Instrumentation\FileInfo());
\fwrite(\STDERR, 'instrumented');
"""

# in the namespace of PHP-Fuzzer, so that its loop calls these in place of PHP's own: nothing is written
MEMORY = """<?php
declare(strict_types=1);
namespace PhpFuzzer;
function file_put_contents(string $path, string $text): int { return \\strlen($text); }
function unlink(string $path): bool { return true; }
"""

TAIL = r"""
/** The bytes of PHP-Fuzzer as values. */
final class ApBytes
{
    private int $at = 0;
    public function __construct(private string $b) {}
    public function byte(): int { return $this->at < \strlen($this->b) ? \ord($this->b[$this->at++]) : 0; }
    public function below(int $n): int { return $n <= 256 ? $this->byte() % $n : ($this->byte() << 8 | $this->byte()) % $n; }
    public function whole(int $bytes): int { $v = 0; while ($bytes-- > 0) $v = $v << 8 | $this->byte(); return $v; }
    public function int(): int
    {
        $pool = [@INTS@]; $how = $this->below(8);
        if ($how < 3) return $this->below(21) - 10;
        if ($how < 5) return $pool[$this->below(\count($pool))];
        if (!@WIDE@ || $how === 5) return $this->below(2001) - 1000;
        return $how === 6 ? $this->whole(4) - 2147483648 : $this->whole(8);
    }
    public function bool(): bool { return $this->below(2) === 1; }
    public function float(): float
    {
        if ($this->below(3) < 2) return $this->int() / 8;
        $d = \unpack('E', \pack('J', $this->whole(8)))[1];
        return \is_finite($d) ? $d : 0.0;
    }
    public function str(): string
    {
        $pool = [@WORDS@]; $how = $this->below(8); $s = '';
        if ($how < 2) return $pool[$this->below(\count($pool))];
        for ($n = $this->below(13); $n > 0; $n--) $s .= $how === 2 ? ["\n", "\t", "\0", "\u{e9}", "\u{20ac}", '0', ' ', "\\"][$this->below(8)] : \chr($this->below(95) + 32);
        return $s;
    }
    public function list(\Closure $of): array { $r = []; for ($n = $this->below(9); $n > 0; $n--) $r[] = $of($this); return $r; }
}

final class ApQ
{
    public static string $now = '';
    public static bool $over = false;

    public static function say(int $ran): void
    {
        $f = H::$fail;
        \fwrite(\STDERR, '@BAD@' . \json_encode(['ran' => $ran, 'clause' => $f['clause'], 'outcome' => $f['outcome']],
            \JSON_INVALID_UTF8_SUBSTITUTE | \JSON_PARTIAL_OUTPUT_ON_ERROR) . "\t" . self::$now . "\n");
    }
    /** Values one step smaller than x. */
    public static function less(mixed $x): array
    {
        if (\is_int($x)) return $x === 0 ? [] : \array_values(\array_unique([0, \intdiv($x, 2), $x > 0 ? $x - 1 : $x + 1]));
        if (\is_float($x)) return $x == 0.0 ? [] : [0.0, 1.0 * \floor($x / 2)];
        if (\is_bool($x)) return $x ? [false] : [];
        $out = [];
        if (\is_string($x)) {
            if (\preg_match('/[\x80-\xff]/', $x) === 1) return [''];
            for ($i = 0; $i < \strlen($x); $i++) $out[] = \substr($x, 0, $i) . \substr($x, $i + 1);
            return $out;
        }
        foreach ($x as $i => $_) { $y = $x; \array_splice($y, $i, 1); $out[] = $y; }
        foreach ($x as $i => $v) foreach (self::less($v) as $w) { $y = $x; $y[$i] = $w; $out[] = $y; }
        return $out;
    }
}

(static function (): void {
    \mt_srand(@SEED@);
    $seen = []; $start = \hrtime(true); $ran = 0;
    $set = static function (string $name, mixed $value) use (&$tool): void {
        (new \ReflectionProperty(\PhpFuzzer\Fuzzer::class, $name))->setValue($tool, $value);
    };
    $judge = static function (array $v): bool {
        H::$fail = null;
        ApQ::$now = \json_encode($v, \JSON_PRESERVE_ZERO_FRACTION | \JSON_THROW_ON_ERROR);
        ap_one(0, $v);
        return H::$fail === null;
    };
    \ob_start(static fn (string $s): string => '', 4096);
    try {
        $tool = (new \ReflectionClass(\PhpFuzzer\Fuzzer::class))->newInstanceWithoutConstructor();
        $config = new \PhpFuzzer\Config();
        $config->setMaxLen(96);
        $config->setTarget(static function (string $bytes) use (&$seen, &$ran, $start, $set, $judge): void {
            if (ApQ::$over) return;
            if (\count($seen) >= @WANTED@ || \hrtime(true) - $start > @SECONDS@ * 1000000000) { ApQ::$over = true; $set('maxRuns', 0); return; }
            $p = new ApBytes($bytes);
            $v = [@GENS@];
            $before = H::$ran;
            if ($judge($v)) {
                if (H::$ran > $before) $seen[\md5(ApQ::$now, true)] = true;
                return;
            }
            ApQ::$over = true; $ran = $before;
            ApQ::say($ran);
            for ($end = \hrtime(true) + 5000000000, $on = true; $on && \hrtime(true) < $end;) {
                $on = false;
                foreach ($v as $i => $x) foreach (ApQ::less($x) as $y) {
                    $w = $v; $w[$i] = $y;
                    if ($judge($w)) continue;
                    ApQ::say($ran);
                    $v = $w; $on = true;
                    continue 3;
                }
            }
            throw new \Error('contract');
        });
        $rng = new \PhpFuzzer\Mutation\RNG();
        $mutator = new \PhpFuzzer\Mutation\Mutator($rng, $config->dictionary);
        if (!\extension_loaded('ctype')) {         // one of its eleven mutations needs it
            (new \ReflectionProperty($mutator, 'mutators'))->setValue($mutator, \array_values(\array_filter(
                $mutator->getMutators(), static fn (array $m): bool => $m[1] !== 'mutateChangeASCIIInt')));
        }
        foreach (['corpusDir' => __DIR__ . '/corpus', 'outputDir' => __DIR__, 'rng' => $rng, 'config' => $config, 'corpus' => new \PhpFuzzer\Corpus(),
                  'mutator' => $mutator, 'maxCrashes' => 1, 'timeout' => 0,
                  'lenControlFactor' => 5] as $name => $value) $set($name, $value);
        $tool->fuzz();
    } catch (\Throwable $e) {
        H::stop(6, 'PHP-Fuzzer ended with ' . \get_class($e) . ': ' . $e->getMessage());
    }
    if (!ApQ::$over) H::stop(6, 'PHP-Fuzzer ended before it was asked to');
    H::$done = true;
    while (\ob_get_level() > 0) \ob_end_clean();
    \fwrite(\STDOUT, "\n" . \json_encode(['distinct' => \count($seen), 'ran' => H::$ran, 'declined' => H::$declined,
        'held' => H::$held]) . "\n");
})();
"""

# runs before the plug-in's own shutdown function, which knows the failure but not the input
ENDED = r"""
\register_shutdown_function(static function (): void {
    if (H::$done || !H::$in) return;
    H::$spare = null;
    $m = (string)(\error_get_last()['message'] ?? '');
    if (!\str_starts_with($m, 'Allowed memory size')) return;
    H::$fail = ['clause' => -1, 'outcome' => 'fatal error in the call: ' . \explode("\n", $m)[0]];
    ApQ::say(H::$ran);
});
"""


class PhpFuzzer(eris.Eris):
    name, langs, method, adapter = "php-fuzzer", ("php",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: PHP-Fuzzer's bytes decoded to values of the declared parameter types (finite floats, strings of "
             "at most 12 characters, lists of at most 8 elements), guided by the branches of the function, which runs with "
             "PHP-Fuzzer's counters written into it; the requires clauses used as a filter, and the clauses evaluated with exact "
             "integers by AnyProof's PHP harness; a passing run says nothing about other inputs")
    install = ("php 8.1 or later with the tokenizer extension, and the Packagist packages nikic/php-fuzzer and nikic/php-parser "
               "unpacked in $ANYPROOF_TOOLS/php-fuzzer/php-fuzzer and /php-parser")
    SEED, WANTED, SECONDS = 20261228, 20000, 15

    def folder(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            d = os.path.realpath(os.path.join(base, "php-fuzzer"))
            if all(os.path.isfile(os.path.join(d, "php-fuzzer", "src", f)) for f in FILES) and os.path.isfile(
                    os.path.join(d, "php-parser", "lib", "PhpParser", "ParserFactory.php")):
                return d
        return None

    def php(self):
        """The command of a php that has the tokenizer: built in, as a shared extension of its own, or the one beside the tool."""
        exe, d = backends.find_tool("php"), self.folder()
        if not exe or not d:
            return None
        for more in ([], ["-d", "extension=tokenizer"], ["-d", "extension=" + os.path.join(d, "tokenizer", "tokenizer.so")]):
            try:
                r = procs.run([exe, "-n", "-d", "display_errors=0"] + more + ["-r", "echo class_exists('PhpToken') ? 'yes' : 'no';"], 20)
            except Exception:
                return None
            if r.returncode == 0 and r.stdout.strip() == "yes":
                return [exe, "-n", "-d", "display_errors=stderr"] + more
        return None

    def detect(self):
        if not self.php():
            return None
        try:
            with open(os.path.join(self.folder(), "VERSION"), encoding="utf-8") as fh:
                version = fh.read().strip()[:20]
        except OSError:
            version = "(version not recorded)"
        return "PHP-Fuzzer %s with %s" % (version, " ".join((backends._version([backends.find_tool("php"), "--version"]) or "php").split()[:2]))

    def generator(self, kind, pool=()):
        if kind.startswith("list"):
            return "$p->list(static fn (ApBytes $p) => %s)" % self.generator(kind[5:])
        return "$p->%s()" % kind

    def program(self, text, func, spec, wanted, seconds=SECONDS):
        """(the harness text, the function, whether integers are kept small), or None when the contract cannot be stated exactly."""
        L = plug.LANGUAGE
        if spec.get("raises") or re.search(r"(?i)\bPhp(?:Fuzzer|Parser)\b", text) or any(re.search(p, text, re.M) for p in L.refuse):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        kinds = [L.kind(t) if t else None for _, t in fn["params"]] if fn else []
        params = [p for p, _ in fn["params"]] if fn else []
        if not kinds or None in kinds or len(set(params)) != len(params):
            return None
        found = {int(x) for x in re.findall(r"(?<![\w.$])\d{1,18}(?![\w.])", text)}
        pool = sorted({v + k for v in found for k in (-1, 0, 1)} | {-v for v in found} | {0, 1, -1}, key=abs)[:200]
        wide = bool(langtest.at_the_limits(L, text, dict(fn, params=[(p, "int") for p in params]), ["int"] * len(params), self.SEED, 1))
        if wide:
            pool = [2 ** 31 - 1, 2 ** 31, -2 ** 31, 2 ** 63 - 1, -2 ** 63] + pool
        else:
            pool = [v for v in pool if abs(v) < 10 ** 6]
        words = ["", " ", "a", "0", "a b", "Zz"] + sorted({w for w in re.findall(r"'([ -&(-\[\]-~]{1,40})'|\"([ !#%-\[\]-~]{1,40})\"", text) for w in w if w})[:100]
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            unit = L.harness(text, fn, [], kinds, req, ens)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        cut, mark = unit.rfind(eris.FAILED_AT), "\n\\set_error_handler([H::class, 'handler']);\n"
        if cut < 0 or unit.count(mark) != 1:
            return None
        table = {"SEED": self.SEED, "WANTED": wanted, "SECONDS": seconds, "BAD": eris.BAD, "WIDE": "true" if wide else "false",
                 "GENS": ", ".join(self.generator(k) for k in kinds), "INTS": ", ".join(plug.value(v, "int") for v in pool),
                 "WORDS": ", ".join(plug.php_string(w) for w in words)}
        tail = re.sub(r"@([A-Z]+)@", lambda m: str(table[m.group(1)]), TAIL)
        src = os.path.join(self.folder(), "php-fuzzer", "src")
        load = "\nforeach (%s as $ap_f) require_once $ap_f;\nunset($ap_f);\n" % (
            "[__DIR__ . '/memory.php', %s]" % ", ".join(plug.php_string(os.path.join(src, f)) for f in FILES))
        return unit[:cut].replace(mark, load + ENDED + mark) + tail, fn, not wide and any("int" in k for k in kinds)

    def check(self, text, lang, func, spec, options):
        if lang != "php" or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        php = self.php()
        if not php:
            return None
        wanted, seconds = int(options.get("cases") or self.WANTED), int(options.get("seconds") or self.SECONDS)
        made = self.program(text, func, spec, wanted, seconds)
        if made is None:
            return None                 # never check a different claim from the one written
        L = plug.LANGUAGE
        failed = lambda why: {"status": "inconclusive", "reason": "PHP-Fuzzer: %s" % why[:300]}
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            path, tool = os.path.join(d, L.file), self.folder()
            roots = {"PhpFuzzer\\": os.path.join(tool, "php-fuzzer", "src") + "/", "PhpParser\\": os.path.join(tool, "php-parser", "lib", "PhpParser") + "/"}
            table = "[%s]" % ", ".join("%s => %s" % (plug.php_string(k), plug.php_string(v)) for k, v in roots.items())
            os.mkdir(os.path.join(d, "corpus"))
            for name, body in ((path, made[0]), (os.path.join(d, "memory.php"), MEMORY),
                               (os.path.join(d, "instrument.php"), INSTRUMENT.replace("@ROOTS@", table))):
                with open(name, "w", encoding="utf-8") as fh:
                    fh.write(body)
            (argv, _), = L.command(path, d)
            source = os.path.join(d, "unit_src.php")            # written by the call above: the user's file as it is
            os.rename(source, os.path.join(d, "plain_src.php"))
            env = L.environment(d)
            try:
                r = procs.run(php + ["-d", "memory_limit=256M", os.path.join(d, "instrument.php")], 60, d, env)
                if r.returncode != 0 or r.stderr != "instrumented" or "PhpFuzzer\\FuzzingContext::" not in r.stdout:
                    return failed("the file could not be instrumented: %s" % ((r.stderr.strip().split("\n") or [""])[0] or "no branch counter was written"))
                if r.stdout.count("\n") != text.count("\n") + (not text.endswith("\n")):
                    return failed("the instrumented file does not have the lines of the file")
                with open(source, "w", encoding="utf-8") as fh:
                    fh.write(r.stdout)
                argv = [a + os.pathsep + tool if a.startswith("open_basedir=") else a for a in argv]
                r = procs.run(argv, seconds + 60, d, env)
            except Exception as e:
                return failed("could not run: %s" % str(e)[:140] if not hasattr(e, "timeout") else "the run did not finish in time")
        got = self.verdict(r.stdout, r.stderr, r.returncode, made[1], spec, wanted)
        got["reason"] = self.words(got.get("reason", ""), made[2])
        for f in got.get("failures", ()):
            f["reason"] = self.words(f["reason"], False)
        return {k: v for k, v in got.items() if k != "reason" or v}

    @staticmethod
    def words(reason, small):
        reason = reason.replace("Eris", "PHP-Fuzzer").replace("and shrunk by it", "and made smaller")
        if small and "not a proof" in reason:
            reason += "; integers were constants of the file below a million or between -1000 and 1000, because the function has a loop or calls itself"
        return reason


BACKEND = PhpFuzzer()
