"""Eris (github.com/giorgiosironi/eris): property-based testing with shrinking, for PHP. A test, never a proof.

The program is the one of the PHP language plug-in, unchanged but for its last part: the user's file, loaded once, the
exact evaluation of the clauses, and the one function that runs a case and judges it. Where the plug-in walks a table of
cases, Eris's quantifier makes the arguments here and shrinks a failing input. So a clause, a warning, an exception and a
refused file mean here what they mean to the plug-in. PHP runs with the plug-in's own settings (no files, no processes).

Integers are Eris's own small ones, literals of the file and, unless the function has a loop or calls itself, the ends of
the 32-bit and 64-bit ranges. Eris shrinks only what fails with PHPUnit's AssertionFailedError; an empty class of that name
is defined, PHPUnit itself is not used. The seed is fixed.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import php as plug

BAD, FAILED_AT = "AP-ERIS ", "\n(static function (): void {\n    $cases = ["

# the files of Eris that are used, each after those it needs
FILES = ("Generator.php Generator/functions.php Generator/GeneratedValue.php Generator/GeneratedValueSingle.php "
         "Generator/GeneratedValueOptions.php Generator/SkipValueException.php Generator/ConstantGenerator.php "
         "Generator/IntegerGenerator.php Generator/BooleanGenerator.php Generator/FloatGenerator.php "
         "Generator/StringGenerator.php Generator/ElementsGenerator.php Generator/VectorGenerator.php "
         "Generator/SequenceGenerator.php Generator/TupleGenerator.php Generator/FrequencyGenerator.php Generators.php "
         "Antecedent.php Listener.php Random/Source.php Random/MtRandSource.php Random/RandomRange.php Shrinker.php "
         "Shrinker/TimeLimit.php Shrinker/NoTimeLimit.php Shrinker/FixedTimeLimit.php Shrinker/Multiple.php "
         "Shrinker/ShrinkerFactory.php Quantifier/Evaluation.php Quantifier/Size.php Quantifier/TerminationCondition.php "
         "Quantifier/ForAll.php").split()

STUB = "<?php\nnamespace PHPUnit\\Framework;\nclass AssertionFailedError extends \\Exception {}\n"

TAIL = r"""
final class ApQ { public static string $now = ''; }

(static function (): void {
    \mt_srand(@SEED@);
    $seen = []; $fail = null; $ran = 0;
    $all = new \Eris\Quantifier\ForAll([@GENS@], @TRIES@, new \Eris\Shrinker\ShrinkerFactory(['timeLimit' => 5]), 'multiple',
        new \Eris\Random\RandomRange(new \Eris\Random\MtRandSource()));
    try {
        $all->withMaxSize(@SIZE@)->then(static function (mixed ...$v) use (&$seen, &$fail, &$ran): void {
            if ($fail === null && \count($seen) >= @WANTED@) return;
            H::$fail = null;
            ApQ::$now = \json_encode($v, \JSON_PRESERVE_ZERO_FRACTION | \JSON_THROW_ON_ERROR);
            $before = H::$ran;
            ap_one(0, $v);
            if (H::$fail !== null) {
                if ($fail === null) $ran = $before;
                $fail = H::$fail;
                \fwrite(\STDERR, '@BAD@' . \json_encode(['ran' => $ran, 'clause' => $fail['clause'], 'outcome' => $fail['outcome']],
                    \JSON_INVALID_UTF8_SUBSTITUTE | \JSON_PARTIAL_OUTPUT_ON_ERROR) . "\t" . ApQ::$now . "\n");
                throw new \PHPUnit\Framework\AssertionFailedError('contract');
            }
            if (H::$ran > $before) $seen[ApQ::$now] = true;
        });
    } catch (\Throwable $e) {
        if ($fail === null) H::stop(6, 'Eris ended with ' . \get_class($e) . ': ' . $e->getMessage());
    }
    H::$done = true;
    while (\ob_get_level() > 0) \ob_end_clean();
    \fwrite(\STDOUT, "\n" . \json_encode(['distinct' => \count($seen), 'ran' => H::$ran, 'declined' => H::$declined,
        'held' => H::$held]) . "\n");
})();
"""


class Eris(backends.Backend):
    name, langs, method, adapter = "eris", ("php",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: Eris's generators for the parameter types, the requires clauses used as a filter, and the "
             "clauses evaluated with exact integers by AnyProof's PHP harness; a passing run says nothing about other inputs")
    install = "php 8.1 or later, and Eris (packagist giorgiosironi/eris) unpacked so that ~/.anyproof/tools/eris/lib/Generators.php exists"
    SEED, WANTED, SIZE, SECONDS = 20261228, 200, 30, 60

    def source(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            d = os.path.join(base, "eris", "lib")
            if all(os.path.exists(os.path.join(d, f)) for f in FILES):
                return d
        return None

    def detect(self):
        d, exe = self.source(), backends.find_tool("php")
        if not d or not exe:
            return None
        php = backends._version([exe, "--version"])
        try:
            with open(os.path.join(os.path.dirname(d), "VERSION"), encoding="utf-8") as fh:
                version = fh.read().strip()[:20]
        except OSError:
            version = "(version not recorded)"
        return php and "Eris %s with %s" % (version, " ".join(php.split()[:2]))

    def generator(self, kind, pool):
        new = "new \\Eris\\Generator\\"
        if kind == "bool":
            return new + "BooleanGenerator()"
        if kind == "int":
            return new + "FrequencyGenerator([[3, %sIntegerGenerator()], [1, \\Eris\\Generator\\ElementsGenerator::fromArray([%s])]])" % (
                new, ", ".join(plug.value(v, "int") for v in pool))
        if kind == "float":
            return new + "FrequencyGenerator([[3, %sFloatGenerator()], [1, \\Eris\\Generator\\ElementsGenerator::fromArray([0.0, 1.0, -1.0, 0.5, 2.5])]])" % new
        if kind == "str":
            return new + "FrequencyGenerator([[3, %sStringGenerator()], [1, \\Eris\\Generator\\ElementsGenerator::fromArray(['', ' ', 'a', '0', 'a b', 'Zz'])]])" % new
        return new + "SequenceGenerator(%s)" % self.generator(kind[5:], pool)

    def program(self, text, func, spec, wanted):
        """(the harness text, the function), or None when the contract cannot be stated exactly."""
        L = plug.LANGUAGE
        if spec.get("raises") or any(re.search(p, text, re.M) for p in L.refuse):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        kinds = [L.kind(t) if t else None for _, t in fn["params"]] if fn else []
        params = [p for p, _ in fn["params"]] if fn else []
        if not kinds or None in kinds or len(set(params)) != len(params):
            return None
        found = {int(x) for x in re.findall(r"(?<![\w.$])\d{1,18}(?![\w.])", text)}
        pool = sorted({v + k for v in found for k in (-1, 0, 1)} | {0, 1, -1}, key=abs)[:60]
        if langtest.at_the_limits(L, text, dict(fn, params=[(p, "int") for p in params]), ["int"] * len(params), self.SEED, 1):
            pool += [2 ** 31 - 1, 2 ** 31, -2 ** 31, 2 ** 63 - 1, -2 ** 63]
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            unit = L.harness(text, fn, [], kinds, req, ens)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        cut = unit.rfind(FAILED_AT)
        if cut < 0 or unit.count("\n\\set_error_handler([H::class, 'handler']);\n") != 1:
            return None
        table = {"SEED": self.SEED, "GENS": ", ".join(self.generator(k, pool) for k in kinds), "TRIES": wanted * 6,
                 "WANTED": wanted, "SIZE": self.SIZE, "BAD": BAD}
        tail = re.sub(r"@([A-Z]+)@", lambda m: str(table[m.group(1)]), TAIL)
        load = "\nforeach (%s as $ap_f) require_once $ap_f;\nunset($ap_f);\n" % (
            "[__DIR__ . '/phpunit_stub.php', %s]" % ", ".join(plug.php_string(os.path.join(os.path.realpath(self.source()), f)) for f in FILES))
        mark = "\n\\set_error_handler([H::class, 'handler']);\n"
        return unit[:cut].replace(mark, load + mark) + tail, fn

    def check(self, text, lang, func, spec, options):
        if lang != "php" or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        wanted = int(options.get("cases") or self.WANTED)
        made = self.program(text, func, spec, wanted)
        if made is None:
            return None                 # never check a different claim from the one written
        L = plug.LANGUAGE
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            path = os.path.join(d, L.file)
            for name, body in ((path, made[0]), (os.path.join(d, "phpunit_stub.php"), STUB)):
                with open(name, "w", encoding="utf-8") as fh:
                    fh.write(body)
            (argv, _), = L.command(path, d)
            argv = [a + os.pathsep + os.path.realpath(self.source()) if a.startswith("open_basedir=") else a for a in argv]
            try:
                r = procs.call(argv, capture_output=True, text=True, errors="replace", timeout=self.SECONDS, cwd=d,
                                   stdin=subprocess.DEVNULL, env=L.environment(d))
                out, err, code = r.stdout, r.stderr, r.returncode
            except subprocess.TimeoutExpired as e:
                as_text = lambda b: b.decode("utf-8", "replace") if isinstance(b, bytes) else b or ""
                out, err, code = "", as_text(e.stderr) + "\nnot tested: the run did not finish in %d seconds" % self.SECONDS, None
            except OSError as e:
                return {"status": "inconclusive", "reason": "Eris could not run: %s" % str(e)[:140]}
        return self.verdict(out, err, code, made[1], spec, wanted)

    def verdict(self, out, err, code, fn, spec, wanted):
        ens, bad = spec.get("ensures", []), [x[len(BAD):] for x in err.split("\n") if x.startswith(BAD)]
        if bad:                         # the last input that failed is the smallest one Eris reached
            try:
                said, args = bad[-1].split("\t", 1)
                said, args = json.loads(said), json.loads(args)
                inputs = dict(zip([p for p, _ in fn["params"]], args))
                j = said["clause"]
            except (ValueError, KeyError, TypeError):
                return {"status": "inconclusive", "reason": "Eris reported a failure, but its input could not be read"}
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": fn["line"], "inputs": inputs,
                "what": ("ensures clause violated: %s (returns %s)" % (ens[j], said["outcome"]) if j >= 0 else said["outcome"])[:300],
                "reason": "found by Eris after %d passing inputs and shrunk by it; not replayed by AnyProof" % said["ran"]}]}
        told = [x[len("not tested:"):].strip() for x in err.split("\n") if x.startswith("not tested:")]
        rows = [x for x in out.split("\n") if x.startswith("{")]
        try:
            got = json.loads(rows[-1])
            n, held, ran = got["distinct"], got["held"], got["ran"]
        except (IndexError, ValueError, KeyError, TypeError):
            got = None
        if got is not None and "failure" in got:
            # a fatal error inside a call (memory): the plug-in's own report, which has no input to hand back
            f = got["failure"] or {}
            return {"status": "inconclusive", "reason": "Eris: %s, on a generated input that was not recorded" % (f.get("outcome") or "no result")}
        if code != 0 or told or got is None or len(held) != len(ens):
            tail = told or [x.strip() for x in (err + out).split("\n") if x.strip()] or ["no output"]
            return {"status": "inconclusive", "reason": "Eris: %s" % tail[-1][:300]}
        never = [c for c, k in zip(ens, held) if not k]
        if not n or never:
            return {"status": "inconclusive", "reason": "Eris: %s" % (
                "the ensures clause `%s` could not be evaluated on any input" % never[0] if n else
                "the function declined every input that satisfies the requires clauses" if got["declined"] else
                "no generated input satisfied the requires clauses")}
        partly = ["`%s` on %d" % (c, k) for c, k in zip(ens, held) if k < ran]
        return {"status": "tested_no_violation", "examples": n, "declined": got["declined"],
                "reason": "Eris ran the real function on %d distinct generated inputs that satisfy the requires clauses%s and no "
                          "ensures clause failed%s%s. This is a test, not a proof" % (
                              n, " (%d were asked for)" % wanted if n < wanted else "",
                              "; the function declined %d more" % got["declined"] if got["declined"] else "",
                              "; some clauses could be evaluated on part of the %d runs only: %s" % (ran, ", ".join(partly)) if partly else "")}


BACKEND = Eris()
