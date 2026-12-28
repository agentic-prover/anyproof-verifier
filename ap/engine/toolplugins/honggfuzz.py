"""honggfuzz: coverage-guided fuzzing of one C++ (or scalar C) function against its written contract.

The program, the counters and the reading of a stopped run are those of the AFL++ adapter, which takes the
harness of the libFuzzer adapter. This is testing, never a proof."""
import os
import re
import shutil

from . import aflpp, libfuzzer
from ..backends import find_tool


class Honggfuzz(aflpp.Shared):
    name, title = "honggfuzz", "honggfuzz"
    how = "coverage-guided, one thread, no fixed seed"
    trust = ("the function was run on inputs chosen by honggfuzz's coverage-guided search, built with the address and "
             "undefined-behaviour sanitizers; the contract as printed in C++ by AnyProof; inputs not generated were "
             "not tested, so absence of a failure is not a proof")
    install = "a source build of github.com/google/honggfuzz (make; on Linux with binutils-dev and libunwind-dev)"
    SECONDS = 8

    def compiler(self):
        cxx = find_tool("hfuzz-clang++")
        return cxx if cxx and find_tool("hfuzz-clang") and find_tool("honggfuzz") and shutil.which("clang++") else None

    def detect(self):
        if not self.compiler():
            return None
        d = os.path.dirname(os.path.dirname(os.path.realpath(find_tool("honggfuzz"))))
        try:                                 # honggfuzz prints no version; the changelog of a source build has it
            with open(os.path.join(d, "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"honggfuzz[^\n]*?(\d+\.\d+)", fh.read())
        except OSError:
            m = None
        return "honggfuzz %s" % (m.group(1) if m else "(it does not print its version)")

    def build(self, d, lang):
        flags = ["-O1", "-g0", "-w", "-fno-sanitize-recover=all", "-fsanitize=" + libfuzzer.SANITIZE]
        steps = [[find_tool("hfuzz-clang"), "-c"] + flags + ["unit.c", "-o", "unit.o"]] if lang == "c" else []
        steps.append([self.compiler(), "-std=c++17"] + flags + ["fuzz.cpp"] + (["unit.o"] if lang == "c" else []) + ["-o", "fuzz"])
        return self.compile(d, steps)

    def campaign(self, d, ends, seconds, options, fn, kinds, ensures, wide, shapes):
        start, work, found = (os.path.join(d, x) for x in ("seeds", "work", "found"))
        for x in (start, work, found):
            shutil.rmtree(x, ignore_errors=True)
            os.mkdir(x)
        for i, s in enumerate(self.seeds(shapes)):
            with open(os.path.join(start, "s%02d" % i), "wb") as fh:
                fh.write(s)
        longest = max(80, min(self.BYTES, 8 + sum(self.need(k) for k in kinds)))
        argv = [find_tool("honggfuzz"), "-i", start, "-o", os.path.join(work, "corpus"), "-W", work, "--crashdir", found,
                "-n", "1", "-t", str(self.PER_INPUT), "--run_time", str(seconds), "-F", str(longest), "-P", "-v",
                "--exit_upon_crash"]
        os.mkdir(os.path.join(work, "corpus"))
        if "runs" in options:
            argv += ["-N", str(int(options["runs"]))]
        code, log = self.launch(argv + ["--", os.path.join(d, "fuzz")], d, self.run_environment(d, ends), seconds + 90)
        saved = sorted(x for x in os.listdir(found) if not x.startswith("HONGGFUZZ.REPORT"))
        if saved:
            return self.replay(d, os.path.join(found, saved[0]), "crash", ends, fn, kinds, ensures)
        done = re.findall(r"Summary iterations:(\d+) .*?crashes_count:(\d+) timeout_count:(\d+)", log)
        if code != 0 or not done:
            rows = [x for x in log.strip().split("\n") if re.search(r"\[[EF]\]", x)] or log.strip().split("\n")[-1:]
            return {"status": "inconclusive", "reason": "honggfuzz stopped without a result (%s): %s" % (
                "time limit" if code is None else "exit %d" % code, re.sub(r"\x1b\[[\d;]*m", "", rows[0])[:160])}
        if int(done[-1][2]):
            return {"status": "inconclusive", "reason": "in honggfuzz's search the function ran for more than %d seconds "
                    "on %s input(s); this is not reported as a failure of the contract" % (self.PER_INPUT, done[-1][2])}
        if int(done[-1][1]):
            return {"status": "inconclusive", "reason": "honggfuzz counted a crash but saved no input: nothing is concluded"}
        return self.conclude(d, ensures, wide, seconds)


BACKEND = Honggfuzz()
