"""Lean 4: a proof of a function's contract, re-checked by Lean's kernel in a process of its own.

The contract is written as comment clauses above `def f`; langplugins/lean.py states it as the
proposition `AnyProof.claim f` and says which clauses can be stated. The proof is the file's
theorem `f_spec`; without one a short fixed list of standard tactics is tried.

How a file could fool a check that reads what Lean prints: a macro or notation can redefine what
`theorem`, `Int` or `#print axioms` mean, `debug.skipKernelTC` keeps Lean from checking a proof,
and code that runs while a file is compiled can print anything. So nothing is taken from the
output of a run on the user's text. There are four steps, each a new Lean process:

  1. the user's file is compiled to an .olean (its errors end the check);
  2. the claim is compiled in another folder, from text that AnyProof wrote and that imports only
     `Init`: names, notations and instances of the user's file do not exist there;
  3. a proof is looked for in a file that imports both. This step may be fooled: it only yields
     an .olean with a constant `AnyProof.proof`;
  4. the checker (CHECKER below, which imports none of them) reads the three .olean files as data,
     builds a new environment from the toolchain's own modules, and sends every declaration that
     the proof or the function refers to through the kernel again. It then requires that
       - `AnyProof.proof` is a theorem whose type is exactly `AnyProof.claim f`;
       - it rests on no axiom but propext, Classical.choice and Quot.sound (so no `sorry`, no
         `native_decide`, which adds Lean.ofReduceBool and Lean.trustCompiler, no axiom of the file);
       - `f` is the definition at that line, its parameters are explicit and have the names the
         clauses use, and there is compiled code for it (it is not noncomputable);
       - nothing `f` can reach in the file is `partial` or `opaque` or an axiom, and the file
         replaces no compiled code (implemented_by, extern, csimp, export, init): otherwise the
         function that runs may differ from the one the theorem is about.

Compiling a Lean file runs its macros and `#eval` commands. AnyProof compiles a file without being
asked, so a file with a construct that runs code of its own then, or that reaches files or
processes (REFUSED), is not given to Lean at all, and only the toolchain's `Init` and `Std` can be
imported. This is a search for words and not a sandbox; the four steps above do not rely on it.

An empty contract. A Lean function always returns, so a proof can say nothing only when no input
meets the requires clauses. An input that meets them is searched for and evaluated by AnyProof;
without one nothing is claimed.

A failed proof is `inconclusive`: it is not a counterexample.
"""
import concurrent.futures
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import lean as plug

VERSION = "4.24.0"          # the checker below is written for this version, the one AnyProof trusts
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
# Searched in the whole text, comments and strings included: a reading of what is a comment that
# differs from Lean's must not let one of these through. The last group is what reaches files,
# processes and the network: with `axiom h : Unit = IO.RealWorld` an IO action can be applied to
# `cast h ()` inside a pure term, and native_decide then runs it while the file is compiled.
REFUSED = re.compile(
    r"#eval\b|\b(?:run_cmd|run_elab|run_meta|run_tac|by_elab|include_str|initialize|builtin_initialize|macro|macro_rules|"
    r"elab|elab_rules|simproc|simproc_decl|dsimproc|dsimproc_decl|register_\w+|declare_\w+|MacroM|Syntax|TSyntax|"
    r"autoParam|unsafe|implemented_by|extern|csimp|unsafeCast|unsafeIO|unsafeBaseIO|unsafeEIO|dbg_trace|dbgTrace\w*|"
    r"Macro|builtin_\w+|\w*unexpander|"
    r"FS|Process|System|FilePath|Handle|Dynlib|loadDynlib|appPath|setAccessRights|getStdin|Internal|UV|Socket)\b")
# @[init f] runs f when the compiled file is imported; `init` is also a usual parameter name
INIT = re.compile(r"(?<![\w.])init\b(?!\s*:=)")
IMPORT = re.compile(r"(?m)^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+|runtime\s+)?(\S+)")

CHECKER = r'''import Lean
import Lean.Replay
open Lean

/-- What a constant refers to, with everything of `own` (the user's file) that this refers to. -/
partial def reach (own : Std.HashMap Name ConstantInfo) (seen : NameSet) (n : Name) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  let some c := own[n]? | return seen
  for m in c.getUsedConstantsAsSet do
    seen := reach own seen m
  if let .inductInfo i := c then
    for m in i.all ++ i.ctors do
      seen := reach own seen m
  return seen

/-- The axioms among some constants that a proof may not rest on. -/
def forbidden (all own : Std.HashMap Name ConstantInfo) (ns : List Name) : List String := ns.filterMap fun n =>
  if n == ``sorryAx then some "sorryAx (a sorry)"
  else if [``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler].contains n then some s!"{n} (native_decide)"
  else match all[n]? with
    | some (.axiomInfo _) => some (if own.contains n then s!"{n} (an axiom of the file)" else s!"{n}")
    | _ => none

def no (why : String) : IO UInt32 := do
  IO.println s!"no: {why}"
  return 3

unsafe def main (args : List String) : IO UInt32 := do
  let root :: unitFile :: claimFile :: proofFile :: func :: line :: params := args | no "usage"
  let f := (func.splitOn ".").foldl Name.str Name.anonymous
  let claim := `AnyProof.claim
  let proof := `AnyProof.proof
  initSearchPath root
  let (unit, _) ← readModuleData unitFile
  let (said, _) ← readModuleData claimFile
  let (found, _) ← readModuleData proofFile
  -- the toolchain's modules that are used, and nothing else
  let mut imports : Array Import := #[{ module := `Init }]
  for d in [unit, said, found] do
    if d.isModule then return ← no "the module system is not supported"
    for i in d.imports do
      let top := i.module.getRoot
      if top == `Init || top == `Std then imports := imports.push { module := i.module }
      else if !(i.module == `ApUnit || i.module == `ApClaim) then return ← no s!"the import {i.module}"
  if said.constNames != #[claim] then return ← no "the claim was not compiled as written"
  let base ← importModules imports {} 0
  -- every declaration that the proof or the function refers to goes through the kernel again
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut own : Std.HashMap Name ConstantInfo := {}
  for (d, user) in [(unit, true), (said, false), (found, false)] do
    for c in d.constants do
      if all.contains c.name || base.contains c.name then return ← no s!"{c.name} is declared twice"
      all := all.insert c.name c
      if user then own := own.insert c.name c
  if !all.contains proof || !own.contains f then return ← no s!"there is no proof, or no compiled {f}"
  let used := reach all (reach all {} proof) f
  let bad := forbidden all own used.toList
  unless bad.isEmpty do return ← no s!"the proof rests on {", ".intercalate bad}"
  let needed := all.filter fun n _ => used.contains n
  let env ← try base.replay needed catch e => return ← no s!"Lean's kernel rejects a declaration: {e}"
  -- the function
  let some (.defnInfo d) := own[f]? | return ← no s!"{f} is not an ordinary definition (partial, opaque or missing)"
  unless d.levelParams.isEmpty do return ← no s!"{f} has universe parameters"
  let mut t := d.type
  for p in params do
    let .forallE n _ b i := t | return ← no s!"{f} has fewer parameters than were read"
    unless n.toString == p && i == .default do
      return ← no s!"the parameter {n} of {f} is not the explicit parameter {p} that was read"
    t := b
  -- the compiled module's own records
  let entries (ext : Name) : Array EnvExtensionEntry := Id.run do
    for (n, es) in unit.entries do
      if n == ext then return es
    return #[]
  let mut found := false
  for e in entries `Lean.declRangeExt do
    let (n, r) : Name × DeclarationRanges := unsafeCast e
    if n == f && r.range.pos.line ≤ line.toNat! && line.toNat! ≤ r.range.endPos.line then found := true
  unless found do return ← no s!"{f} is not the definition at line {line}"
  for (n, es) in unit.entries do
    if es.size > 0 && [`Lean.Compiler.implementedByAttr, `Lean.externAttr, `Lean.Compiler.CSimp.ext, `Lean.exportAttr,
        `Lean.regularInitAttr, `Lean.builtinInitAttr].contains n then
      return ← no s!"the file replaces compiled code ({n})"
  let mut compiled := false
  for e in entries `Lean.IR.declMapExt do
    let decl : IR.Decl := unsafeCast e
    if let .fdecl (f := g) .. := decl then
      if g == f then compiled := true
  unless compiled do return ← no s!"there is no compiled code for {f} (noncomputable)"
  for n in reach own {} f do
    if let some c := own[n]? then
      match c with
      | .opaqueInfo _ => return ← no s!"{f} uses {n}, which is partial or opaque: the running code is not what a proof is about"
      | .axiomInfo _ => return ← no s!"{f} uses the axiom {n}"
      | _ => if c.isUnsafe || c.isPartial then return ← no s!"{f} uses {n}, which is unsafe or partial"
  -- the theorem
  let some (.thmInfo p) := env.find? proof | return ← no "there is no proof"
  unless p.levelParams.isEmpty && p.type == mkApp (mkConst claim) (mkConst f) do
    return ← no "what was proved is not the claim"
  let (_, s) := ((CollectAxioms.collect proof).run env).run {}
  let bad := s.axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless bad.isEmpty do
    return ← no s!"the proof rests on {", ".intercalate (bad.map toString).toList}"
  IO.println s!"checked: {needed.size} declarations; axioms: {", ".intercalate (s.axioms.map toString).toList}"
  return 0
'''

_units = {}


def tactics(func, params, hyps, spec_name):
    """[(what is said about it, tactic script)]: the fixed list of proofs that are tried, in order.
    The first uses the file's theorem as it is; the next ones use it as a lemma."""
    f, xs = "_root_." + func, ["x%d" % i for i in range(params)]
    start = "unfold AnyProof.claim; intro %s" % " ".join(xs) if xs else "unfold AnyProof.claim"
    out = []
    if spec_name:
        s = "_root_." + spec_name
        have = "have ap_s := @%s%s" % (s, "".join(" " + x for x in xs))
        out += [("the file's theorem %s" % spec_name, "exact @%s" % s),
                ("the file's theorem %s, used as a lemma" % spec_name,
                 "%s; %s; first | (intros; simp_all; done) | (intros; simp_all; omega) | (intros; omega)" % (start, have)),
                ("the file's theorem %s, used as a lemma" % spec_name, "%s; %s; grind" % (start, have))]
    plain = "Lean's own automation (no theorem of the file)"
    return out + [
        (plain, "%s; intros; unfold %s; first | omega | (repeat' split) <;> first | omega | (simp_all; done) | "
                "(simp_all; omega)" % (start, f)),
        (plain, "%s; first | (simp [%s]; done) | (intros; simp_all [%s]; done) | (intros; simp_all [%s]; omega)" % (
            start, f, f, f)),
        (plain, "%s; grind [%s]" % (start, f)),
        (plain, "%s; decide" % start)]


class Lean(backends.Backend):
    on_request = False      # the only method this language has: asked without being named
    name, langs, method, adapter = "lean", ("lean",), backends.DEDUCTIVE, True
    trust = ("Lean 4's kernel, which checks the proof and all it refers to again in a separate process; the statement of the comment "
             "clauses that AnyProof prints in Lean; AnyProof's checker program, which compares the theorem with that "
             "statement and lists its axioms (propext, Classical.choice and Quot.sound are allowed). The proof is about "
             "the definition: Lean's compiler, its runtime and its built-in implementations of Nat, Int, arrays and "
             "machine integers are outside it, and so are memory and stack limits")
    install = ("the official release of github.com/leanprover/lean4, version %s, unpacked and connected with "
               "`sh install.sh --lean-home DIR` or linked as `lean` into $ANYPROOF_TOOLS/bin" % VERSION)

    def tool(self):
        from .. import lean as chain
        return chain.find_lean() or backends.find_tool("lean")

    def detect(self):
        exe = self.tool()
        v = exe and backends._version([exe, "--version"])
        return "lean " + VERSION if v and "version %s," % VERSION in v else None

    def run(self, work, args, seconds, path=None):
        """(exit code or None, what was printed) of one Lean process in `work`."""
        env = {"HOME": work, "PATH": "/usr/bin:/bin", "LANG": "en_US.UTF-8"}
        if path:
            env["LEAN_PATH"] = path
        try:
            r = procs.call([self.tool(), "-j2", "-M6000"] + args, cwd=work, env=env, capture_output=True,
                               stdin=subprocess.DEVNULL, timeout=seconds, encoding="utf-8", errors="replace")
        except subprocess.TimeoutExpired:
            return None, "Lean did not finish in %d seconds" % seconds
        except OSError as e:
            return None, "Lean could not run: %s" % e
        return r.returncode, r.stdout + r.stderr

    def compile(self, work, module, text, seconds, path=None):
        """(contents of the .olean or None, what was printed)."""
        with open(os.path.join(work, module + ".lean"), "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
        target = os.path.join(work, module + ".olean")
        code, out = self.run(work, ["-o", target, module + ".lean"], seconds, path)
        if code != 0 or not os.path.isfile(target):
            return None, out
        with open(target, "rb") as fh:
            return fh.read(), out

    def unit(self, text, seconds):
        key = (text, seconds)
        if key not in _units:
            if len(_units) > 16:
                _units.clear()
            with tempfile.TemporaryDirectory() as d:
                _units[key] = self.compile(os.path.realpath(d), "ApUnit", text, seconds)
        return _units[key]

    @staticmethod
    def first_error(out):
        rows = out.strip().split("\n")
        k = next((i for i, r in enumerate(rows) if re.search(r"\berror\b", r)), 0)
        told = " ".join(" ".join(rows[k:k + 4]).split())
        return re.sub(r"^\S*\.lean:(\d+):\d+:\s*error(?:\([^)]*\))?:\s*", r"line \1: ", told)[:300] or "no message"

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None          # a Lean function has no exceptions: the clause cannot be stated
        no = lambda why, **more: dict(more, status="inconclusive", reason=why[:700])
        L = plug.LANGUAGE
        found = [f for f in L.functions(text) if f["name"] == func]
        if not found:
            return None
        if not spec.get("ensures"):
            return no("no contract is written for %s: a line `-- ensures: ...` above it says what to prove" % func)
        if len(found) > 1:
            return no("%s is defined more than once in the file" % func)
        fn, quiet = found[0], plug.blank(text)
        try:
            claim = L.claim(fn, spec)
        except (langtest.Unreadable, SyntaxError, ValueError, RecursionError, MemoryError):
            return None          # never check a different claim from the one written
        # what is not given to Lean
        m = REFUSED.search(text) or re.search(r"@\[|\battribute\b", text) and INIT.search(text)
        if m:
            return no("not checked: the file contains `%s` (line %d; comments are searched too), which can run code or "
                      "reach outside while the file is compiled, or replace the code that runs" % (m.group(0), text.count("\n", 0, m.start()) + 1))
        if re.search(r"(?m)^\s*(?:prelude|module)\s*$", quiet):
            return no("not checked: the file starts with `prelude` or `module`")
        for m in IMPORT.finditer(quiet):
            if m.group(1).split(".")[0] not in ("Init", "Std"):
                return no("not checked: the file imports %s; only Lean's own Init and Std are available" % m.group(1))
        if re.search(r"\bAnyProof\b|\bap_\w*", quiet):
            return no("not checked: the file uses the name AnyProof or one that starts with ap_")
        if fn["private"]:
            return no("not checked: %s is private, so no other file can state a theorem about it" % func)
        example = None
        if spec.get("requires"):
            try:
                example = L.example(fn, spec, quiet)
            except (SyntaxError, ValueError, TypeError, RecursionError, MemoryError):
                example = None
            if example is None:
                return no("no input was found that meets the requires clauses of %s, so a proof might say nothing about "
                          "the code" % func)
        seconds = int(options.get("verify_seconds", 60))
        unit, out = self.unit(text, seconds)
        if unit is None:
            return no("Lean does not accept the file: %s" % self.first_error(out))
        base = {"translated_contract": claim}
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            clean, work = os.path.realpath(a), os.path.realpath(b)
            said, out = self.compile(clean, "ApClaim", "set_option autoImplicit false\n" + claim, seconds)
            if said is None:
                return no("the contract as stated in Lean is not accepted: %s" % self.first_error(out), **base)
            proof, how, tried = self.search(work, unit, said, fn, quiet, spec, seconds)
            if proof is None:
                return no("not proved: %s. A failed proof is not a counterexample" % tried, **base)
            # only this last step decides, and it reads nothing but data
            for name, data in (("unit", unit), ("proof", proof)):
                with open(os.path.join(clean, name + ".olean"), "wb") as fh:
                    fh.write(data)
            with open(os.path.join(clean, "Check.lean"), "w", encoding="utf-8") as fh:
                fh.write(CHECKER)
            root = os.path.dirname(os.path.dirname(os.path.realpath(self.tool())))
            code, out = self.run(clean, ["--run", "Check.lean", root, "unit.olean", "ApClaim.olean", "proof.olean", func,
                                         str(fn["line"])] + [p for p, _ in fn["params"]], int(options.get("timeout", 180)))
        last = out.strip().split("\n")[-1]
        if code != 0 or not last.startswith("checked: "):
            return no("not proved: %s, but %s" % (
                "%s was accepted by Lean" % how, last[4:] if code == 3 and last.startswith("no: ") else
                "the separate check failed: %s" % self.first_error(out)), **base)
        axioms = [x for x in last.split("axioms:")[1].strip().split(", ") if x]
        claims = "for every input%s: %s" % (" that meets the requires clauses" if spec.get("requires") else "",
                                            "every ensures clause holds, and the function returns")
        reason = "Lean's kernel accepts a proof of the contract of %s, by %s; checked again in a separate process, it rests " \
                 "on %s%s" % (func, how, "the axioms " + ", ".join(axioms) if axioms else "no axiom",
                              "; the requires clauses can be met, for example by %s" % ", ".join(
                                  "%s = %s" % (k, str(v).lower() if type(v) is bool else v) for k, v in example.items())[:200]
                              if example is not None else "")
        return dict(base, status="tool_proved", terminates=True, goals=1, axioms=axioms, claim=claims, reason=reason, notes=[])

    def search(self, work, unit, said, fn, quiet, spec, seconds):
        """(contents of an .olean with `AnyProof.proof`, how, "") or (None, None, what was tried).
        Nothing here is trusted."""
        for name, data in (("ApUnit", unit), ("ApClaim", said)):
            with open(os.path.join(work, name + ".olean"), "wb") as fh:
                fh.write(data)
        last = fn["name"].split(".")[-1] + "_spec"
        own = re.search(r"\b(?:theorem|lemma)\s+(?:%s\.)*%s(?![\w'.!?])" % (plug.IDENT, re.escape(last)), quiet)
        spec_name = fn["name"] + "_spec" if own else None
        scripts = tactics(fn["name"], len(fn["params"]), len(spec.get("requires", [])), spec_name)

        def attempt(k):
            text = "import ApUnit\nimport ApClaim\ntheorem AnyProof.proof : AnyProof.claim @_root_.%s := by\n  %s\n" % (
                fn["name"], scripts[k][1])
            return self.compile(work, "ApProof%d" % k, text, seconds, work)
        said_first = ""
        if spec_name:
            data, out = attempt(0)
            if data is not None:
                return data, scripts[0][0], ""
            said_first = self.first_error(out)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [(k, pool.submit(attempt, k)) for k in range(1 if spec_name else 0, len(scripts))]
            for k, job in jobs:
                data, out = job.result()
                if data is not None:
                    for _, other in jobs:
                        other.cancel()
                    return data, scripts[k][0], ""
        if spec_name:
            return None, None, "the theorem %s does not prove the contract (%s), and Lean's standard tactics do not close " \
                               "the gap" % (spec_name, said_first)
        return None, None, "the file has no theorem %s_spec, and Lean's standard tactics (omega, simp, grind, decide) do " \
                           "not prove the contract" % fn["name"]


BACKEND = Lean()
