"""Monolith: testing an OCaml function against a reference, which here is its contract. A test, never a proof.

Monolith runs a candidate implementation next to a reference implementation and compares them. It allows a
reference that is not deterministic: one that receives the candidate's result and says whether it is acceptable
(`^?>` in its specification language). A contract is such a reference, and is stated in this way:

    declare "contract" (g0 ^> g1 ^?> ignored) reference candidate

  candidate   calls the real function on fresh values and writes down what happened;
  reference   raises Monolith's `PleaseBackOff` when the arguments do not satisfy `requires` (the call is then not
              made), and otherwise answers `Valid` or `Invalid` for what the candidate did.

The program, the pipes and the judge are those of crowbar.py and qcheck.py: the clauses are evaluated outside OCaml with
exact integers (OCaml's `int` has 63 bits and wraps).

How Monolith is run. Its random mode reads /dev/urandom, so that no run could be repeated. It is therefore given a
file of bytes, as afl-fuzz would give it one; the bytes come from a generator with a fixed seed, and no
coverage guides them. One scenario is run, in which every operation is a call of the function. Monolith does
not shrink. After a failure it ends itself with the signal ABRT; that is its verdict, and it has to agree with
what this process saw.

Monolith is made for abstract types with operations that share a state. A function of numbers and lists uses its
generators, its preconditions and its comparison, not its scenarios.
"""
import os
import random
import signal

from .. import backends
from . import crowbar

DRIVE = crowbar.COMMON + r"""
module G = Monolith.Gen
let g_of a () = a.(G.int (Array.length a) ())
let g_int () = match G.int 10 () with 0 | 1 | 2 | 3 | 4 -> g_of ap_near () | 5 | 6 -> g_of ap_ints () | 7 | 8 -> @WIDE@ | _ -> @ENDS@
let g_bool = G.bool
let g_float () = match G.int 3 () with
  | 0 -> float_of_int (G.closed_interval (-1000) 1000 ()) /. 8.
  | 1 -> let b = G.bits () in ap_finite (Int64.float_of_bits (Int64.logxor (Int64.of_int b) (if G.bool () then Int64.min_int else 0L)))
  | _ -> float_of_int (g_int ())
let g_string () = match G.int 8 () with
  | 0 -> g_of ap_words ()
  | 1 | 2 | 3 -> G.string (G.le 12) (fun () -> Char.chr (G.closed_interval 1 126 ())) ()
  | _ -> G.string (G.le 6) (fun () -> ap_chars.[G.int (String.length ap_chars) ()]) ()
let g_list ordered g () = let xs = G.list (G.le 12) g () in if ordered && G.int 4 () = 0 then List.sort compare xs else xs
let ap_value g = Monolith.easily_constructible g (fun _ -> Monolith.Print.int 0)

let ap_reference @PATTERN@ =
  if not !ap_over then begin
    Buffer.clear ap_b; Buffer.add_char ap_b '?'; @FRESH@@ROW@;
    match ap_ask () with
    | "stop" -> ap_over := true
    | "no" -> ap_refuse (); raise Monolith.PleaseBackOff
    | "yes" -> ()
    | _ -> Unix._exit 9
  end;
  fun () -> if !ap_over then Monolith.Valid () else begin
    Buffer.add_char ap_b '!';
    match ap_ask () with
    | "held" | "skip" -> Monolith.Valid ()
    | "failed" -> Monolith.Invalid (fun _ -> Monolith.Print.int 0)
    | _ -> Unix._exit 9
  end

let ap_candidate @PATTERN@ = if not !ap_over then begin @FRESH@ap_call @ARGS@ end

let () =
  Monolith.declare "contract" Monolith.(@SPEC@ ignored) ap_reference ap_candidate;
  ignore (Monolith.run { Monolith.source = Some Sys.argv.(3); timeout = None; max_scenarios = 1; show_scenario = false; save_scenario = false;
                         prologue = ignore; fuel = int_of_string Sys.argv.(4) })
"""


class Monolith(crowbar.Driven):
    name, langs, method, adapter = "monolith", ("ocaml",), backends.TESTING, True
    executes_code = True
    TOOL, LIBRARY, DRIVE = "Monolith", "monolith.cmxa", DRIVE
    LIBRARIES = ("pprint.cmxa", "afl_persistent.cmxa", "monolith.cmxa")
    ENDS = {0: "passed", -signal.SIGABRT: "failed"}
    BYTES = 1 << 23
    trust = ("generated inputs only: Monolith generators for the declared parameter types, driven by random bytes and not by "
             "coverage (finite floats, ASCII strings of at most 12 characters, lists and arrays of at most 12 elements), "
             "constants written in the file and the limits of int, the contract as Monolith's reference, its clauses "
             "evaluated with exact integers on what the real function did; a passing run says nothing about other inputs")
    install = "opam packages monolith, pprint and afl-persistent; their compiled libraries in $ANYPROOF_TOOLS/monolith/lib"
    HOW = ("The inputs came from random bytes with a fixed seed, not from coverage. Floats were finite, strings ASCII and at most 12 "
           "characters or constants of the file, lists and arrays at most 12 elements")

    def arguments(self, work, repeat):
        path = os.path.join(work, "bytes")
        with open(path, "wb") as fh:
            fh.write(random.Random(self.SEED).randbytes(self.BYTES))
        return [path, str(repeat)]

    def complete(self, got, repeat):
        return got["tried"] > 0         # its run also ends when the bytes are used up; the inputs that were run are counted here

    def fill(self, types, small):
        def gen(t):
            if isinstance(t, str):
                return "g_" + t
            return "(g_list %s %s)" % ("true" if t[1] in ("int", "string", "float") else "false", gen(t[1]))
        specs = ["ap_value %s" % gen(t) for t in types]
        return [("@LOG@", "Sys.argv.(1)"), ("@IN@", "Sys.argv.(2)"), ("@SPEC@", "".join(s + " ^> " for s in specs[:-1]) + specs[-1] + " ^?>"),
                ("@WIDE@", "G.closed_interval (-100) 100 ()" if small else "G.bits ()"), ("@ENDS@", "g_of ap_near ()" if small else "g_of ap_ends ()")]


BACKEND = Monolith()
