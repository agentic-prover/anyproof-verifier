/- CPython 3.12 direct list iteration. Program counters count two-byte
   units, including inline caches. A missing instruction or ill-typed
   operand is a fault. RESUME assumes no tracing or interrupts. -/
namespace AnyProof.Flow

inductive Operand where
  | integer (n : Int)
  | array (xs : List Int)
  | cursor (rest : List Int)

open Operand
abbrev Frame := Nat × Option Int × Option Int × List Operand

def machine (words : Units) (xs : List Int) : Step Frame Int := fun (pc, acc, item, stack) => do
  let (op,arg) ← words[pc]?
  let go := fun (next : Nat) (a x : Option Int) (st : List Operand) =>
    some (Sum.inl (next,a,x,st) : Sum Frame Int)
  match op,arg,stack with
  | 151,0,_ => go (pc+1) acc item stack
  | 100,1,_ => go (pc+1) acc item (integer 0 :: stack) -- checked constant table
  | 125,1,integer x :: s => go (pc+1) (some x) item s
  | 125,2,integer x :: s => go (pc+1) acc (some x) s
  | 124,0,_ => go (pc+1) acc item (array xs :: stack)
  | 124,1,_ => go (pc+1) acc item (integer (← acc) :: stack)
  | 124,2,_ => go (pc+1) acc item (integer (← item) :: stack)
  | 68,0,array ys :: s => go (pc+1) acc item (cursor ys :: s)
  | 93,n,cursor ys :: s =>
    guard (words[pc+1]? == some (0,0))
    match ys with
    | x :: rest => go (pc+2) acc item (integer x :: cursor rest :: s)
    | [] =>
      guard (words[pc+2+n]? == some (4,0))
      go (pc+2+n+1) acc item s
  | 122,13,integer y :: integer x :: s =>
    guard (words[pc+1]? == some (0,0))
    go (pc+2) acc item (integer (x+y) :: s)
  | 140,n,_ =>
    guard (n ≤ pc+1)
    go (pc+1-n) acc item stack
  | 83,0,[integer r] => return .inr r
  | _,_,_ => none

def eachWords := (instructionShape .each).2.2

theorem iteratorRun (xs rest : List Int) (a : Int) (prior : Option Int) :
    Run (machine eachWords xs) (5,some a,prior,[cursor rest]) (a + rest.sum) := by
  induction rest generalizing a prior with
  | nil =>
    rw [List.sum_nil, Int.add_zero]
    exact .more rfl (.more rfl (.exit rfl))
  | cons x rest ih =>
    rw [List.sum_cons, ← Int.add_assoc]
    exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
      (.more rfl (ih (a+x) (some x))))))))

theorem uniqueExecution {S R : Type} {f : Step S R} {s : S} {a b : R}
    (first : Run f s a) (second : Run f s b) : a = b := by
  induction first with
  | exit done =>
    cases second with
    | exit other => rw [done] at other; exact (Sum.inr.inj (Option.some.inj other))
    | more other _ => rw [done] at other; cases other
  | more move _ ih =>
    cases second with
    | exit other => rw [move] at other; cases other
    | more other tail =>
      rw [move] at other
      cases Sum.inl.inj (Option.some.inj other)
      exact ih tail

theorem machineSound (xs : List Int) :
    Total (machine eachWords xs) (0,none,none,[]) (fun r => r = xs.sum) := by
  have loop := iteratorRun xs xs 0 none
  rw [Int.zero_add] at loop
  have run : Run (machine eachWords xs) (0,none,none,[]) xs.sum :=
    .more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))
  exact ⟨⟨_,run⟩,fun _ other => uniqueExecution other run⟩

end AnyProof.Flow
