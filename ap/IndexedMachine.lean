/- Specialize the operand stack to signed totals and nonnegative indexes.
   A global token includes the NULL sentinel used by CALL. The containing
   theorem checks all name, constant and inline cache slots. -/
namespace AnyProof.Flow
inductive Cell where
  | num (n : Int)
  | seq (xs : List Int)
  | builtin (name : Bytes)
  | span (limit : Nat)
  | iter (next stop : Nat)
  | flag (test : Bool)

open Cell
abbrev IndexFrame := Nat × Option Int × Option Int × List Cell

def advanceRange (pc n j stop : Nat) (acc i : Option Int) (s : List Cell) (words : Units) :
    Option (Sum IndexFrame Int) := do
  if j < stop then return .inl (pc+2,acc,i,num j :: iter (j+1) stop :: s)
  else
    guard (words[pc+2+n]? == some (4,0))
    return .inl (pc+2+n+1,acc,i,s)

def readIndex (pc : Nat) (acc i : Option Int) (ys : List Int) (j : Int) (s : List Cell) :
    Option (Sum IndexFrame Int) := do
  guard (0 ≤ j)
  return .inl (pc+2,acc,i,num (← ys[j.toNat]?) :: s)

def indexStep (words : Units) (names : List Bytes) (xs : List Int) : Step IndexFrame Int :=
  fun (pc, acc, i, stack) => do
    let (op,arg) ← words[pc]?
    let go := fun (next : Nat) (a j : Option Int) (st : List Cell) =>
      some (Sum.inl (next,a,j,st) : Sum IndexFrame Int)
    match op,arg,stack with
    | 151,0,_ => go (pc+1) acc i stack
    | 100,1,_ => go (pc+1) acc i (num 0 :: stack)
    | 100,2,_ => go (pc+1) acc i (num 1 :: stack)
    | 125,1,num x :: s => go (pc+1) (some x) i s
    | 125,2,num x :: s => go (pc+1) acc (some x) s
    | 124,0,_ => go (pc+1) acc i (seq xs :: stack)
    | 124,1,_ => go (pc+1) acc i (num (← acc) :: stack)
    | 124,2,_ => go (pc+1) acc i (num (← i) :: stack)
    | 116,n,_ =>
      guard (n % 2 == 1)
      go (pc+5) acc i (builtin (← names[n/2]?) :: stack)
    | 171,1,seq ys :: builtin fn :: s =>
      guard (fn == ascii "len")
      go (pc+4) acc i (num ys.length :: s)
    | 171,1,num n :: builtin fn :: s =>
      guard (fn == ascii "range")
      go (pc+4) acc i (span n.toNat :: s)
    | 68,0,span n :: s => go (pc+1) acc i (iter 0 n :: s)
    | 93,n,iter j stop :: s =>
      advanceRange pc n j stop acc i s words
    | 25,0,num j :: seq ys :: s => readIndex pc acc i ys j s
    | 122,13,num y :: num x :: s => go (pc+2) acc i (num (x+y) :: s)
    | 107,2,num y :: num x :: s => go (pc+2) acc i (flag (decide (x < y)) :: s)
    | 114,n,flag b :: s => go (if b then pc+1 else pc+1+n) acc i s
    | 140,n,_ =>
      guard (n ≤ pc+1)
      go (pc+1-n) acc i stack
    | 83,0,[num r] => return .inr r
    | _,_,_ => none

def indexedCode (mode : Traversal) :=
  indexStep (instructionShape mode).2.2 (instructionShape mode).1

theorem rangeRun (xs : List Int) (j : Nat) (a : Int) (prior : Option Int) :
    Run (indexedCode .indexedFor xs) (23,some a,prior,[iter j xs.length])
      (a + (xs.drop j).sum) := by
  by_cases h : j < xs.length
  · rw [List.drop_eq_getElem_cons h, List.sum_cons, ← Int.add_assoc]
    have tail := rangeRun xs (j+1) (a+xs[j]) (some j)
    have enter : indexedCode .indexedFor xs (23,some a,prior,[iter j xs.length]) =
        some (.inl (25,some a,prior,[num j,iter (j+1) xs.length])) := by
      change advanceRange 23 10 j xs.length (some a) prior [] (instructionShape .indexedFor).2.2 = _
      unfold advanceRange
      rw [if_pos h]
      rfl
    have read : indexedCode .indexedFor xs
        (29,some a,some j,[num j,seq xs,num a,iter (j+1) xs.length]) =
        some (.inl (31,some a,some j,[num xs[j],num a,iter (j+1) xs.length])) := by
      change readIndex 29 (some a) (some j) xs j [num a,iter (j+1) xs.length] = _
      simp [readIndex, guard, List.getElem?_eq_getElem h]
    exact .more enter (.more rfl (.more rfl (.more rfl (.more rfl
      (.more read (.more rfl (.more rfl (.more rfl tail))))))))
  · rw [List.drop_eq_nil_of_le (by omega), List.sum_nil, Int.add_zero]
    have done : indexedCode .indexedFor xs (23,some a,prior,[iter j xs.length]) =
        some (.inl (36,some a,prior,[])) := by
      change advanceRange 23 10 j xs.length (some a) prior [] (instructionShape .indexedFor).2.2 = _
      unfold advanceRange
      rw [if_neg h]
      rfl
    exact .more done (.more rfl (.exit rfl))
termination_by xs.length - j

theorem rangeSound (xs : List Int) :
    Total (indexedCode .indexedFor xs) (0,none,none,[]) (fun r => r = xs.sum) := by
  have loop := rangeRun xs 0 0 none
  rw [Int.zero_add, List.drop_zero] at loop
  have run : Run (indexedCode .indexedFor xs) (0,none,none,[]) xs.sum :=
    .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
      (.more rfl (.more rfl loop))))))))
  exact ⟨⟨_,run⟩,fun _ other => uniqueExecution other run⟩

theorem whileRun (xs : List Int) (j : Nat) (a : Int) (first : Bool) :
    Run (indexedCode .indexedWhile xs)
      (if first then 18 else 45,some a,some j,[flag (decide ((j : Int) < xs.length))])
      (a + (xs.drop j).sum) := by
  by_cases h : j < xs.length
  · rw [List.drop_eq_getElem_cons h, List.sum_cons, ← Int.add_assoc]
    have tail := whileRun xs (j+1) (a+xs[j]) false
    have read : indexedCode .indexedWhile xs (22,some a,some j,[num j,seq xs,num a]) =
        some (.inl (24,some a,some j,[num xs[j],num a])) := by
      change readIndex 22 (some a) (some j) xs j [num a] = _
      simp [readIndex, guard, List.getElem?_eq_getElem h]
    have body : Run (indexedCode .indexedWhile xs) (19,some a,some j,[])
        (a+xs[j]+(xs.drop (j+1)).sum) :=
      .more rfl (.more rfl (.more rfl (.more read (.more rfl (.more rfl
        (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
          (.more rfl (.more rfl (.more rfl tail))))))))))))))
    rw [decide_eq_true (show (j : Int) < xs.length by omega)]
    cases first
    · exact .more rfl (.more rfl body)
    · exact .more rfl body
  · rw [List.drop_eq_nil_of_le (by omega), List.sum_nil, Int.add_zero,
        decide_eq_false (show ¬(j : Int) < xs.length by omega)]
    cases first <;> exact .more rfl (.more rfl (.exit rfl))
termination_by xs.length - j

theorem whileSound (xs : List Int) :
    Total (indexedCode .indexedWhile xs) (0,none,none,[]) (fun r => r = xs.sum) := by
  have loop := whileRun xs 0 0 true
  rw [Int.zero_add, List.drop_zero] at loop
  have run : Run (indexedCode .indexedWhile xs) (0,none,none,[]) xs.sum :=
    .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
      (.more rfl (.more rfl (.more rfl loop)))))))))
  exact ⟨⟨_,run⟩,fun _ other => uniqueExecution other run⟩

end AnyProof.Flow
