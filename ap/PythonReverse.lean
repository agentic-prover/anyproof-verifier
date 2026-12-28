namespace AnyProof.Flow
open Cell

/- An indexed right fold over immutable sequences. The source-level rank
   is the number of unread elements, independent of the accumulator type. -/
def descending {E A : Type} (xs : List E) (update : A → E → Option A) :
    Step (Nat × A) A
  | (0,a) => some (.inr a)
  | (j+1,a) => do
    let x ← xs[j]?
    return .inl (j,← update a x)

theorem descendingRun {E A : Type} (xs : List E) (spec : E → A → A)
    (update : A → E → Option A) (ok : ∀ a x, update a x = some (spec x a))
    (n : Nat) (bound : n ≤ xs.length) (a : A) :
    Run (descending xs update) (n,a) ((xs.take n).foldr spec a) := by
  induction n generalizing a with
  | zero => exact .exit (by simp [descending])
  | succ j ih =>
    have h : j < xs.length := bound
    rw [List.take_succ_eq_append_getElem h,List.foldr_append]
    exact .more (t := (j,spec xs[j] a))
      (by simp [descending,List.getElem?_eq_getElem h,ok]) (ih (by omega) _)

theorem descendingSum (xs : List Int) (a : Int) :
    xs.foldr (fun x b => b+x) a = a + xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

def pythonDown (xs : List Int) := descending xs (fun a x => some (a+x))

/- For exact built-in integers only, augmented addition and subtraction
   return the same immutable values as their binary counterparts. All
   other opcode and argument pairs, including cache words, are unchanged. -/
def integerWord : Nat × Nat → Nat × Nat
  | (122,0) => (122,13)
  | (122,10) => (122,23)
  | word => word

def downStep (words : Units) (names : List Bytes) (xs : List Int) : Step IndexFrame Int :=
  fun (pc,a,i,s) => do
    match ← words[pc]?,s with
    | (122,23),num y :: num x :: tail => return .inl (pc+2,a,i,num (x-y) :: tail)
    | (107,68),num y :: num x :: tail => return .inl (pc+2,a,i,flag (decide (x > y)) :: tail)
    | (114,n),num x :: tail => return .inl (if x = 0 then pc+1+n else pc+1,a,i,tail)
    | _,_ => indexStep words names xs (pc,a,i,s)

def downWords (truth sub add : Bool) : Units :=
  let init : Units := [(151,0),(100,1),(125,1),(116,1),(0,0),(0,0),(0,0),(0,0),
    (124,0),(171,1),(0,0),(0,0),(0,0),(125,2)]
  let test : Units := if truth then [(124,2)] else [(124,2),(100,1),(107,68),(0,0)]
  let jump := if truth then 16 else 19
  init ++ test ++ [(114,jump),(124,2),(100,2),(122,if sub then 10 else 23),(0,0),(125,2),
    (124,1),(124,0),(124,2),(25,0),(0,0),(122,if add then 0 else 13),(0,0),(125,1)] ++
    test ++ [(114,1),(140,jump),(124,1),(83,0)]

def downMachine (truth : Bool) := downStep (downWords truth false false) [ascii "len"]

def downGuard (truth first : Bool) (j : Nat) (a : Int) : IndexFrame :=
  (if truth then (if first then 15 else 30) else (if first then 18 else 36),
   some a,some j,[if truth then num j else flag (decide ((j : Int) > 0))])

theorem downSimulation (truth : Bool) (xs : List Int) (j : Nat) (bound : j ≤ xs.length)
    (a r : Int) (run : Run (pythonDown xs) (j,a) r) (first : Bool) :
    Run (downMachine truth xs) (downGuard truth first j a) r := by
  induction j generalizing a first with
  | zero =>
    cases run with
    | exit stop =>
      simp [pythonDown,descending] at stop
      subst r
      cases truth <;> cases first <;> exact .more rfl (.more rfl (.exit rfl))
    | more step _ => simp [pythonDown,descending] at step
  | succ j ih =>
    have h : j < xs.length := bound
    cases run with
    | exit stop => simp [pythonDown,descending,List.getElem?_eq_getElem h] at stop
    | @more _ t _ step rest =>
      simp [pythonDown,descending,List.getElem?_eq_getElem h] at step
      subst t
      have tail := ih (by omega) (a+xs[j]) rest false
      have dec : ((j+1 : Nat) : Int) - 1 = j := by omega
      have body : Run (downMachine truth xs)
          (if truth then 16 else 19,some a,some (↑(j+1 : Nat)),[]) r := by
        cases truth
        · have read : downMachine false xs (27,some a,some j,[num j,seq xs,num a]) =
              some (.inl (29,some a,some j,[num xs[j],num a])) := by
            change readIndex 27 (some a) (some j) xs j [num a] = _
            simp [readIndex,guard,List.getElem?_eq_getElem h]
          have sub : downMachine false xs (21,some a,some (↑(j+1 : Nat)),[num 1,num (↑(j+1 : Nat))]) =
              some (.inl (23,some a,some (↑(j+1 : Nat)),[num j])) := by
            change (some (Sum.inl (23,some a,some (↑(j+1 : Nat)),[num (((j+1 : Nat) : Int)-1)])) : Option (Sum IndexFrame Int)) = _
            rw [dec]
          exact .more rfl (.more rfl (.more sub (.more rfl (.more rfl (.more rfl (.more rfl
            (.more read (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl tail))))))))))))
        · have read : downMachine true xs (24,some a,some j,[num j,seq xs,num a]) =
              some (.inl (26,some a,some j,[num xs[j],num a])) := by
            change readIndex 24 (some a) (some j) xs j [num a] = _
            simp [readIndex,guard,List.getElem?_eq_getElem h]
          have sub : downMachine true xs (18,some a,some (↑(j+1 : Nat)),[num 1,num (↑(j+1 : Nat))]) =
              some (.inl (20,some a,some (↑(j+1 : Nat)),[num j])) := by
            change (some (Sum.inl (20,some a,some (↑(j+1 : Nat)),[num (((j+1 : Nat) : Int)-1)])) : Option (Sum IndexFrame Int)) = _
            rw [dec]
          exact .more rfl (.more rfl (.more sub (.more rfl (.more rfl (.more rfl (.more rfl
            (.more read (.more rfl (.more rfl (.more rfl tail))))))))))
      cases truth <;> cases first <;> unfold downGuard <;>
        simp only [decide_eq_true (show ((j+1 : Nat) : Int) > 0 by omega),if_true,
          Bool.false_eq_true,if_false] <;> first | exact .more rfl body | exact .more rfl (.more rfl body)

theorem downAgreement (truth : Bool) (xs : List Int) :
    Total (downMachine truth xs) (0,none,none,[]) (fun r => r = xs.sum) ∧
    ∀ r, Run (pythonDown xs) (xs.length,0) r ↔ Run (downMachine truth xs) (0,none,none,[]) r := by
  have source := descendingRun xs (fun x a => a+x) (fun a x => some (a+x))
    (by intros; rfl) xs.length (by omega) (0 : Int)
  rw [List.take_length,descendingSum,Int.zero_add] at source
  have guardRun := downSimulation truth xs _ (by exact Nat.le_refl _) _ _ source true
  have target : Run (downMachine truth xs) (0,none,none,[]) xs.sum := by
    cases truth
    · exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
        (.more rfl (.more rfl (.more rfl guardRun)))))))))
    · exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
        (.more rfl guardRun)))))))
  refine ⟨⟨⟨_,target⟩,fun _ other => uniqueExecution other target⟩, ?_⟩
  intro r
  constructor
  · intro other
    rw [uniqueExecution other source]
    exact target
  · intro other
    rw [uniqueExecution other target]
    exact source

def downDeclaration (name xs acc i : Bytes) (annotated truth sub add : Bool) : Bytes :=
  ascii "def " ++ name ++ ascii "(" ++ xs ++ ascii ": list[int])" ++
    (if annotated then ascii " -> int" else []) ++ ascii ":\n    " ++ acc ++ ascii " = 0\n    " ++
    i ++ ascii " = len(" ++ xs ++ ascii ")\n    while " ++ i ++
    (if truth then [] else ascii " > 0") ++ ascii ":\n        " ++ i ++
    (if sub then ascii " = " ++ i ++ ascii " - 1" else ascii " -= 1") ++ ascii "\n        " ++
    acc ++ (if add then ascii " = " ++ acc ++ ascii " + " else ascii " += ") ++
    xs ++ ascii "[" ++ i ++ ascii "]\n    return " ++ acc

def downAccept (source name xs acc i claim : Bytes) (annotated truth sub add : Bool)
    (names : List Bytes) (constants : List (Option Int)) (words : Units)
    (doc : Option Bytes) (rules : List Bytes) : Bool :=
  let ids := [name,xs,acc,i]
  let plain := downDeclaration name xs acc i annotated truth sub add
  ids.all identifier && ids.eraseDups.length == 4 &&
    !([name,xs,i].contains (ascii "result")) &&
    !(ids.any fun n => ["range","len","list","int","sum"].any (fun k => n == ascii k)) &&
    (documented plain doc == some source ||
      (documented plain doc == some source.dropLast && source.getLast? == some 10)) &&
    (acceptedDomain xs rules || rules ==
      [xs ++ ascii " is a built-in list whose elements are all exact built-in integers",
       xs ++ ascii " is not modified by anything else during the call"]) &&
    [ascii "result == sum(" ++ xs ++ ascii ")", ascii "len(" ++ xs ++ ascii ") != 0 or result == 0",
     ascii "No side effects", ascii "No exceptions for valid inputs"].contains claim &&
    names == [ascii "len"] && constants == [none,some 0,some 1] &&
    words == downWords truth sub add

theorem downFrameFold {Heap Event : Type} (xs : List Int) (h : Heap) (events : List Event) :
    xs.foldr (fun x s => readOnlyAdd s x) (0,h,events) = (xs.sum,h,events) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih]; simp [readOnlyAdd,Int.add_comm]

def downFrame (xs : List Int) : Prop :=
  ∀ (Heap Event : Type) (h : Heap) (events : List Event),
    Total (descending xs (fun s x => some (readOnlyAdd s x))) (xs.length,0,h,events)
      (fun out => out.1 = xs.sum ∧ (xs.length = 0 → out.1 = 0) ∧ out.2 = (h,events))

theorem downFrameSound (xs : List Int) : downFrame xs := by
  intro Heap Event h events
  have run := descendingRun xs (fun x s => readOnlyAdd s x)
    (fun s x => some (readOnlyAdd s x)) (by intros; rfl) xs.length (by omega) (0,h,events)
  rw [List.take_length,downFrameFold] at run
  refine ⟨⟨_,run⟩,?_⟩
  intro out other
  rw [uniqueExecution other run]
  simp
  intro empty
  simp [empty]

def downCorrespondence (words : Units) (names : List Bytes) : Prop :=
  ∀ xs : List Int,
    let machine := downStep (words.map integerWord) names xs
    downFrame xs ∧ Total machine (0,none,none,[]) (fun r => r = xs.sum) ∧
    ∀ r, Run (pythonDown xs) (xs.length,0) r ↔ Run machine (0,none,none,[]) r

theorem downSound (truth sub add : Bool) :
    downCorrespondence (downWords truth sub add) [ascii "len"] := by
  have normalized : (downWords truth sub add).map integerWord = downWords truth false false := by
    cases truth <;> cases sub <;> cases add <;> rfl
  intro xs
  dsimp only
  rw [normalized]
  exact ⟨downFrameSound xs,downAgreement truth xs⟩

end AnyProof.Flow
