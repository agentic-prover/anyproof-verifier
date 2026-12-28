namespace AnyProof.Flow

/- In the second clang interval layout x9 is the pointer and x8 the
   remaining count. The state records roles, independent of register names.
   PCs 3 and 4 execute in reverse dataflow order. All other operations
   have the same operands after renaming, including the post-index store. -/
def swappedWords (op : Adjust) : List Nat :=
  [0x6b02003f,0x5400012a,0x93407c48,0xcb21c108,0x8b21c809,
   0xb940012a,op.selectWord 0x0b03014a 0x4b03014a 0x1b037d4a,0xb800452a,
   0xf1000508,0x54ffff81,0xd65f03c0]

def swappedStep (op : Adjust) (lo hi : Nat) (v : Int) : Step WriteState (List Int)
  | (3,p,n,x,f,xs) => some (.inl (4,p,armMinus n (armWiden lo).toNat,x,f,xs))
  | (4,_,n,x,f,xs) => some (.inl (5,reg64 ((armWiden lo).toNat*4),n,x,f,xs))
  | s => updateArm op .interval lo hi v s

theorem swapTail (op : Adjust) (lo hi : Nat) (v : Int) {s : WriteState} {out : List Int}
    (r : Run (updateArm op .interval lo hi v) s out)
    (pc : s.1 = 5 ∨ s.1 = 8 ∨ s.1 = 9 ∨ s.1 = 10) :
    Run (swappedStep op lo hi v) s out := by
  induction r with
  | @exit s y done =>
    obtain ⟨i,p,n,x,f,xs⟩ := s
    change i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 at pc
    rcases pc with rfl|rfl|rfl|rfl <;> exact .exit done
  | @more s t y move _ ih =>
    obtain ⟨i,p,n,x,f,xs⟩ := s
    change i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 at pc
    rcases pc with rfl|rfl|rfl|rfl <;> refine .more move (ih ?_)
    · simp [updateArm,updateWords] at move
      cases h : armRmw 0xb940010a (op.selectWord 0x0b03014a 0x4b03014a 0x1b037d4a)
          0xb800450a p v xs with
      | none => rw [h] at move; cases move
      | some ys => rw [h] at move; cases move; exact .inr (.inl rfl)
    · cases move
      exact .inr (.inr (.inl rfl))
    · cases f <;> cases move <;> simp
    · cases move

theorem swapRun (op : Adjust) (lo hi : Nat) (v : Int) (xs out : List Int)
    (r : Run (updateArm op .interval lo hi v) (writeEntry .interval hi xs) out) :
    Run (swappedStep op lo hi v) (writeEntry .interval hi xs) out := by
  have next {s t : WriteState} (run : Run (updateArm op .interval lo hi v) s out)
      (h : updateArm op .interval lo hi v s = some (.inl t)) :
      Run (updateArm op .interval lo hi v) t out := by
    cases run with
    | exit done => rw [h] at done; cases done
    | more step rest => rw [h] at step; cases step; exact rest
  let f := decide (armWiden lo ≥ armWiden hi)
  let n := (armWiden hi).toNat
  let p := reg64 ((armWiden lo).toNat*4)
  let d := armMinus n (armWiden lo).toNat
  have r1 := next (t := (1,0,0,0,f,xs)) r rfl
  apply Run.more (t := (1,0,0,0,f,xs)) rfl
  cases h : f <;> rw [h] at r1
  · have r2 := next (t := (2,0,0,0,false,xs)) r1 rfl
    have r3 := next (t := (3,0,n,0,false,xs)) r2 rfl
    have r4 := next (t := (4,p,n,0,false,xs)) r3 rfl
    have r5 := next (t := (5,p,d,0,false,xs)) r4 rfl
    exact .more rfl (.more rfl (.more rfl (.more rfl (swapTail op lo hi v r5 (.inl rfl)))))
  · have r10 := next (t := (10,0,0,0,true,xs)) r1 rfl
    exact .more rfl (swapTail op lo hi v r10 (.inr (.inr (.inr rfl))))

def inlineStep (op : Adjust) (l : WriteLayout) (swap : Bool) :=
  match l,swap with
  | .interval,true => swappedStep op
  | _,_ => updateArm op l

def inlineWords (op : Adjust) (l : WriteLayout) (swap : Bool) :=
  match l,swap with
  | .interval,true => swappedWords op
  | _,_ => updateWords op l

/- Both entries contain equal-length PC-relative leaf routines. Each relocation,
   unwind record and external symbol must point to its own start. -/
def machInlined (words second : List Nat) (helper caller : Bytes) (callerFirst callerString : Bool)
    (minos sdk : Nat) : Bytes :=
  let body := wordsLE words
  let n := body.length
  let pad := n*2
  let seg := pad+64
  let reloc := 392+seg
  let symoff := reloc+16
  let strings := if callerString then [0] ++ caller ++ [0] ++ helper ++ [0]
                 else [0] ++ helper ++ [0] ++ caller ++ [0]
  let all := strings ++ ascii "ltmp1" ++ [0] ++ ascii "ltmp0" ++ [0]
  let strtab := zfill all ((all.length+7)/8*8)
  let h := [(if callerString then caller.length+2 else 1),0x10f,0,0]
  let c := [(if callerString then 1 else helper.length+2),0x10f,n,0]
  wordsLE [0xfeedfacf,0x0100000c,0,1,4,360,8192,0,
    25,232,0,0,0,0,0,0,seg,0,392,0,seg,0,7,7,2,0] ++
  zfill (ascii "__text") 16 ++ zfill (ascii "__TEXT") 16 ++
  wordsLE [0,0,pad,0,392,2,0,0,0x80000400,0,0,0] ++
  zfill (ascii "__compact_unwind") 16 ++ zfill (ascii "__LD") 16 ++
  wordsLE [pad,0,64,0,392+pad,3,reloc,2,0x02000000,0,0,0,
    50,24,1,minos,sdk,0,2,24,symoff,4,symoff+64,strtab.length,11,80,0,2,2,2,4,0] ++
  List.replicate 48 0 ++ body ++ wordsLE second ++
  wordsLE [0,0,n,0x02000000,0,0,0,0, n,0,n,0x02000000,0,0,0,0,
    32,0x06000001,0,0x06000001,strings.length+6,0x10e,0,0,strings.length,0x20e,pad,0] ++
  wordsLE (if callerFirst then c ++ h else h ++ c) ++ strtab

/- The compiler may eliminate the caller's empty-range test. Prove that
   running the inlined loop on the skipped path has exactly the same effect. -/
theorem inlineAgreement (op : Adjust) (l : WriteLayout) (lang : ArrayLang)
    (g : EdgeTest) (swap : Bool) (ok : l.allowed lang = true) :
    updateMeaning op l lang ∧
    ∀ xs lo hi v, fillDomain l.mode xs lo hi → hi ≤ storeCap lang →
      hi ≤ 2305843009213693951 → fits32 v → remainingSafe op v hi lo xs →
      ∀ out, ((g.calls lo hi ∧ IndexedExec (adjustBody op hi v) lo xs out) ∨
          (¬ g.calls lo hi ∧ out = xs)) ↔
          Run (inlineStep op l swap lo hi v) (writeEntry l hi xs) out := by
  have loop := updateAgreement op l lang ok
  refine ⟨loop,?_⟩
  intro xs lo hi v dom cap size valid safe out
  obtain ⟨total,equiv⟩ := loop xs lo hi v dom cap size valid safe
  obtain ⟨y,r⟩ := total.1
  have alt : Run (inlineStep op l swap lo hi v) (writeEntry l hi xs) y := by
    cases l <;> cases swap <;> first | exact r | exact swapRun op lo hi v xs y r
  have same : Run (updateArm op l lo hi v) (writeEntry l hi xs) out ↔
      Run (inlineStep op l swap lo hi v) (writeEntry l hi xs) out :=
    ⟨fun a => (nativeUnique a r).symm ▸ alt,fun b => (nativeUnique b alt).symm ▸ r⟩
  apply Iff.trans _ same
  by_cases take : g.calls lo hi
  · simpa [take] using equiv out
  have empty : ¬ lo < hi := fun h => take ((earlyCorrespondence lo hi dom.1 g).mpr (.inr h))
  have stop : IndexedExec (adjustBody op hi v) lo xs xs := .stop (by simp [adjustBody,empty])
  simp only [take,false_and,not_false_eq_true,true_and,false_or]
  exact ⟨fun eq => eq.symm ▸ (equiv xs).mp stop,fun run => nativeUnique run ((equiv xs).mp stop)⟩

end AnyProof.Flow
