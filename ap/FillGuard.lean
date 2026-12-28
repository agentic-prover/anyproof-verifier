namespace AnyProof.Flow

inductive ListExit where
  | empty | noCount | zero | nonpositive | same | reverse | ge | le
  deriving DecidableEq

def ListExit.mode : ListExit → FillMode
  | .empty => .whole
  | .noCount | .zero | .nonpositive => .leading
  | _ => .interval

def ListExit.condition (f : FillNames) : ListExit → Bytes
  | .empty => ascii "not " ++ f.buf
  | .noCount => ascii "not " ++ f.hi
  | .zero => f.hi ++ ascii " == 0"
  | .nonpositive => f.hi ++ ascii " <= 0"
  | .same => f.lo ++ ascii " == " ++ f.hi
  | .reverse => f.hi ++ ascii " == " ++ f.lo
  | .ge => f.lo ++ ascii " >= " ++ f.hi
  | .le => f.hi ++ ascii " <= " ++ f.lo

def ListExit.test (xs : List Int) (lo hi : Nat) : ListExit → Bool
  | .empty => xs.isEmpty
  | .noCount | .zero => hi == 0
  | .nonpositive => decide (hi ≤ 0)
  | .same => lo == hi
  | .reverse => hi == lo
  | .ge => decide (lo ≥ hi)
  | .le => decide (hi ≤ lo)

def ListExit.header (g : ListExit) : Units :=
  let cmp := fun a b op => [(151,0),a,b,(107,op),(0,0),(114,1),(121,0)]
  match g with
  | .empty => [(151,0),(124,0),(115,1),(121,0)]
  | .noCount => [(151,0),(124,1),(115,1),(121,0)]
  | .zero => cmp (124,1) (100,1) 40
  | .nonpositive => cmp (124,1) (100,1) 26
  | .same => cmp (124,1) (124,2) 40
  | .reverse => cmp (124,2) (124,1) 40
  | .ge => cmp (124,1) (124,2) 92
  | .le => cmp (124,2) (124,1) 26

/- CPython 3.12 basic block. POP_JUMP_IF_TRUE skips RETURN_CONST on
   truthy input. POP_JUMP_IF_FALSE does so on a false comparison.
   The single code unit jump lands exactly at the range loop. -/
def exitBlock (m : FillMode) (xs : List Int) (lo hi : Nat) : Units → Option Bool
  | [(151,0),(124,0),(115,1),(121,0)] =>
    if m == .whole then some (xs.length == 0) else none
  | [(151,0),(124,1),(115,1),(121,0)] =>
    if m == .leading then some (hi == 0) else none
  | [(151,0),a,b,(107,op),(0,0),(114,1),(121,0)] => do
    let load : Nat × Nat → Option Nat := fun ins =>
      match m, ins with
      | .leading, (100,1) => some 0
      | .leading, (124,1) | .interval, (124,2) => some hi
      | .interval, (124,1) => some lo
      | _, _ => none
    let x ← load a
    let y ← load b
    match op with
    | 40 => some (x == y)
    | 26 => some (decide (x ≤ y))
    | 92 => some (decide (x ≥ y))
    | _ => none
  | _ => none

/- Rebase the untouched loop at its entry. RESUME is the initial
   no-op of the standalone loop model. All loop jumps are relative. -/
def loopBlock (g : ListExit) (words : Units) : Units :=
  (151,0) :: words.drop g.header.length

def exitAccept (g : ListExit) (m : FillMode) (f : FillNames) (src body : Bytes)
    (locals globals baseLocals baseGlobals : List Bytes) (consts : List (Option Int))
    (words base : Units) : Bool :=
  let cut := (body.takeWhile (· != 10)).length
  m == g.mode && locals == baseLocals && globals == baseGlobals &&
    consts == (if g == .zero || g == .nonpositive then [none,some 0] else [none]) &&
    words.take g.header.length == g.header && loopBlock g words == base &&
    src == body.take cut ++ ascii "\n    if " ++ g.condition f ++ ascii ":\n        return" ++ body.drop cut

theorem exitExact (g : ListExit) (xs : List Int) (lo hi : Nat)
    (dom : fillDomain g.mode xs lo hi) :
    exitBlock g.mode xs lo hi g.header = some (g.test xs lo hi) ∧
    (g.test xs lo hi = true ↔ lo = hi) := by
  cases g <;> simp [ListExit.mode, ListExit.header, ListExit.test, exitBlock, fillDomain] at dom ⊢
  case empty =>
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · cases xs <;> rfl
    · cases xs <;> simp_all <;> omega
  case noCount => exact ⟨rfl, by omega⟩
  all_goals omega

end AnyProof.Flow

namespace AnyProof.Flow

def ExitRun (g : ListExit) (words : Units) (xs : List Int) (lo hi : Nat)
    (body : List Int × Option Int → Prop) (out : List Int × Option Int) : Prop :=
  match exitBlock g.mode xs lo hi (words.take g.header.length) with
  | none => False
  | some true => out = (xs,none)
  | some false => body out

def exitMeaning (g : ListExit) (words : Units) (xs : List Int) (lo hi : Nat)
    (update : Nat → Int → Int) (body : List Int × Option Int → Prop)
    (source : List Int → Prop) : Prop :=
  let run := ExitRun g words xs lo hi body
  (∃ out, run out) ∧
  (∀ out, run out → out.2 = none ∧ changedOnly xs lo hi update out.1) ∧
  ∀ out, (if g.test xs lo hi then out = xs else source out) ↔ run (out,none)

theorem liftExit (g : ListExit) (words : Units) (xs : List Int) (lo hi : Nat)
    (update : Nat → Int → Int) (body : List Int × Option Int → Prop) (source : List Int → Prop)
    (prefixOK : words.take g.header.length = g.header) (dom : fillDomain g.mode xs lo hi)
    (total : (∃ y, body y) ∧ ∀ y, body y → y.2 = none ∧ changedOnly xs lo hi update y.1)
    (same : ∀ out, source out ↔ body (out,none)) :
    exitMeaning g words xs lo hi update body source := by
  obtain ⟨block,empty⟩ := exitExact g xs lo hi dom
  unfold exitMeaning
  dsimp only
  cases h : g.test xs lo hi with
  | false =>
    simp only [ExitRun,prefixOK,block,h,Bool.false_eq_true,if_false]
    exact ⟨total.1,total.2,same⟩
  | true =>
    have eq := empty.mp h
    have unchanged : changedOnly xs lo hi update xs :=
      ⟨rfl,fun j => by rw [if_neg (by omega)]⟩
    simp [ExitRun,prefixOK,block,h,unchanged]

end AnyProof.Flow
