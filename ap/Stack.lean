import Std

-- A condition may read only some of the fixed function parameters.
set_option linter.unusedVariables false

/- Exact-integer semantics for the supported acyclic stack instructions.
   An absent result means a stack error or an unsupported division.
   A branch combines the comparison with its immediately following jump.
   Jump targets are expanded into the two continuations. -/
inductive Relation where
  | eq | ne | lt | le | gt | ge

inductive Program where
  | invalid
  | ret
  | push (value : Int) (next : Program)
  | bindLocal (next : Int → Program)
  | callOne (slot : Nat) (f : Int → Option Int) (next : Program)
  | callTwo (slot : Nat) (f : Int → Int → Option Int) (next : Program)
  | callThree (slot : Nat) (f : Int → Int → Int → Option Int) (next : Program)
  | neg (next : Program)
  | add (next : Program)
  | sub (next : Program)
  | mul (next : Program)
  | quotient (next : Program)
  | drop (next : Program)
  | swap (next : Program)
  | copySecond (next : Program)
  | branch (op : Relation) (yes no : Program)

def run : Program → List Int → Option Int
  | .ret, [x] => some x
  | .push x k, s => run k (x :: s)
  | .bindLocal k, x :: s => run (k x) s
  | .callOne _ f k, a :: s =>
    match f a with
    | some x => run k (x :: s)
    | none => none
  | .callTwo _ f k, b :: a :: s =>
    match f a b with
    | some x => run k (x :: s)
    | none => none
  | .callThree _ f k, c :: b :: a :: s =>
    match f a b c with
    | some x => run k (x :: s)
    | none => none
  | .neg k, x :: s => run k (-x :: s)
  | .add k, b :: a :: s => run k ((a + b) :: s)
  | .sub k, b :: a :: s => run k ((a - b) :: s)
  | .mul k, b :: a :: s => run k ((a * b) :: s)
  | .quotient k, b :: a :: s => if b > 0 then run k ((a / b) :: s) else none
  | .drop k, _ :: s => run k s
  | .swap k, b :: a :: s => run k (a :: b :: s)
  | .copySecond k, b :: a :: s => run k (a :: b :: a :: s)
  | .branch .eq y n, b :: a :: s => if a = b then run y s else run n s
  | .branch .ne y n, b :: a :: s => if a ≠ b then run y s else run n s
  | .branch .lt y n, b :: a :: s => if a < b then run y s else run n s
  | .branch .le y n, b :: a :: s => if a ≤ b then run y s else run n s
  | .branch .gt y n, b :: a :: s => if a > b then run y s else run n s
  | .branch .ge y n, b :: a :: s => if a ≥ b then run y s else run n s
  | _, _ => none

-- CPython 3.11/3.12 BINARY_OP (122), restricted to exact integers and
-- positive divisors. The top of the stack is the right operand.
def binarySpec (tag : Nat) : List Int → Option (List Int)
  | rhs :: lhs :: rest =>
    match tag with
    | 0 => some ((lhs + rhs) :: rest)
    | 2 => if 0 < rhs then some ((lhs / rhs) :: rest) else none
    | 5 => some ((lhs * rhs) :: rest)
    | 10 => some ((lhs - rhs) :: rest)
    | _ => none
  | _ => none

def binaryCorrect (tag : Nat) (emit : Program → Program) : Prop :=
  ∀ (k : Program) (s : List Int), run (emit k) s = (binarySpec tag s).bind (run k)

theorem addCorrect : binaryCorrect 0 .add := by
  intro k s
  match s with
  | [] | [_] | _ :: _ :: _ => simp [binarySpec, run]

theorem subCorrect : binaryCorrect 10 .sub := by
  intro k s
  match s with
  | [] | [_] | _ :: _ :: _ => simp [binarySpec, run]

theorem mulCorrect : binaryCorrect 5 .mul := by
  intro k s
  match s with
  | [] | [_] | _ :: _ :: _ => simp [binarySpec, run]

theorem divCorrect : binaryCorrect 2 .quotient := by
  intro k s
  match s with
  | [] | [_] => simp [binarySpec, run]
  | rhs :: lhs :: rest =>
    by_cases h : 0 < rhs <;> simp [binarySpec, run, h]

@[simp]
def checkedBinary (tag : Nat) (emit : Program → Program)
    (_proof : binaryCorrect tag emit) (k : Program) : Program := emit k

#print axioms addCorrect
#print axioms subCorrect
#print axioms mulCorrect
#print axioms divCorrect

-- CPython COMPARE_OP (107). The 3.12 argument includes a low comparison mask.
def branchCode (minor : Nat) (op : Relation) : Nat :=
  match minor, op with
  | 11, .lt => 0
  | 11, .le => 1
  | 11, .eq => 2
  | 11, .ne => 3
  | 11, .gt => 4
  | 11, .ge => 5
  | 12, .lt => 2
  | 12, .le => 26
  | 12, .eq => 40
  | 12, .ne => 55
  | 12, .gt => 68
  | 12, .ge => 92
  | _, _ => 256

-- Evaluate the numeric comparison, then pop its truth value and branch.
def branchSpec (code jump : Nat) (target fall : Program) : List Int → Option Int
  | rhs :: lhs :: rest =>
    let test := match code with
      | 0 => decide (lhs < rhs)
      | 1 => decide (lhs ≤ rhs)
      | 2 => decide (lhs = rhs)
      | 3 => decide (lhs ≠ rhs)
      | 4 => decide (lhs > rhs)
      | 5 => decide (lhs ≥ rhs)
      | _ => false
    if jump == 115 then
      if test then run target rest else run fall rest
    else
      if test then run fall rest else run target rest
  | _ => none

-- The proof arguments bind the two emitted continuations to physical byte
-- offsets. Each forward jump counts two-byte code units after the instruction.
@[simp]
def checkedBranch (minor tag jump pc delta targetPC fallPC : Nat)
    (op : Relation) (onTrue : Bool)
    (_valid : (minor = 11 ∨ minor = 12) ∧ tag = branchCode minor op ∧
              jump = (if onTrue then 115 else 114) ∧
              targetPC = pc + 2 + 2 * delta ∧ fallPC = pc + 2)
    (target fall : Program) : Program :=
  if onTrue then .branch op target fall else .branch op fall target

theorem branchCorrect (minor tag jump pc delta targetPC fallPC : Nat)
    (op : Relation) (onTrue : Bool)
    (valid : (minor = 11 ∨ minor = 12) ∧ tag = branchCode minor op ∧
              jump = (if onTrue then 115 else 114) ∧
              targetPC = pc + 2 + 2 * delta ∧ fallPC = pc + 2)
    (target fall : Program) (s : List Int) :
    run (checkedBranch minor tag jump pc delta targetPC fallPC op onTrue valid target fall) s =
      branchSpec (if minor = 12 then tag / 16 else tag) jump target fall s := by
  obtain ⟨h, rfl, rfl, rfl, rfl⟩ := valid
  have decode : (if minor = 12 then branchCode minor op / 16 else branchCode minor op)
      = branchCode 11 op := by
    rcases h with rfl | rfl <;> cases op <;> rfl
  rw [decode]
  cases onTrue <;> cases op <;>
    match s with
    | [] | [_] => rfl
    | _ :: _ :: _ => simp [branchCode, branchSpec, run]

#print axioms branchCorrect

-- Decode a complete acyclic block from physical code units. The cursor is the
-- head of the remaining stream. No disassembler labels or emitted edges enter
-- this decoder. Fuel bounds recursion and cannot make a failed decode succeed.
def decodeBranch (minor tag : Nat) : Option Relation :=
  match (if minor = 12 then tag / 16 else tag) with
  | 0 => some .lt
  | 1 => some .le
  | 2 => some .eq
  | 3 => some .ne
  | 4 => some .gt
  | 5 => some .ge
  | _ => none

def storeLocal (next : Int → Option Program) : Program :=
  .bindLocal (fun x => (next x).getD .invalid)

-- A decoder failure beneath a binder cannot produce a successful return.
theorem storeCorrect (next : Int → Option Program) (s : List Int) :
    run (storeLocal next) s = (match s with
      | [] => none
      | x :: rest => (next x).bind (fun p => run p rest)) := by
  cases s with
  | nil => rfl
  | cons x rest =>
    cases h : next x <;> simp [storeLocal, run, h]

#print axioms storeCorrect

-- Keep the numeric name slot even for extensionally identical functions.
inductive Helper where
  | one (f : Int → Option Int)
  | two (f : Int → Int → Option Int)
  | three (f : Int → Int → Int → Option Int)

def callStep (slot : Nat) (helper : Helper) (k : Program) : Program :=
  match helper with
  | .one f => .callOne slot f k
  | .two f => .callTwo slot f k
  | .three f => .callThree slot f k

def applyHelper : Helper → List Int → Option (Int × List Int)
  | .one f, a :: s => (f a).map (fun x => (x, s))
  | .two f, b :: a :: s => (f a b).map (fun x => (x, s))
  | .three f, c :: b :: a :: s => (f a b c).map (fun x => (x, s))
  | _, _ => none

theorem callCorrect (slot : Nat) (helper : Helper) (k : Program) (s : List Int) :
    run (callStep slot helper k) s =
      (applyHelper helper s).bind (fun r => run k (r.1 :: r.2)) := by
  match helper, s with
  | .one f, a :: rest => cases h : f a <;> simp [callStep, run, applyHelper, h]
  | .two f, b :: a :: rest => cases h : f a b <;> simp [callStep, run, applyHelper, h]
  | .three f, c :: b :: a :: rest => cases h : f a b c <;> simp [callStep, run, applyHelper, h]
  | .one _, [] | .two _, [] | .two _, [_] | .three _, [] | .three _, [_] | .three _, [_, _] => rfl

#print axioms callCorrect

def decodeCall (slot arity : Nat) (helpers : List (Option Helper)) (k : Program) : Option Program := do
  let helper ← helpers[slot]?.join
  let count := match helper with
    | .one _ => 1
    | .two _ => 2
    | .three _ => 3
  if arity = count then some (callStep slot helper k) else none

def decodeAt (minor : Nat) (constants names : List (Option Int)) (helpers : List (Option Helper)) :
    Nat → List (Option Int) → List Nat → List (Nat × Nat) → Option Program
  | 0, _, _, _ | _, _, _, [] => none
  | fuel + 1, fast, pending, (op, arg) :: rest => do
    let resumeWith := decodeAt minor constants names helpers fuel fast
    let next := resumeWith pending
    match op with
    | 151 | 9 => next rest
    | 83 => if pending.isEmpty then some .ret else none
    | 116 =>
      if arg % 2 != 1 then none else
        resumeWith (arg / 2 :: pending) (rest.drop (if minor = 11 then 5 else 4))
    | 166 =>
      let slot :: outer := pending | none
      let (0, 0) :: (171, count) :: tail := rest | none
      if minor = 11 && arg == count then
        decodeCall slot count helpers (← resumeWith outer (tail.drop 4))
      else none
    | 171 =>
      let slot :: outer := pending | none
      if minor = 12 then decodeCall slot arg helpers (← resumeWith outer (rest.drop 3))
      else none
    | 100 => return .push (← constants[arg]?.join) (← next rest)
    | 121 => if minor = 12 && pending.isEmpty then return .push (← constants[arg]?.join) .ret else none
    | 124 => return .push (← fast[arg]?.join) (← next rest)
    | 125 =>
      -- A fresh slot is bound to the actual popped value. A failed decode
      -- under the binder cannot be mistaken for an ordinary return.
      if arg = fast.length && pending.isEmpty then
        return storeLocal (fun x =>
          decodeAt minor constants names helpers fuel (fast ++ [some x]) [] rest)
      else none
    | 101 => return .push (← names[arg]?.join) (← next rest)
    | 110 => next (rest.drop arg)
    | 107 =>
      let rel ← decodeBranch minor arg
      let caches := if minor = 12 then 1 else 2
      let (jump, delta) :: tail := rest.drop caches | none
      let dest ← next (tail.drop delta)
      let fall ← next tail
      match jump with
      | 114 => return .branch rel fall dest
      | 115 => return .branch rel dest fall
      | _ => none
    | 122 =>
      let tail ← next (rest.drop 1)
      match arg with
      | 0 => return .add tail
      | 2 => return .quotient tail
      | 5 => return .mul tail
      | 10 => return .sub tail
      | _ => none
    | 120 => if arg = 2 then return .copySecond (← next rest) else none
    | 99 => if arg = 2 then return .swap (← next rest) else none
    | 11 => return .neg (← next rest)
    | 1 => return .drop (← next rest)
    | _ => none

@[simp]
def checkedProgram (minor : Nat) (constants fast names : List (Option Int))
    (helpers : List (Option Helper)) (stream : List (Nat × Nat)) (p : Program)
    (_valid : decodeAt minor constants names helpers stream.length fast [] stream = some p) : Program := p

-- A second semantics for concrete code units. The program counter counts
-- words from the start. This evaluator never constructs or runs a Program.
-- The saved stack depth delimits each pending call's arguments.
def executeWords (minor : Nat) (constants names : List (Option Int))
    (helpers : List (Option Helper)) (words : List (Nat × Nat)) :
    Nat → Nat → List (Option Int) → List (Nat × Nat) → List Int → Option Int
  | 0, _, _, _, _ => none
  | fuel + 1, pc, locals, calls, s => do
    let (op, arg) ← words[pc]?
    let resume := executeWords minor constants names helpers words fuel
    let go := fun dest => resume dest locals calls
    let step := go (pc + 1)
    match op, s with
    | 151, _ | 9, _ => step s
    | 83, [x] => if calls.isEmpty then some x else none
    | 121, [] => if minor = 12 && calls.isEmpty then constants[arg]?.join else none
    | 100, _ => step ((← constants[arg]?.join) :: s)
    | 101, _ => step ((← names[arg]?.join) :: s)
    | 124, _ => step ((← locals[arg]?.join) :: s)
    | 125, x :: xs =>
      if arg = locals.length && calls.isEmpty then
        resume (pc + 1) (locals ++ [some x]) calls xs
      else none
    | 11, x :: xs => step (-x :: xs)
    | 1, _ :: xs => step xs
    | 99, x :: y :: xs => if arg = 2 then step (y :: x :: xs) else none
    | 120, x :: y :: xs => if arg = 2 then step (y :: x :: y :: xs) else none
    | 122, b :: a :: xs =>
      let cont := go (pc + 2)
      match arg with
      | 0 => cont ((a + b) :: xs)
      | 2 => if b > 0 then cont ((a / b) :: xs) else none
      | 5 => cont ((a * b) :: xs)
      | 10 => cont ((a - b) :: xs)
      | _ => none
    | 110, _ => go (pc + 1 + arg) s
    | 107, b :: a :: xs =>
      let j := pc + (if minor = 11 then 3 else 2)
      let (jump, delta) ← words[j]?
      if jump != 114 && jump != 115 then none else
        let yes := go (j + 1 + if jump = 115 then delta else 0)
        let no := go (j + 1 + if jump = 114 then delta else 0)
        match minor, arg with
        | 11, 0 | 12, 2 => if a < b then yes xs else no xs
        | 11, 1 | 12, 26 => if a ≤ b then yes xs else no xs
        | 11, 2 | 12, 40 => if a = b then yes xs else no xs
        | 11, 3 | 12, 55 => if a ≠ b then yes xs else no xs
        | 11, 4 | 12, 68 => if a > b then yes xs else no xs
        | 11, 5 | 12, 92 => if a ≥ b then yes xs else no xs
        | _, _ => none
    | 116, _ =>
      if arg % 2 = 1 then
        resume (pc + if minor = 11 then 6 else 5) locals ((arg / 2, s.length) :: calls) s
      else none
    | 166, _ | 171, _ =>
      let (slot, base) :: outer := calls | none
      let dest ← match minor, op with
        | 11, 166 => if words[pc + 2]? = some (171, arg) then some (pc + 7) else none
        | 12, 171 => some (pc + 4)
        | _, _ => none
      if s.length != base + arg then none else
        let k := resume dest locals outer
        match ← helpers[slot]?.join, arg, s with
        | .one f, 1, x :: xs => match f x with
          | some r => k (r :: xs)
          | none => none
        | .two f, 2, y :: x :: xs => match f x y with
          | some r => k (r :: xs)
          | none => none
        | .three f, 3, z :: y :: x :: xs => match f x y z with
          | some r => k (r :: xs)
          | none => none
        | _, _, _ => none
    | _, _ => none
