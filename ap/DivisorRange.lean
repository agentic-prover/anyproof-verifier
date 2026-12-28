namespace AnyProof.Flow

inductive DivCmp where
  | lt | le | gt | ge | eq | ne

def DivCmp.text : DivCmp → Bytes
  | .lt => ascii " < "
  | .le => ascii " <= "
  | .gt => ascii " > "
  | .ge => ascii " >= "
  | .eq => ascii " == "
  | .ne => ascii " != "

def DivCmp.test (c : DivCmp) (x y : Int) : Prop :=
  match c with
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y
  | .eq => x = y
  | .ne => x ≠ y

structure DivGuard where
  left : Option (DivCmp × Int)
  right : Option (DivCmp × Int)

-- Exhaustion emits a non-byte so a truncated number cannot match any input.
def divisorDigits : Nat → Nat → Bytes
  | 0, _ => [256]
  | fuel+1, n =>
    (if n < 10 then [] else divisorDigits fuel (n/10)) ++ [48+n%10]

def divisorText (n : Int) : Bytes :=
  (if n < 0 then [45] else []) ++ divisorDigits 10 n.natAbs

def DivGuard.rule (g : DivGuard) (name : Bytes) : Bytes :=
  (match g.left with
    | none => []
    | some (c,n) => divisorText n ++ c.text) ++ name ++
  (match g.right with
    | none => []
    | some (c,n) => c.text ++ divisorText n)

def DivGuard.holds (g : DivGuard) (v : Int) : Prop :=
  (match g.left with
    | none => True
    | some (c,n) => c.test n v) ∧
  (match g.right with
    | none => True
    | some (c,n) => c.test v n)

end AnyProof.Flow
