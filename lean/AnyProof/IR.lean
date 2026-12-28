/-
AIR in Lean: the scalar fragment of the AnyProof intermediate representation
(ap/engine/ir.py, semantics version air-0.1) and its reference semantics.

Covered: mathematical integers and booleans, every arithmetic, comparison and
logical operator of AIR, assignment, and the four terminators. Not covered
yet: the heap, strings, dictionaries, calls, quantifiers, bit operations.

Variables and block labels are numbered by the exporter. A function is a map
from labels to blocks; `run` executes it with a step budget.
-/
namespace AnyProof

inductive Val where
  | int (i : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

inductive Expr where
  | const (v : Int)
  | tt | ff
  | var (x : Nat)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | neg (a : Expr)
  | fdiv (a b : Expr) | fmod (a b : Expr) | tdiv (a b : Expr) | trem (a b : Expr)
  | wrap (width : Nat) (signed : Bool) (a : Expr)
  | eq (a b : Expr) | ne (a b : Expr)
  | lt (a b : Expr) | le (a b : Expr) | gt (a b : Expr) | ge (a b : Expr)
  | and (a b : Expr) | or (a b : Expr) | not (a : Expr) | implies (a b : Expr)
  | ite (c a b : Expr)
  deriving Repr

abbrev Env := Nat → Val

def Env.set (env : Env) (x : Nat) (v : Val) : Env := fun y => if y = x then v else env y

/-- Reduce an integer into a fixed-width range, as `ir.wrap` does. -/
def wrapInt (width : Nat) (signed : Bool) (a : Int) : Int :=
  let m : Int := 2 ^ width
  let r := a % m
  if signed && decide (r ≥ m / 2) then r - m else r

def intOp (f : Int → Int → Int) : Option Val → Option Val → Option Val
  | some (.int a), some (.int b) => some (.int (f a b))
  | _, _ => none

def cmpOp (f : Int → Int → Bool) : Option Val → Option Val → Option Val
  | some (.int a), some (.int b) => some (.bool (f a b))
  | _, _ => none

def boolOp (f : Bool → Bool → Bool) : Option Val → Option Val → Option Val
  | some (.bool a), some (.bool b) => some (.bool (f a b))
  | _, _ => none

def eqOp (neg : Bool) : Option Val → Option Val → Option Val
  | some (.int a), some (.int b) => some (.bool (neg != decide (a = b)))
  | some (.bool a), some (.bool b) => some (.bool (neg != decide (a = b)))
  | _, _ => none

/-- Expressions are total and pure: `none` only for an ill-typed term. Division
by zero cannot be reached in lowered code (it is guarded by a branch to a trap);
here it takes Lean's value, as `ir.ev` is never asked. -/
def eval (env : Env) : Expr → Option Val
  | .const v => some (.int v)
  | .tt => some (.bool true)
  | .ff => some (.bool false)
  | .var x => some (env x)
  | .add a b => intOp (· + ·) (eval env a) (eval env b)
  | .sub a b => intOp (· - ·) (eval env a) (eval env b)
  | .mul a b => intOp (· * ·) (eval env a) (eval env b)
  | .neg a => intOp (· - ·) (some (.int 0)) (eval env a)
  | .fdiv a b => intOp Int.fdiv (eval env a) (eval env b)
  | .fmod a b => intOp Int.fmod (eval env a) (eval env b)
  | .tdiv a b => intOp Int.tdiv (eval env a) (eval env b)
  | .trem a b => intOp Int.tmod (eval env a) (eval env b)
  | .wrap w s a => intOp (fun x _ => wrapInt w s x) (eval env a) (some (.int 0))
  | .eq a b => eqOp false (eval env a) (eval env b)
  | .ne a b => eqOp true (eval env a) (eval env b)
  | .lt a b => cmpOp (fun x y => decide (x < y)) (eval env a) (eval env b)
  | .le a b => cmpOp (fun x y => decide (x ≤ y)) (eval env a) (eval env b)
  | .gt a b => cmpOp (fun x y => decide (x > y)) (eval env a) (eval env b)
  | .ge a b => cmpOp (fun x y => decide (x ≥ y)) (eval env a) (eval env b)
  | .and a b => boolOp (· && ·) (eval env a) (eval env b)
  | .or a b => boolOp (· || ·) (eval env a) (eval env b)
  | .not a => boolOp (fun x _ => !x) (eval env a) (some (.bool true))
  | .implies a b => boolOp (fun x y => !x || y) (eval env a) (eval env b)
  | .ite c a b =>
    match eval env c with
    | some (.bool true) => eval env a
    | some (.bool false) => eval env b
    | _ => none

inductive Stmt where
  | assign (x : Nat) (e : Expr)
  deriving Repr

inductive Term where
  | goto (l : Nat)
  | br (c : Expr) (t f : Nat)
  | ret (e : Option Expr)
  | trap (kind : String) (line : Nat)
  deriving Repr

structure Block where
  stmts : List Stmt
  term : Term

abbrev Program := Nat → Option Block

inductive Outcome where
  | ret (v : Option Val)
  | trap (kind : String) (line : Nat)
  | stuck          -- an ill-typed term or a missing block: never produced by lowered code
  | fuel           -- the step budget ran out
  deriving Repr, DecidableEq

def exec (env : Env) : List Stmt → Option Env
  | [] => some env
  | .assign x e :: rest =>
    match eval env e with
    | some v => exec (env.set x v) rest
    | none => none

/-- One unit of fuel per block entered. -/
def run (p : Program) : Nat → Nat → Env → Outcome
  | 0, _, _ => .fuel
  | n + 1, l, env =>
    match p l with
    | none => .stuck
    | some b =>
      match exec env b.stmts with
      | none => .stuck
      | some env' =>
        match b.term with
        | .goto l' => run p n l' env'
        | .br c t f =>
          match eval env' c with
          | some (.bool true) => run p n t env'
          | some (.bool false) => run p n f env'
          | _ => .stuck
        | .ret none => .ret none
        | .ret (some e) =>
          match eval env' e with
          | some v => .ret (some v)
          | none => .stuck
        | .trap k line => .trap k line

/-- Truth of a clause in an environment. -/
def holds (env : Env) (e : Expr) : Prop := eval env e = some (.bool true)

theorem tdiv_two (a : Int) : a.tdiv 2 = if 0 ≤ a then a / 2 else -((-a) / 2) := by
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by assumption)
  · rw [show a = -(-a) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; simp

end AnyProof
