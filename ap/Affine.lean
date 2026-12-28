import Std

/- Pure arithmetic over at most three inputs. The fixed-width semantics
   deliberately rejects every intermediate overflow, including Java wrap. -/
namespace AffineVC
inductive Expr where
  | x | y | z | lit (n : Int)
  | plus (a b : Expr) | minus (a b : Expr) | neg (a : Expr)
  | left (k : Int) (a : Expr) | right (a : Expr) (k : Int)

structure Form where
  a : Int
  b : Int
  c : Int
  d : Int

def value (x y z : Int) : Expr → Int
  | .x => x
  | .y => y
  | .z => z
  | .lit k => k
  | .plus l r => value x y z l + value x y z r
  | .minus l r => value x y z l - value x y z r
  | .neg t => -value x y z t
  | .left k t => k * value x y z t
  | .right t k => value x y z t * k

def applyForm (f : Form) (x y z : Int) := f.a*x + f.b*y + f.c*z + f.d

def add (p q : Form) : Form := ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d⟩
def scale (k : Int) (p : Form) : Form := ⟨k*p.a, k*p.b, k*p.c, k*p.d⟩

def lower : Expr → Form
  | .x => ⟨1,0,0,0⟩
  | .y => ⟨0,1,0,0⟩
  | .z => ⟨0,0,1,0⟩
  | .lit n => ⟨0,0,0,n⟩
  | .plus l r => add (lower l) (lower r)
  | .minus l r => add (lower l) (scale (-1) (lower r))
  | .neg t => scale (-1) (lower t)
  | .left k t | .right t k => scale k (lower t)

theorem translationCorrect (e : Expr) (x y z : Int) :
    applyForm (lower e) x y z = value x y z e := by
  induction e <;> simp [lower, value, add, scale, applyForm] at * <;> grind

theorem certificateSound (src spec : Expr) (w : Form)
    (hs : lower src = w) (ht : lower spec = w) (x y z : Int) :
    value x y z src = value x y z spec := by
  rw [← translationCorrect, ← translationCorrect spec, hs, ht]

def fits (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647

def safe (x y z : Int) : Expr → Prop
  | .plus a b => safe x y z a ∧ safe x y z b ∧ fits (value x y z (.plus a b))
  | .minus a b => safe x y z a ∧ safe x y z b ∧ fits (value x y z (.minus a b))
  | .neg a => safe x y z a ∧ fits (value x y z (.neg a))
  | .left k t => fits k ∧ safe x y z t ∧ fits (value x y z (.left k t))
  | .right t k => safe x y z t ∧ fits k ∧ fits (value x y z (.right t k))
  | e => fits (value x y z e)

def returns32 (x y z : Int) (src : Expr) (r : Int) : Prop :=
  safe x y z src ∧ value x y z src = r

theorem checked32 (src spec : Expr) (w : Form)
    (hs : lower src = w) (ht : lower spec = w) (x y z : Int)
    (ok : safe x y z src) : returns32 x y z src (value x y z spec) :=
  ⟨ok, certificateSound src spec w hs ht x y z⟩
end AffineVC
