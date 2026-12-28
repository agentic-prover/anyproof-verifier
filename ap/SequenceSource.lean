/- This is a closed CPython 3.12 fragment. Compare both representations
   against one traversal, including all branch destinations and cache slots. -/
namespace AnyProof.Flow

abbrev Bytes := List Nat
abbrev Units := List (Nat × Nat)
def ascii (s : String) : Bytes := s.toList.map Char.toNat

inductive Traversal where
  | each | indexedFor | indexedWhile
  deriving BEq

def letter (n : Nat) := (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95

def identifier : Bytes → Bool
  | [] => false
  | n::ns => letter n && ns.all (fun c => letter c || (48 ≤ c && c ≤ 57))

def declaration (name xs acc i : Bytes) (mode : Traversal) (annotated : Bool) : Bytes :=
  let head := ascii "def " ++ name ++ ascii "(" ++ xs ++ ascii ": list[int])" ++
    (if annotated then ascii " -> int" else []) ++ ascii ":\n    " ++ acc ++ ascii " = 0\n    "
  let rhs := xs ++ ascii "[" ++ i ++ ascii "]"
  let body := match mode with
    | .each => ascii "for " ++ i ++ ascii " in " ++ xs ++ ascii ":\n        " ++ acc ++ ascii " += " ++ i
    | .indexedFor => ascii "for " ++ i ++ ascii " in range(len(" ++ xs ++
        ascii ")):\n        " ++ acc ++ ascii " += " ++ rhs
    | .indexedWhile => i ++ ascii " = 0\n    while " ++ i ++ ascii " < len(" ++ xs ++
        ascii "):\n        " ++ acc ++ ascii " += " ++ rhs ++ ascii "\n        " ++ i ++ ascii " += 1"
  head ++ body ++ ascii "\n    return " ++ acc

def instructionShape (mode : Traversal) : List Bytes × List (Option Int) × Units :=
  let init : Units := [(151,0),(100,1),(125,1)]
  let finish : Units := [(124,1),(83,0)]
  let cache : Units := [(0,0),(0,0),(0,0),(0,0)]
  let invoke : Units := [(171,1),(0,0),(0,0),(0,0)]
  let add : Units := [(122,13),(0,0),(125,1)]
  let lookup : Units := [(124,1),(124,0),(124,2),(25,0),(0,0)] ++ add
  let test : Units := [(124,2),(116,1)] ++ cache ++ [(124,0)] ++ invoke ++ [(107,2),(0,0)]
  match mode with
  | .each => ([], [none,some 0], init ++ [(124,0),(68,0),(93,7),(0,0),(125,2),(124,1),(124,2)] ++
         add ++ [(140,9),(4,0)] ++ finish)
  | .indexedFor => ([ascii "range", ascii "len"], [none,some 0], init ++ [(116,1)] ++ cache ++
         [(116,3)] ++ cache ++ [(124,0)] ++ invoke ++ invoke ++ [(68,0),(93,10),(0,0),(125,2)] ++
         lookup ++ [(140,12),(4,0)] ++ finish)
  | .indexedWhile => ([ascii "len"], [none,some 0,some 1], init ++ [(100,1),(125,2)] ++ test ++
         [(114,28)] ++ lookup ++ [(124,2),(100,2),(122,13),(0,0),(125,2)] ++ test ++
         [(114,1),(140,28)] ++ finish)

def agrees (source name xs acc i claim : Bytes) (mode : Traversal) (annotated : Bool)
    (names : List Bytes) (constants : List (Option Int)) (words : Units) : Bool :=
  let ids := [name,xs,acc,i]
  let text := declaration name xs acc i mode annotated
  ids.all identifier && ids.eraseDups.length == 4 &&
    !(ids.any fun n => ["range","len","list","int","sum","result"].any (fun k => n == ascii k)) &&
    (source == text || source == text ++ [10]) &&
    claim == ascii "result == sum(" ++ xs ++ ascii ")" &&
    (names,constants,words) == instructionShape mode

def sequenceContract (source name xs acc i claim : Bytes) (mode : Traversal) (annotated : Bool)
    (names : List Bytes) (constants : List (Option Int)) (words : Units) : Prop :=
  agrees source name xs acc i claim mode annotated names constants words = true ∧
  ∀ items : List Int, Total (indexed items (fun a b => some (a + b))) (0,0) (fun r => r = items.sum)

end AnyProof.Flow
