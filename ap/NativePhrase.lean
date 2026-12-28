/- An empty observation trace excludes every listed event. Additional
   wording is accepted only for complete pairs in this closed vocabulary. -/
namespace AffineVC

def absentEvent (term : WordBytes) : Bool :=
  [asciiWord "side effects", asciiWord "allocations", asciiWord "library calls",
   asciiWord "writes", asciiWord "I/O"].contains term

def noEventPair (claim a b : WordBytes) : Prop :=
  absentEvent a = true ∧ absentEvent b = true ∧
  claim = asciiWord "No " ++ a ++ asciiWord " or " ++ b

end AffineVC
