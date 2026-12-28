namespace AffineVC

/-- Additional exact spellings for local, normally returning size functions.
    Parameter references are compared with the names parsed from the source. -/
def sizeAlias (names : Words) (kind text canonical : WordBytes) : Bool :=
  match names with
  | [a,b] =>
    (kind == asciiWord "effects" && canonical == asciiWord "No side effects" &&
      (text == asciiWord "No mutable state is read or changed." ||
       text == (asciiWord "none: pure function of " ++ a ++ asciiWord " and " ++ b))) ||
    (kind == asciiWord "raises" && canonical == asciiWord "No exceptions" &&
      [asciiWord "None", asciiWord "nothing"].contains text)
  | _ => false

end AffineVC
