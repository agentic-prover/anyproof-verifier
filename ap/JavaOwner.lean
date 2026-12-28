namespace AnyProof.Flow

/- Reconstruct the exact declaration prefix before handing the remaining
   source bytes to the existing class grammar. An empty body cannot match. -/
def namedJavaBody (parts : List Bytes) (pub : Bool) (source : Bytes) : Bytes :=
  let trim := fun (s : Bytes) => s.dropWhile (fun b => [9,10,13,32].contains b)
  let header := if parts.isEmpty then [] else ascii "package " ++ List.intercalate [46] parts ++ [59]
  let src := trim source
  let rest := trim (src.drop header.length)
  let modifier := if pub then ascii "public " else []
  let body := trim (rest.drop modifier.length)
  if parts.all (AffineVC.bindingAllowed .java) && src.take header.length == header &&
      rest.take modifier.length == modifier && (!pub || body.take 5 == ascii "class")
    then body else []

end AnyProof.Flow
