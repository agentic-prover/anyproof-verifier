namespace AnyProof.Flow

-- Contract words are rendered in their own lexical scope. The same
-- positional roles supply the array, bounds and operand in both scopes.
def updatePost (m : FillMode) (op : Adjust) (f : FillNames) : Bytes :=
  let w := ascii
  let lo := if m == .interval then f.lo else w "0"
  let hi := if m == .whole then w "len(" ++ f.buf ++ w ")" else f.hi
  let name := if op == .mul then w "mul" else if op == .add then w "add" else w "sub"
  f.buf ++ w " == " ++ name ++ w "_range(old(" ++ f.buf ++ w "), " ++ lo ++ w ", " ++
    hi ++ w ", " ++ f.val ++ w ")"

def boundCall (lang : ArrayLang) (m : FillMode) (op : Adjust) (compound : Bool)
    (owner : Bytes) (h c : FillNames) (style : StoreStyle) (cut : Nat)
    (exported : Bool) (raw symbol claim : Bytes) (domain : List Bytes) : Bool :=
  let dialect := match lang with
    | .c => AffineVC.Dialect.c
    | .cpp => .cpp
    | .java => .java
    | .rust => .rust
  let java := lang == .java
  let qualify := fun n => if java then owner ++ [46] ++ n else n
  let before := raw.take cut
  let params := c.buf :: fillArgs m c
  let reserved := ["each","and","old","len","writable","result","i32","usize","fill_range",
                   "add_range","sub_range","mul_range","fits_add32","fits_sub32","fits_mul32"]
  (op == .add || op == .sub || op == .mul) && before.getLast? == some 125 && !raw.contains 47 &&
    c.fn != h.fn && AffineVC.functionAllowed dialect c.fn && symbol == qualify c.fn &&
    params.all (AffineVC.bindingAllowed dialect) && params.eraseDups.length == params.length &&
    !params.contains h.fn && !params.any (fun n => reserved.any (fun k => n == ascii k)) &&
    adjustAccept lang m op compound owner h style (before ++ (if java then [125] else []))
      (qualify h.fn) (updatePost m op h) domain &&
    fillSource lang (raw.drop cut) == some (forwardingTokens lang m { c with fn := h.fn } c.fn exported) &&
    claim == updatePost m op c

end AnyProof.Flow
