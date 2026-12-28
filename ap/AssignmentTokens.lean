namespace AffineVC

/- Match one explicit local addition. The complete loop reader still
   validates the prefix, operand, return and all remaining tokens. -/
def assignmentTokens : Words → Option Words
  | [] => none
  | dst::[61]::src::[43]::k::rest => do
    if dst == src then return dst::[43,61]::k::rest
    return dst::(← assignmentTokens ([61]::src::[43]::k::rest))
  | t::ts => do return t::(← assignmentTokens ts)

end AffineVC
