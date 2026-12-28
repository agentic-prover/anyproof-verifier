namespace AnyProof.Flow

/- Decode unshifted ADD/SUB W and MUL W (MADD with WZR). Reject wider
   operations, shifts, flag-setting forms and unexpected register flow. -/
def decodeWordOp (load alu store operand : Nat) : Option Adjust :=
  if alu < 2^32 ∧ alu % 32 = store % 32 ∧ alu / 32 % 32 = load % 32 ∧
      alu / 65536 % 32 = operand then
    match alu &&& 0xffe0fc00 with
    | 0x0b000000 => some .add
    | 0x4b000000 => some .sub
    | 0x1b007c00 => some .mul
    | _ => none
  else none

theorem decodedRegisters {load alu store operand : Nat} {op : Adjust}
    (ok : decodeWordOp load alu store operand = some op) :
    alu < 2^32 ∧ alu % 32 = store % 32 ∧ alu / 32 % 32 = load % 32 ∧
      alu / 65536 % 32 = operand := by
  unfold decodeWordOp at ok
  split at ok
  · assumption
  · contradiction

end AnyProof.Flow
