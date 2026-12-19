module

public import Ecma262.TimeValues.Representation
public import Ecma262.Conversion

@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open Number

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2200

theorem signed_conversion (cfg : RealmOptions) (x : Number) :
    Ecma262.toInt32 cfg (.number x) = .done (ofInt x.toInt32) := by
  cases x with
  | nan | inf => rfl
  | finite s m =>
    let z := (finite s m).intForBits
    change Eval.done (ofInt (if true = true ∧ z % 2^32 ≥ 2^(32-1 : Nat) then
      z % 2^32 - 2^32 else z % 2^32)) = _
    rw [Number.toInt32,Number.bits,BitVec.toInt,BitVec.toNat_ofInt]
    congr 2
    simp only [z,true_and]
    split <;> split <;> omega

theorem unsigned_conversion (cfg : RealmOptions) (x : Number) :
    Ecma262.toUint32 cfg (.number x) = .done (ofInt x.toUint32) := toUint32_number cfg x

/-- Each result has exactly the bits of the requested word, not just
the same value modulo 2^32 after an additional conversion. -/
theorem signed_exact (w : BitVec 32) :
    (ofInt w.toInt).isIntegral = true ∧ (ofInt w.toInt).intForBits = w.toInt ∧
    (ofInt w.toInt).bits = w := by
  have lo := w.le_toInt
  have hi := BitVec.toInt_lt (x := w)
  obtain ⟨_,integral,repr⟩ := Date.Exact.finite_int w.toInt (by omega)
  exact ⟨integral,repr,by rw [Number.bits,repr,BitVec.ofInt_toInt]⟩

theorem unsigned_exact (w : BitVec 32) :
    (ofInt w.toNat).isIntegral = true ∧ (ofInt w.toNat).intForBits = w.toNat ∧
    (ofInt w.toNat).bits = w := by
  have hi := w.isLt
  obtain ⟨_,integral,repr⟩ := Date.Exact.finite_int w.toNat (by omega)
  exact ⟨integral,repr,by rw [Number.bits,repr,BitVec.ofInt_natCast,BitVec.ofNat_toNat]; simp⟩

def count (y : Number) := y.toUint32 % 32

theorem count_range (y : Number) : count y < 32 := Nat.mod_lt _ (by decide)

theorem left (x y : Number) :
    x.leftShift y = ofInt (x.bits <<< count y).toInt := rfl

theorem signed_right (x y : Number) :
    x.signedRightShift y = ofInt (x.bits.sshiftRight (count y)).toInt := by
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,Int.natCast_pow]
  rfl

theorem unsigned_right (x y : Number) :
    x.unsignedRightShift y = ofInt (x.bits >>> count y).toNat := by
  rw [BitVec.toNat_ushiftRight]
  rfl

/-- Describe every output bit, including zero fill, sign extension,
and the reduction modulo 32 of the converted right-hand operand. -/
theorem bits_at (x y : Number) (i : Fin 32) :
    (x.leftShift y).bits.getLsbD i =
      (if i.val < count y then false else x.bits.getLsbD (i.val - count y)) ∧
    (x.signedRightShift y).bits.getLsbD i =
      (if count y + i.val < 32 then x.bits.getLsbD (count y + i.val) else x.bits.msb) ∧
    (x.unsignedRightShift y).bits.getLsbD i =
      (if count y + i.val < 32 then x.bits.getLsbD (count y + i.val) else false) := by
  rw [left,signed_right,unsigned_right,(signed_exact _).2.2,(signed_exact _).2.2,
    (unsigned_exact _).2.2,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_ushiftRight]
  refine ⟨?_,?_,?_⟩
  · split <;> simp [i.isLt, *]
  · simp [Nat.not_le_of_lt i.isLt]
  · split
    · rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- BigInt counts are signed and unbounded. Right shift of a negative
value rounds down, unlike BigInt division which truncates toward zero. -/
def unboundedShift (x y : Int) : Int :=
  if y < 0 then x >>> y.natAbs else x <<< y.toNat

theorem bigint_left (x y : Int) : BigInt.leftShift x y = unboundedShift x y := by
  simp [BigInt.leftShift,unboundedShift,Int.shiftLeft_eq,Int.shiftRight_eq_div_pow]

theorem bigint_right (x y : Int) : BigInt.signedRightShift x y = unboundedShift x (-y) :=
  bigint_left _ _

end Ecma262.Runtime.OperatorsAudit
