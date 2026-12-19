module

public import Ecma262.Runtime.OperatorsAudit.Shift

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit

theorem number_bits (x y : Number) (i : Fin 32) :
    x.bitwiseNOT.bits.getLsbD i = (!x.bits.getLsbD i) ∧
    (x.bitwiseAND y).bits.getLsbD i = (x.bits.getLsbD i && y.bits.getLsbD i) ∧
    (x.bitwiseXOR y).bits.getLsbD i = (x.bits.getLsbD i ^^ y.bits.getLsbD i) ∧
    (x.bitwiseOR y).bits.getLsbD i = (x.bits.getLsbD i || y.bits.getLsbD i) := by
  simp only [Number.bitwiseNOT,Number.bitwiseAND,Number.bitwiseXOR,Number.bitwiseOR,
    Number.bitwiseOp,(signed_exact _).2.2,BitVec.getLsbD_not,BitVec.getLsbD_and,
    BitVec.getLsbD_xor,BitVec.getLsbD_or,i.isLt,decide_true,Bool.true_and,and_self]

/-- An arbitrary bit of an unbounded two's-complement integer. -/
def bit (x : Int) (i : Nat) : Bool := ((x >>> i) % 2 == 1)

theorem bit_succ (x : Int) (i : Nat) : bit x (i+1) = bit (x / 2) i := by
  have h : x >>> 1 = x / 2 := by rw [Int.shiftRight_eq_div_pow]; rfl
  rw [bit,Nat.add_comm,Int.shiftRight_add,h,bit]

theorem complement_bit (x : Int) (i : Nat) : bit (BigInt.bitwiseNOT x) i = (!bit x i) := by
  induction i generalizing x with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp [bit,BigInt.bitwiseNOT]
    omega
  | succ i ih =>
    have h : BigInt.bitwiseNOT x / 2 = BigInt.bitwiseNOT (x / 2) := by
      unfold BigInt.bitwiseNOT
      omega
    rw [bit_succ,h,ih,bit_succ x]

private theorem combine_bounds (op : BitOp) (x y : Int) :
    BigInt.combine op x y = 0 ∨ BigInt.combine op x y = 1 := by
  unfold BigInt.combine
  cases op <;> cases (x % 2 == 1) <;> cases (y % 2 == 1) <;> decide

theorem low (op : BitOp) (x y : Int) :
    BigInt.bitwiseOp op x y % 2 = BigInt.combine op x y := by
  have := combine_bounds op x y
  rw [BigInt.bitwiseOp]
  dsimp only
  split <;> omega

/-- Dropping a low bit commutes with the operation, including when the
recursion has already reached the two constant sign extensions. -/
theorem high (op : BitOp) (x y : Int) :
    BigInt.bitwiseOp op x y / 2 = BigInt.bitwiseOp op (x / 2) (y / 2) := by
  have := combine_bounds op x y
  rw [BigInt.bitwiseOp]
  dsimp only
  split
  · rename_i h
    have ex : x / 2 = x := by omega
    have ey : y / 2 = y := by omega
    rw [ex,ey,BigInt.bitwiseOp,ite_eq_left h]
    omega
  · omega

theorem bitwise_bit (op : BitOp) (x y : Int) (i : Nat) :
    bit (BigInt.bitwiseOp op x y) i = match op with
      | .and => bit x i && bit y i
      | .xor => bit x i ^^ bit y i
      | .or => bit x i || bit y i := by
  induction i generalizing x y with
  | zero =>
    simp only [bit,Int.shiftRight_zero,low,BigInt.combine]
    cases op <;> cases (x % 2 == 1) <;> cases (y % 2 == 1) <;> rfl
  | succ i ih =>
    rw [bit_succ,high,ih]
    cases op <;> simp only [bit_succ]

end Ecma262.Runtime.OperatorsAudit
