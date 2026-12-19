module

public import Ecma262.ValueDomain.PowerAudit.Word

@[expose] public section

namespace Ecma262.ValueDomain.Word
open Real
set_option exponentiation.threshold 2200

open Classical in
noncomputable def fixed (i : Extended) (signed : Bool) (width : Nat) : Real :=
  match i with
  | .inf _ => 0
  | .finite z =>
    let m := ofInt (2^width)
    let k := modulo (ofInt z) m (ofInt_nonzero (Int.ne_of_gt (Int.pow_pos (by decide))))
    if signed ∧ ofInt (2^(width-1)) ≤ k then k - m else k

theorem fixed_correct (i : Extended) (s : Bool) (w : Nat) (p : 0 < w) :
    fixed i s w = ofInt (toFixedSizeInteger i s w p) := by
  cases i with
  | inf => rfl
  | finite z =>
    simp only [fixed,emod z (2^w) (Int.pow_pos (by decide)),ofInt_le,toFixedSizeInteger,ge_iff_le]
    split <;> first | rw [ofInt_sub] | rfl

def InRange (k : Int) (s : Bool) (w : Nat) : Prop :=
  if s then -(2^(w-1)) ≤ k ∧ k < 2^(w-1) else 0 ≤ k ∧ k < 2^w

theorem fixed_range (i : Extended) (s : Bool) (w : Nat) (p : 0 < w) :
    InRange (toFixedSizeInteger i s w p) s w := by
  have pos : 0 < (2:Int)^(w-1) := Int.pow_pos (by decide)
  have high : 0 < (2:Int)^w := Int.pow_pos (by decide)
  have e : (2:Int)^w = 2^(w-1)*2 := by rw [← Int.pow_succ,show (w-1).succ = w by omega]
  cases i with
  | inf => cases s <;> simp only [InRange,toFixedSizeInteger,ite_true,Bool.false_eq_true,
      ite_false] <;> omega
  | finite z =>
    have low := Int.emod_nonneg z (Int.ne_of_gt high)
    have up := Int.emod_lt_of_pos z high
    cases s <;> simp only [InRange,toFixedSizeInteger,ite_true,Bool.false_eq_true,
      ite_false,true_and,false_and] <;> first | omega | (split <;> omega)

theorem fixed_identity {z : Int} (s : Bool) (w : Nat) (p : 0 < w) (range : InRange z s w) :
    toFixedSizeInteger (.finite z) s w p = z := by
  have pos : 0 < (2:Int)^(w-1) := Int.pow_pos (by decide)
  have e : (2:Int)^w = 2^(w-1)*2 := by rw [← Int.pow_succ,show (w-1).succ = w by omega]
  unfold InRange at range
  split at range
  · next h =>
      simp only [toFixedSizeInteger]
      by_cases neg : z < 0
      · have a : (z+2^w) % 2^w = z + 2^w := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.add_emod_right] at a
        rw [a,ite_eq_left (And.intro h (by omega))]
        omega
      rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_right (by omega)]
  next h => simp [toFixedSizeInteger,h,Int.emod_eq_of_lt range.1 range.2]

theorem fixed_number (i : Extended) (s : Bool) (w : Nat) (p : 0 < w) (h : w ≤ 53) :
    let k := toFixedSizeInteger i s w p
    Number.ofInt k = (fixed i s w).toNumber ∧
      mathematical (.number (Number.ofInt k)) = some (fixed i s w) ∧
      Number.ofInt k ≠ .negZero := by
  have bound := fixed_range i s w p
  have boundPow (k : Nat) (a : k ≤ 53) : (2:Int)^k ≤ 2^53 := by
    have b := Int.ofNat_le.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) a)
    rw [Int.natCast_pow,Int.natCast_pow] at b
    exact b
  have e := boundPow (w-1) (by omega)
  have f := boundPow w h
  dsimp only
  rw [fixed_correct _ _ _ p,toNumber_ofInt]
  have value := ofInt_representable (toFixedSizeInteger i s w p) (by
    unfold InRange at bound
    split at bound <;> omega)
  refine ⟨rfl,value,fun eq => ?_⟩
  rw [eq] at value
  have z := ofInt_inj.mp (Option.some.inj (value.symm.trans (signed_zero true)))
  rw [z] at eq
  exact (by decide +kernel : Number.ofInt 0 ≠ .negZero) eq

noncomputable def integer (n : Number) : Extended :=
  match extended (.number n) with
  | none => .finite 0
  | some (.inf s) => .inf s
  | some (.finite v) => .finite v.truncate

theorem integer_steps (cfg : RealmOptions) (v : Value) :
    toIntegerOrInfinity cfg v = (do
      let n ← toNumber cfg v
      return integer n) := by
  unfold toIntegerOrInfinity
  apply congrArg (Eval.bind (toNumber cfg v))
  funext n
  cases n with
  | nan | inf => rfl
  | finite s m =>
    have e := intForBits_truncate _ _ (finite_value s m)
    change Eval.done (Extended.finite (Number.finite s m).intForBits) = _
    rw [e]
    rfl

/-- At widths 8, 16 and 32 the ToFixedSizeInteger result is exact.
The equality of effectful programs also preserves all object coercions. -/
theorem fixed_steps (cfg : RealmOptions) (v : Value) (s : Bool) (w : Nat) (p : 0 < w) :
    fixedNumber cfg s w p v = (do
      let i ← toIntegerOrInfinity cfg v
      return (fixed i s w).toNumber) := by
  unfold fixedNumber
  apply congrArg (Eval.bind (toIntegerOrInfinity cfg v))
  funext i
  rw [fixed_correct _ _ _ p,toNumber_ofInt]

theorem uint_real (n : Number) {a : Real} (h : mathematical (.number n) = some a) :
    ofInt n.toUint32 =
      modulo (ofInt a.truncate) (ofInt (2^32)) (ofInt_nonzero (by decide)) := by
  rw [Number.toUint32,Number.bits,BitVec.toNat_ofInt,intForBits_truncate _ _ h,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),emod _ _ (by decide)]
  rfl

end Ecma262.ValueDomain.Word
