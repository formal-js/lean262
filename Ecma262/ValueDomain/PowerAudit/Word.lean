module

public import Ecma262.ValueDomain.Power.Constants
public import Ecma262.ValueDomain.Power.Functions
public import Ecma262.ValueDomain.Power.Intervals
public import Ecma262.Runtime.ArrayInstances.Resize

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Word
open Real Ecma262.Runtime
set_option exponentiation.threshold 2200

/-- The unsigned 32-bit expansion inspected from bit 31 towards bit 0. -/
def Leading (n p : Nat) : Prop :=
  p ≤ 32 ∧
    (∀ i, i < p → n.testBit (31 - i) = false) ∧
    (p < 32 → n.testBit (31-p) = true)

theorem Leading.unique {n p q : Nat} (a : Leading n p) (b : Leading n q) : p = q := by
  rcases Nat.lt_trichotomy p q with h|e|h
  · have k := b.2.1 _ h
    rw [a.2.2 (Nat.lt_of_lt_of_le h b.1)] at k
    contradiction
  · exact e
  have k := a.2.1 _ h
  rw [b.2.2 (Nat.lt_of_lt_of_le h a.1)] at k
  contradiction

def count (n : Nat) := if n = 0 then 32 else 31-n.log2

theorem leading {n : Nat} (bound : n < 2^32) : Leading n (count n) := by
  by_cases z : n = 0
  · subst n; simp [Leading,count]
  have k := (Nat.log2_lt z).mpr bound
  rw [count,ite_eq_right z]
  refine ⟨by omega,?_,?_⟩
  · intro i h
    exact Nat.testBit_lt_two_pow ((Nat.log2_lt z).mp (by omega))
  intro _
  rw [show 31 - (31 - n.log2) = n.log2 by omega]
  exact Nat.testBit_log2 z

theorem clz32 (x : Number) (p : Nat) (h : Leading x.toUint32 p) :
    Math.clz32Value x = (ofInt p).toNumber ∧
    mathematical (.number (Math.clz32Value x)) = some (ofInt p) := by
  have k := h.unique (leading (n := x.toUint32) x.bits.isLt)
  have e : Math.clz32Value x = Number.ofInt p := by
    rw [k,Math.clz32Value,count]
    split <;> rfl
  rw [e,toNumber_ofInt]
  exact ⟨rfl,ofInt_representable _ (by have := h.1;omega)⟩

theorem emod (a d : Int) (p : 0 < d) :
    modulo (ofInt a) (ofInt d) (ofInt_nonzero (Int.ne_of_gt p)) = ofInt (a % d) := by
  have pos : 0 < ofInt d := (ofInt_lt 0 d).mpr p
  have nn : 0 ≤ ofInt (a%d) := (ofInt_le 0 _).mpr (Int.emod_nonneg _ (Int.ne_of_gt p))
  apply modulo_unique
  refine ⟨.inl ⟨pos,nn⟩,?_,a/d,?_⟩
  · rw [abs_nonnegative nn,abs_nonnegative (.inl pos),ofInt_lt]
    exact Int.emod_lt_of_pos a p
  rw [multiple_ofInt,← ofInt_sub,ofInt_inj,Int.mul_comm]
  rw [Int.emod_def]
  omega

def signedWord (u : Int) := if u ≥ 2^31 then u - 2^32 else u

def product (a b : Nat) : Int := signedWord ((↑a * ↑b) % 2^32)

theorem product_bits (a b : Number) : (a.bits * b.bits).toInt = product a.toUint32 b.toUint32 := by
  rw [BitVec.toInt,BitVec.toNat_mul,product,Number.toUint32,Number.toUint32,signedWord,
    ← Int.natCast_mul,Int.natCast_emod]
  split <;> split <;> omega

theorem product_bound (a b : Nat) : (product a b).natAbs ≤ 2^31 := by
  rw [product,signedWord]
  split <;> omega

open Classical in
noncomputable def imulTarget (a b : Real) : Real :=
  let p := modulo (a*b) (ofInt (2^32)) (ofInt_nonzero (by decide))
  if ofInt (2^31) ≤ p then p - ofInt (2^32) else p

theorem product_target (a b : Nat) :
    imulTarget (ofInt a) (ofInt b) = ofInt (product a b) := by
  unfold imulTarget
  rw [ofInt_product,emod _ _ (by decide)]
  simp only [ofInt_le,product,signedWord,ge_iff_le]
  split <;> first | rfl | rw [ofInt_sub]

theorem imul (x y : Number) :
    let z := imulTarget (ofInt x.toUint32) (ofInt y.toUint32)
    Number.ofInt (x.bits*y.bits).toInt = z.toNumber ∧
      mathematical (.number (Number.ofInt (x.bits*y.bits).toInt)) = some z := by
  dsimp only
  rw [product_bits,product_target,toNumber_ofInt]
  exact ⟨rfl,ofInt_representable _ (by have := product_bound x.toUint32 y.toUint32;omega)⟩

/-- ToUint32 produces a Number that has the exact nonnegative integer
as its mathematical value and preserves the 32-bit expansion. -/
theorem uint (x : Number) : mathematical (.number (Number.ofInt x.toUint32)) =
    some (ofInt x.toUint32) ∧ (Number.ofInt x.toUint32).toUint32 = x.toUint32 := by
  have k : x.toUint32 < 2^32 := x.bits.isLt
  exact ⟨ofInt_representable _ (by omega), ArrayInstances.uint_length k⟩

theorem uint_bind (cfg : RealmOptions) (x : Value) (k : Number → Eval α) :
    (toUint32 cfg x).bind k =
      (toNumber cfg x).bind (fun n => k (Number.ofInt n.toUint32)) := by
  unfold toUint32 fixedNumber toIntegerOrInfinity
  simp only [show @Bind.bind Eval _ = @Eval.bind from rfl,Ecma262.Eval.bind_bind]
  apply congrArg (Eval.bind (toNumber cfg x))
  funext n
  cases n with
  | nan | inf => rfl
  | finite s m =>
    change k (Number.ofInt ((Number.finite s m).intForBits % 2^32)) = _
    rw [Number.toUint32,Number.bits,BitVec.toNat_ofInt,Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by decide))]
    rfl

theorem uint_exact (cfg : RealmOptions) (x : Value) (k : Option Real → Eval α) :
    (toUint32 cfg x).bind (fun u => k (mathematical (.number u))) =
      (toUint32 cfg x).bind (fun u => k (some (ofInt u.toUint32))) := by
  rw [uint_bind,uint_bind]
  apply congrArg (Eval.bind (toNumber cfg x))
  funext n
  rw [(uint n).1,(uint n).2]

/-- These equalities cover the full effectful evaluation tree. In
particular the second ToUint32 occurs even if the first produced zero. -/
theorem imul_steps (cfg : RealmOptions) (x y : Value) : Math.imul cfg x y = (do
    let u ← toUint32 cfg x
    let v ← toUint32 cfg y
    return (imulTarget (ofInt u.toUint32) (ofInt v.toUint32)).toNumber) := by
  unfold Math.imul
  simp only [show @Bind.bind Eval _ = @Eval.bind from rfl,uint_bind]
  apply congrArg (Eval.bind (toNumber cfg x))
  funext a
  apply congrArg (Eval.bind (toNumber cfg y))
  funext b
  rw [(uint a).2,(uint b).2,(imul a b).1]

theorem clz32_steps (cfg : RealmOptions) (x : Value) : Math.clz32 cfg x = (do
    let u ← toUint32 cfg x
    return (ofInt (count u.toUint32)).toNumber) := by
  unfold Math.clz32 Math.lift1
  simp only [show @Bind.bind Eval _ = @Eval.bind from rfl,uint_bind]
  apply congrArg (Eval.bind (toNumber cfg x))
  funext a
  rw [(uint a).2,(clz32 a _ (leading (n := a.toUint32) a.bits.isLt)).1]

theorem method_imul (r : Realm) (args : List Value) :
    mathMethod r .imul args = mathNumber (do
      let a ← toUint32 r.options (argument args 0)
      let b ← toUint32 r.options (argument args 1)
      return (imulTarget (ofInt a.toUint32) (ofInt b.toUint32)).toNumber) := by
  exact congrArg mathNumber (imul_steps r.options (argument args 0) (argument args 1))

theorem method_clz32 (r : Realm) (args : List Value) :
    mathMethod r .clz32 args = mathNumber (do
      let a ← toUint32 r.options (argument args 0)
      return (ofInt (count a.toUint32)).toNumber) := by
  exact congrArg mathNumber (clz32_steps r.options (argument args 0))

end Ecma262.ValueDomain.Word
