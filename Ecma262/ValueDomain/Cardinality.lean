module

public import Ecma262.ValueDomain.Numeric
public import Ecma262.Bytes

@[expose] public section

namespace Ecma262.ValueDomain

/-- An exact cardinality certificate, via mutually inverse functions. -/
structure Cardinality (α : Type) (n : Nat) where
  encode : α → Fin n
  decode : Fin n → α
  left : ∀ x, decode (encode x) = x
  right : ∀ i, encode (decode i) = i

namespace Cardinality

def range (card : Cardinality α n) (p : α → Prop) (a b : Nat) (fits : a+b ≤ n)
    (span : ∀ x, p x ↔ a ≤ (card.encode x).val ∧ (card.encode x).val < a+b) :
    Cardinality {x // p x} b where
  encode x := ⟨(card.encode x.val).val - a, by have := (span _).mp x.property; omega⟩
  decode i := ⟨card.decode ⟨a+i.val,by omega⟩,by rw [span,card.right]; simp⟩
  left x := by
    apply Subtype.ext
    dsimp
    have e : (⟨a + ((card.encode x.val).val - a),by
        have := (span _).mp x.property; omega⟩ : Fin n) = card.encode x.val :=
      Fin.ext (Nat.add_sub_of_le ((span _).mp x.property).1)
    rw [e,card.left]
  right i := by apply Fin.ext; dsimp; rw [card.right]; simp

end Cardinality

namespace Count
open Number

/-- Consecutive ranks of increasing magnitude. Each pair consists
of the positive and negative sign, followed eventually by the unique
ECMAScript NaN. -/
def rank : Number → Nat
  | .finite neg m => 2*m.val + neg.toNat
  | .inf neg => 2*(2047*2^52) + neg.toNat
  | .nan => 2*(2047*2^52) + 2

theorem rank_bound (n : Number) : rank n < 2^64-2^53+3 := by
  cases n with
  | nan => decide
  | inf neg => cases neg <;> decide
  | finite neg m => cases neg <;> simp [rank] <;> omega

def number : Cardinality Number (2^64-2^53+3) where
  encode n := ⟨rank n,rank_bound n⟩
  decode i :=
    if h : i.val / 2 < 2047*2^52 then .finite (decide (i.val%2 = 1)) ⟨i.val/2,h⟩
    else if i.val / 2 = 2047*2^52 then .inf (decide (i.val%2 = 1))
    else .nan
  left n := by
    cases n with
    | nan => rfl
    | inf neg => cases neg <;> rfl
    | finite neg m =>
      have eq : rank (finite neg m) / 2 = m.val := by cases neg <;> simp [rank] <;> omega
      have sign : decide (rank (finite neg m) % 2 = 1) = neg := by cases neg <;> simp [rank] <;> omega
      split
      · exact congr (congrArg finite sign) (Fin.ext eq)
      next bad => exact False.elim (bad (eq.symm ▸ m.isLt))
  right i := by
    apply Fin.ext
    dsimp
    split
    · simp only [rank]; by_cases p : i.val%2 = 1 <;> simp [p] <;> omega
    split
    · simp only [rank]; by_cases p : i.val%2 = 1 <;> simp [p] <;> omega
    simp only [rank]
    omega

def finiteNumbers : Cardinality {x : Number // x.isFinite = true} (2^64-2^53) :=
  number.range _ 0 _ (by decide) (by
    intro x
    cases x with
    | nan => decide
    | inf s => cases s <;> decide
    | finite s m => cases s <;> simp [isFinite, number, rank] <;> omega)

theorem zero_iff (m : Magnitude) : m = 0 ↔ m.val = 0 := ⟨fun e => by rw [e]; rfl,fun h => Fin.ext h⟩

def nonzeroFinite :
    Cardinality {x : Number // x.isFinite = true ∧ x.isZero = false} (2^64-2^53-2) :=
  number.range _ 2 _ (by decide) (by
    intro x
    cases x with
    | nan => decide
    | inf s => cases s <;> decide
    | finite s m => cases s <;> simp [isFinite,isZero,zero_iff,number,rank] <;> omega)

/-- With the all-ones exponent reserved for infinities and NaN,
positive exponents 1 … 2046 encode the normal finite values. -/
def normal : Number → Prop
  | .finite _ m => 1 ≤ m.val / 2^52
  | _ => False

def subnormal : Number → Prop
  | .finite _ m => m.val / 2^52 = 0 ∧ m.val ≠ 0
  | _ => False

def normals : Cardinality {x // normal x} (2^64-2^54) :=
  number.range _ (2^53) _ (by decide) (by
    intro x
    cases x with
    | nan => simp [normal] <;> decide
    | inf s => cases s <;> simp [normal] <;> decide
    | finite s m => cases s <;> simp [normal, number, rank] <;> omega)

def subnormals : Cardinality {x // subnormal x} (2^53-2) :=
  number.range _ 2 _ (by decide) (by
    intro x
    cases x with
    | nan => simp [subnormal] <;> decide
    | inf s => cases s <;> simp [subnormal] <;> decide
    | finite s m => cases s <;> simp [subnormal, number, rank] <;> omega)

theorem partition (n : Number) : n.isFinite = true ∧ n.isZero = false ↔
    (normal n ∨ subnormal n) ∧ ¬ (normal n ∧ subnormal n) := by
  cases n <;> simp [normal, subnormal, isFinite,isZero,zero_iff] <;> omega


open Buffer

theorem nan_iff (bits : Fin (2^64)) :
    Format.binary64.decode bits.val = .nan ↔
      bits.val % 2^63 > 2047*2^52 := by
  have noe (s : Bool) (m : Nat) : roundTicks s m 1 (by decide) ≠ nan := by
    simp only [roundTicks]; split <;> simp
  change (if bits.val % 2^63 / 2^52 = 2047 then
      if bits.val % 2^63 % 2^52 = 0 then inf _ else nan else roundTicks _ _ _ _) = nan ↔ _
  split
  · split <;> simp <;> omega
  simp [noe]
  omega

/-- Exactly 2⁵³−2 binary64 bit patterns decode to the one ECMAScript NaN. -/
def nanPatterns : Cardinality
    {b : Fin (2^64) // Format.binary64.decode b.val = .nan} (2^53-2) where
  encode b := ⟨if b.val.val < 2^63 then b.val.val - (2047*2^52+1)
               else b.val.val - (2^63+2047*2^52+1) + (2^52-1), by
    have := (nan_iff _).mp b.property
    split <;> omega⟩
  decode i := ⟨⟨if i.val < 2^52-1 then 2047*2^52+1 + i.val
                else 2^63+2047*2^52+1 + (i.val-(2^52-1)), by split <;> omega⟩,by
    rw [nan_iff]
    dsimp only
    split <;> omega⟩
  left b := by
    have := (nan_iff _).mp b.property
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    split <;> split <;> omega
  right i := by
    apply Fin.ext
    dsimp only
    split <;> split <;> omega

end Count
end Ecma262.ValueDomain
