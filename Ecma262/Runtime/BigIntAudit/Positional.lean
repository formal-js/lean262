module

public import Ecma262.Runtime.Descriptor

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BigIntAudit

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The alphabet and the positional recurrence from BigInt::toString.
A prefix of a longer numeral has positive magnitude, excluding all
leading zeros without excluding the one-digit representation of zero. -/
def alphabet : Units := literalUnits "0123456789abcdefghijklmnopqrstuvwxyz"

inductive Positional (b : Radix) : Nat → Units → Prop
  | one (small : d < b.val) (unitAt : alphabet[d]? = some u) : Positional b d [u]
  | more (before : Positional b n us) (nz : n > 0) (small : d < b.val)
      (unitAt : alphabet[d]? = some u) :
      Positional b (n * b.val + d) (us ++ [u])

private theorem alphabet_digit (d : Fin 36) : alphabet[d.val]? = some (digit d) := by
  exact (by decide +kernel : ∀ i : Fin 36, alphabet[i.val]? = some (digit i)) d

variable {b : Radix} {n : Nat} {us : Units}

theorem canonical (b : Radix) (n : Nat) : Positional b n (digits b n) := by
  have bound := b.property
  have small := Nat.mod_lt n (show 0 < b.val by omega)
  rw [digits]
  split
  · rename_i lt
    have eq : n % b.val = n := Nat.mod_eq_of_lt lt
    simp only [eq]
    exact .one lt (alphabet_digit ⟨n,by omega⟩)
  · rename_i large
    have nz := Nat.div_pos (Nat.le_of_not_lt large) (show 0 < b.val by omega)
    have p := Positional.more (canonical b (n / b.val)) nz small
      (alphabet_digit ⟨n % b.val,by omega⟩)
    rw [Nat.div_add_mod' n b.val] at p
    exact p
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem Positional.determined (p : Positional b n us) : us = digits b n := by
  induction p with
  | @one d u small atDigit =>
    rw [digits, dite_eq_left small]
    have eq := alphabet_digit ⟨d, Nat.lt_of_lt_of_le small b.property.2⟩
    change alphabet[d]? = _ at eq
    have h := Option.some.inj (atDigit.symm.trans eq)
    simp only [h,Nat.mod_eq_of_lt small]
  | @more n us d u before nz small atDigit ih =>
    have bound := b.property
    have large := Nat.mul_le_mul_right b.val nz
    simp only [Nat.one_mul] at large
    have rem : (n * b.val + d) % b.val = d := by simp [Nat.mod_eq_of_lt small]
    have div : (n * b.val + d) / b.val = n := by
      rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt small,Nat.add_zero]
    have eq := alphabet_digit ⟨d,by omega⟩
    change alphabet[d]? = _ at eq
    have h := Option.some.inj (atDigit.symm.trans eq)
    rw [digits,dite_eq_right (by omega)]
    simp only [rem,div,h,ih]

theorem Positional.no_leading_zero (p : Positional b n us) (nz : n > 0) :
    ∃ u tail, us = u :: tail ∧ u ≠ 48 := by
  induction p with
  | @one d u small atDigit =>
    have eq := alphabet_digit ⟨d, Nat.lt_of_lt_of_le small b.property.2⟩
    change alphabet[d]? = _ at eq
    refine ⟨u,[],rfl,?_⟩
    rw [Option.some.inj (atDigit.symm.trans eq)]
    intro bad
    have equal := congrArg Fin.val bad
    change (if d < 10 then 48+d else 87+d) = 48 at equal
    split at equal <;> omega
  | more _ positive _ _ ih =>
    obtain ⟨u,tail,rfl,ne⟩ := ih positive
    exact ⟨u,_,rfl,ne⟩

def Signed (z : Int) (b : Radix) (s : JSString) : Prop :=
  ∃ us, Positional b z.natAbs us ∧ s.val = (if z < 0 then [45] else []) ++ us

theorem spelling {z : Int} {s : JSString} : BigInt.ToString z b s ↔ Signed z b s := by
  constructor
  · exact fun h => ⟨_,canonical b z.natAbs,h⟩
  · rintro ⟨_,pos,eq⟩
    rw [pos.determined] at eq
    exact eq

end Ecma262.Runtime.BigIntAudit
