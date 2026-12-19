module

public import Ecma262.Runtime.SortPolicy

@[expose] public section

namespace Ecma262.Runtime.StableSort
open Ecma262.Runtime.Sort

/-- Trichotomy uses both signed zeros, both infinities, and no
mathematical conversion of NaN. -/
theorem signs (x : Number) (number : x ≠ .nan) : neg x ∨ zero x ∨ pos x := by
  cases x with
  | nan => contradiction
  | inf sign => cases sign <;> simp [neg,pos,Number.lessThan,Number.zero]
  | finite sign m =>
    by_cases h : m = 0
    · exact .inr (.inl (by simp [zero,Number.isZero,h]))
    · have positive := Number.ticks_positive m h
      cases sign <;>
        simp [neg,pos,Number.lessThan,Number.signed,Number.zero,
          show Number.ticks 0 = 0 by rfl,positive]

theorem zero_excludes (x : Number) (same : zero x) : ¬neg x ∧ ¬pos x := by
  cases x with
  | finite sign m =>
    have : m = 0 := beq_iff_eq.mp same
    subst m; cases sign <;> unfold neg pos <;> decide
  | _ => contradiction

abbrev Matrix (n : Nat) := Fin n → Fin n → Number

def table (items : List Value) (f : Table) : Matrix items.length :=
  fun i j => f (items.get i) (items.get j)

/-- Strict order on *occurrences*. Tied values are ordered by their
original indices, including different occurrences of the same value. -/
def Earlier (comp : Matrix n) (i j : Fin n) : Prop :=
  neg (comp i j) ∨ (zero (comp i j) ∧ i < j)

section
variable {items : List Value} {f : Table} (laws : Laws items f)
  {i j k : Fin items.length}

include laws

theorem less (ij : neg (table items f i j)) (jk : neg (table items f j k)) :
    neg (table items f i k) :=
  laws.lessTrans _ (items.get_mem i) _ (items.get_mem j) _ (items.get_mem k) ij jk

theorem same (ij : zero (table items f i j)) (jk : zero (table items f j k)) :
    zero (table items f i k) :=
  laws.equalTrans _ (items.get_mem i) _ (items.get_mem j) _ (items.get_mem k) ij jk

theorem swap_zero (ij : zero (table items f i j)) : zero (table items f j i) :=
  laws.symmetric _ (items.get_mem i) _ (items.get_mem j) ij

theorem diagonal (i : Fin items.length) : zero (table items f i i) :=
  laws.reflexive _ (items.get_mem i)

theorem flip_pos (ij : pos (table items f i j)) : neg (table items f j i) := by
  rcases signs _ (laws.number _ (items.get_mem j) _ (items.get_mem i)) with lt|eq|gt
  · exact lt
  · exact False.elim ((zero_excludes _ (swap_zero laws eq)).2 ij)
  · have self := laws.greaterTrans _ (items.get_mem i) _ (items.get_mem j) _
      (items.get_mem i) ij gt
    exact False.elim ((zero_excludes _ (diagonal laws i)).2 self)

theorem cases_of_pair (i j : Fin items.length) :
    neg (table items f i j) ∨ zero (table items f i j) ∨ neg (table items f j i) := by
  rcases signs _ (laws.number _ (items.get_mem i) _ (items.get_mem j)) with lt|eq|gt
  · exact .inl lt
  · exact .inr (.inl eq)
  · exact .inr (.inr (flip_pos laws gt))

theorem less_same (ij : neg (table items f i j)) (jk : zero (table items f j k)) :
    neg (table items f i k) := by
  rcases cases_of_pair laws i k with lt|eq|gt
  · exact lt
  · exact False.elim ((zero_excludes _ (same laws eq (swap_zero laws jk))).1 ij)
  · exact False.elim ((zero_excludes _ (swap_zero laws jk)).1 (less laws gt ij))

theorem same_less (ij : zero (table items f i j)) (jk : neg (table items f j k)) :
    neg (table items f i k) := by
  rcases cases_of_pair laws i k with lt|eq|gt
  · exact lt
  · exact False.elim ((zero_excludes _ (same laws (swap_zero laws ij) eq)).1 jk)
  · exact False.elim ((zero_excludes _ (swap_zero laws ij)).1 (less laws jk gt))

theorem trans (ij : Earlier (table items f) i j) (jk : Earlier (table items f) j k) :
    Earlier (table items f) i k := by
  rcases ij with lt|⟨eq,ij⟩ <;> rcases jk with lt'|⟨eq',jk⟩
  · exact .inl (less laws lt lt')
  · exact .inl (less_same laws lt eq')
  · exact .inl (same_less laws eq lt')
  · exact .inr ⟨same laws eq eq',Fin.lt_trans ij jk⟩

theorem irreflexive (i : Fin items.length) : ¬Earlier (table items f) i i := by
  rintro (self|⟨_,lt⟩)
  · exact (zero_excludes _ (diagonal laws i)).1 self
  · omega

theorem keep_front (prior : i < j) (ordered : ¬neg (table items f j i)) :
    Earlier (table items f) i j := by
  rcases cases_of_pair laws i j with lt | eq | gt
  · exact .inl lt
  · exact .inr ⟨eq,prior⟩
  · contradiction

end

end Ecma262.Runtime.StableSort
