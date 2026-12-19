module

public import Ecma262.NormalizationProof.DecompositionData
public import Ecma262.Runtime.Normalization

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- D114. This is checked against every block of the actual
Full_Composition_Exclusion-filtered Unicode 18 table. -/
theorem composition_starters (k : Nat) :
    (compositionBlock k).all (fun pair => ccc pair.2 == 0) = true := by
  unfold compositionBlock
  repeat' split
  all_goals decide +kernel

theorem table_starter (a b p : CodePoint) (h : composition a b = some p) : ccc p = 0 :=
  eq_of_beq (List.all_eq_true.mp (composition_starters _) _ (lookup_member h))

theorem hangul_starter (p : CodePoint) (h : 0xac00 ≤ p.val ∧ p.val < 0xd7a4) :
    ccc p = 0 := by
  have disjoint : (cccBlock p.val).all (fun pair => decide (pair.1 < 0xac00 ∨ 0xd7a4 ≤ pair.1)) =
      true := by
    unfold cccBlock
    repeat' split
    all_goals decide +kernel
  have lookup : (cccBlock p.val).lookup p.val = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair mem
    have := of_decide_eq_true (List.all_eq_true.mp disjoint _ mem)
    exact bne_iff_ne.mpr (by omega)
  rw [ccc,lookup]
  rfl

theorem hangul_composite (a b p : CodePoint) (h : hangulPair a b = some p) :
    0xac00 ≤ p.val ∧ p.val < 0xd7a4 := by
  unfold hangulPair at h
  split at h
  · rw [← Option.some.inj h]; dsimp; omega
  · split at h
    · rw [← Option.some.inj h]; dsimp; omega
    · contradiction

theorem composite_starter (h : primaryComposite a b = some p) : ccc p = 0 := by
  unfold primaryComposite at h
  cases eq : hangulPair a b with
  | some z =>
    rw [eq] at h
    cases h
    exact hangul_starter _ (hangul_composite _ _ _ eq)
  | none =>
    rw [eq] at h
    exact table_starter a b p h

end Ecma262.Runtime.Normalization.Proof
