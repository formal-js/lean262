module

public import Ecma262.NormalizationProof.CompositionData
public import Ecma262.NormalizationProof.Decomposition

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def raw (compat : Bool) (p : CodePoint) := expand compat (decomposition p)

def inverseEntry (entry : Nat × CodePoint) : Bool :=
  let p := entry.2
  match decomposition p with
  | .mapped q false [a,b] =>
    p == q && (source a).val * 1114112 + (source b).val == entry.1
  | _ => false

/-- Every table-based composition is the inverse of a canonical
two-character mapping, checked on the pinned Unicode data. -/
theorem table_inverse (k : Nat) : (compositionBlock k).all inverseEntry = true := by
  unfold compositionBlock
  repeat' split
  all_goals decide +kernel

theorem table_raw (compat : Bool) (h : composition a b = some p) :
    raw compat p = raw compat a ++ raw compat b := by
  have inv := List.all_eq_true.mp (table_inverse _) _ (lookup_member h)
  change inverseEntry (a.val * 1114112 + b.val,p) = true at inv
  unfold inverseEntry at inv
  dsimp only at inv
  split at inv <;> try contradiction
  rename_i q x y eq
  obtain ⟨first,key⟩ := Bool.and_eq_true_iff.mp inv
  have same := eq_of_beq first
  subst q
  have encoded := eq_of_beq key
  have ax : source x = a := Fin.ext (by omega)
  have by' : source y = b := Fin.ext (by omega)
  have kids := children_linked eq
  unfold raw
  rw [eq,expand]
  change expandList compat [x,y] = _
  rw [expandList_map _ _ kids]
  simp [ax,by']

theorem jamo_raw (compat : Bool) (p : CodePoint)
    (h : 0x1100 ≤ p.val ∧ p.val < 0x11c3) : raw compat p = [p] := by
  rw [raw,jamo_point _ h,expand,hangulParts]
  split <;> first | omega | rfl

theorem syllable_raw (compat : Bool) (p : CodePoint)
    (h : 0xac00 ≤ p.val ∧ p.val < 0xd7a4) : raw compat p = hangulParts p := by
  rw [raw,syllable_point _ h,expand]

theorem hangul_raw (compat : Bool) (h : hangulPair a b = some p) :
    raw compat p = raw compat a ++ raw compat b := by
  rw [syllable_raw _ _ (hangul_composite _ _ _ h),hangulParts,
    dite_eq_left (hangul_composite _ _ _ h)]
  unfold hangulPair at h
  dsimp only
  split at h
  · have eq := congrArg Fin.val (Option.some.inj h)
    dsimp at eq
    rw [jamo_raw _ a (by omega),jamo_raw _ b (by omega)]
    split
    · simp only [List.singleton_append,List.cons.injEq,Fin.ext_iff,and_true]
      omega
    · omega
  · split at h
    · have eq := congrArg Fin.val (Option.some.inj h)
      dsimp at eq
      rw [syllable_raw _ a (by omega),hangulParts,dite_eq_left (by omega),jamo_raw _ b (by omega)]
      dsimp only
      split <;> split <;> try omega
      simp only [List.cons_append,List.nil_append,List.cons.injEq,Fin.ext_iff,and_true]
      omega
    · contradiction

theorem composite_raw (compat : Bool) (h : primaryComposite a b = some p) :
    raw compat p = raw compat a ++ raw compat b := by
  unfold primaryComposite at h
  cases eq : hangulPair a b with
  | some z =>
    rw [eq] at h
    cases h
    exact hangul_raw compat eq
  | none =>
    rw [eq] at h
    exact table_raw compat h

end Ecma262.Runtime.Normalization.Proof
