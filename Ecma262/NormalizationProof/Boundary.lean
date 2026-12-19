module

public import Ecma262.NormalizationProof.Decomposition

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Repeated U+FB01 LATIN SMALL LIGATURE FI is legal UTF-16 and
has a two-unit compatibility expansion for every input unit. -/
theorem scan_ligatures (n : Nat) :
    (scan (List.replicate n 0xfb01)).map Read.point = List.replicate n 0xfb01 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have read (xs : Units) : scan (0xfb01 :: xs) = readOne 0xfb01 :: scan xs := by
      cases xs with
      | nil => rfl
      | cons u us =>
        rw [scan,dite_eq_right (by intro h; exact (show ¬lead 0xfb01 from by decide) h.1)]
    rw [List.replicate_succ,read,List.map_cons,ih,List.replicate_succ]
    rfl

def ligatureExpansion (n : Nat) :=
  (List.replicate n (0xfb01 : CodePoint)).flatMap fun p => expand true (decomposition p)

theorem ligature_step (n : Nat) :
    ligatureExpansion (n+1) = 102 :: 105 :: ligatureExpansion n := by
  rw [ligatureExpansion,List.replicate_succ,List.flatMap_cons]
  rfl

theorem ligature_shape (n : Nat) :
    (∀ p ∈ ligatureExpansion n, ccc p = 0) ∧
      ((ligatureExpansion n).flatMap encode).length = 2*n := by
  induction n with
  | zero => exact ⟨by simp [ligatureExpansion],rfl⟩
  | succ n ih =>
    rw [ligature_step]
    constructor
    · exact List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,ih.1⟩⟩
    · change ((ligatureExpansion n).flatMap encode).length + 1 + 1 = 2 * (n + 1)
      rw [ih.2]
      omega

theorem ligature_length (s : JSString) (n : Nat) (input : s.val = List.replicate n 0xfb01) :
    (normalizeUnits .nfkd s).length = 2*n := by
  obtain ⟨starters,len⟩ := ligature_shape n
  have sorted : InOrder (ligatureExpansion n) := by
    rintro pre a b post eq reorder
    have mem : b ∈ ligatureExpansion n := by rw [eq]; simp
    exact (Nat.ne_of_gt reorder.1) (starters _ mem)
  rw [normalizeUnits,stringToCodePoints,input,scan_ligatures]
  change ((canonicalOrder (ligatureExpansion n)).flatMap encode).length = _
  rw [order_fixed sorted]
  exact len

/-- The ECMAScript String bound and the mathematical normalization
operation have different domains. This witness does not assume a
particular host's treatment of unrepresentable results. -/
theorem length_obstruction :
    ∃ s : JSString, s.val.length = 2^52 ∧ (normalizeUnits .nfkd s).length = 2^53 ∧
      ∀ out : JSString, out.val ≠ normalizeUnits .nfkd s := by
  have len : (List.replicate (2^52) (0xfb01 : Unit16)).length = 2^52 := List.length_replicate
  let s : JSString := ⟨_,by rw [len]; decide⟩
  have expansion : (normalizeUnits .nfkd s).length = 2^53 := ligature_length s (2^52) rfl
  refine ⟨s,len,expansion,?_⟩
  intro out eq
  have bound := out.property
  rw [eq,expansion] at bound
  exact Nat.lt_irrefl _ bound

end Ecma262.Runtime.Normalization.Proof
