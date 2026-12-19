import Ecma262.NormalizationProof

namespace Checks.NormalizationProof
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Normalization Ecma262.Runtime.Normalization.Proof
open Ecma262.Grammar.Normalization Ecma262.UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem repeated_normalize (r : Realm) (δ : Dispatch) (form : Form) (s out : JSString)
    (run : Runs δ h (normalize r (.string s) (.string form.name)) h' (.ok (.string out))) :
    Runs δ h' (normalize r (.string out) (.string form.name)) h' (.ok (.string out)) := by
  obtain ⟨_,w,value,valid⟩ := (normalize_exact r δ _ _ form s _).mp run
  cases value
  apply normalize_run
  apply (exact_string _ _ _).mp
  exact (units_idempotent form s _ ((exact_string _ _ _).mpr valid)).symm

theorem same_normal_form (form : Form) (xs ys : List CodePoint)
    (same : decompose form.compatible xs = decompose form.compatible ys)
    (left : Normalizes form xs xs') (right : Normalizes form ys ys') : xs' = ys' := by
  rw [← (exact_points _ _ _).mpr left,← (exact_points _ _ _).mpr right]
  exact (normal_equality _ _ _).mpr same

theorem repeated_starters :
    Normalizes .nfc [0x16d63,0x16d67,0x16d67] [0x16d6a] :=
  (exact_points _ _ _).mp rfl

theorem blocked_by_equal :
    Normalizes .nfc [0x41,0x305,0x30a] [0x41,0x305,0x30a] :=
  (exact_points _ _ _).mp rfl

theorem non_contiguous :
    Normalizes .nfc [0x7a,0x335,0x327,0x324,0x301] [0x17a,0x335,0x327,0x324] :=
  (exact_points _ _ _).mp rfl

theorem surrogates_and_expansion (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (normalize r (.string ⟨[0xd800,0xfb01,0xdfff],by decide⟩) (.string (lit "NFKD"))) h
      (.ok (.string ⟨[0xd800,102,105,0xdfff],by decide⟩)) :=
  normalize_run r δ h .nfkd _ _ ((exact_string _ _ _).mp rfl)

theorem unrepresentable (r : Realm) (δ : Dispatch) :
    ∃ s : JSString, s.val.length = 2^52 ∧
      ∀ h h' result, ¬Runs δ h (normalize r (.string s) (.string (lit "NFKD"))) h' result := by
  obtain ⟨s,len,_,exceeds⟩ := length_obstruction
  refine ⟨s,len,?_⟩
  intro h h' result run
  obtain ⟨_,out,_,spec⟩ := (normalize_exact r δ _ _ .nfkd s _).mp run
  exact exceeds out ((exact_string _ _ _).mpr spec)

end Checks.NormalizationProof
