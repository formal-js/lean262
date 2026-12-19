module

public import Ecma262.Grammar.JSONText
public import Ecma262.Runtime.Laws

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSON.Quote
open Grammar.JSONText UTF16

/- The output always consists of scalars, even when the input was a
sequence of code units containing isolated high or low surrogates. -/
def ScalarText (us : Units) : Prop := (scan us).all (!·.unpaired) = true

theorem single_ok (u : Unit16) (ok : u.val < 55296 ∨ 57344 ≤ u.val)
    (tail : ScalarText xs) : ScalarText (u :: xs) := by
  have hl : ¬ lead u := by unfold lead; omega
  have ht : ¬ trail u := by unfold trail; omega
  cases xs <;> simp_all [ScalarText,scan,readOne]

theorem pair_ok (u v : Unit16) (ok : lead u ∧ trail v) (tail : ScalarText xs) :
    ScalarText (u :: v :: xs) := by
  simp [ScalarText,scan,ok,show (scan xs).all (!·.unpaired) = true from tail]

theorem hex_small (n : Nat) : (hexUnit n).val < 128 := by
  unfold hexUnit; split <;> dsimp <;> omega

theorem hex_value (n : Nat) : NumericText.digitValue (hexUnit n).val = n % 16 := JSON.hexUnit_digitValue n

theorem hex_ok (n : Nat) : Hex (hexUnit n).val :=
  (hex_equiv _).mp (by rw [hex_value]; omega)

theorem digits (u : Unit16) :
    Quad (hexUnit (u.val / 4096)) (hexUnit (u.val / 256)) (hexUnit (u.val / 16)) (hexUnit u.val) u := by
  refine ⟨hex_ok _,hex_ok _,hex_ok _,hex_ok _,?_⟩
  simp only [quad,hex_value]
  omega

theorem escape_ok (u : Unit16) (tail : ScalarText xs) : ScalarText (unicodeEscape u ++ xs) := by
  have small (n : Nat) : (hexUnit n).val < 55296 ∨ 57344 ≤ (hexUnit n).val :=
    .inl (Nat.lt_trans (hex_small _) (by decide))
  exact single_ok 92 (by decide) (single_ok 117 (by decide)
    (single_ok _ (small _) (single_ok _ (small _) (single_ok _ (small _)
      (single_ok _ (small _) tail)))))

theorem point_ok (p : CodePoint) (tail : ScalarText xs) :
    ScalarText (quotePoint p ++ xs) := by
  unfold quotePoint
  split <;> try exact single_ok _ (by decide) (single_ok _ (by decide) tail)
  split
  · exact escape_ok _ tail
  · unfold encode
    split
    · exact single_ok _ (by dsimp; omega) tail
    · exact pair_ok _ _ (by unfold lead trail; dsimp; omega) tail

theorem well_formed (s : JSString) : ScalarText (quotedUnits s) := by
  have all (ps : List CodePoint) : ScalarText (ps.flatMap quotePoint ++ [34]) := by
    induction ps with
    | nil => exact single_ok _ (by decide) (show ScalarText [] by rfl)
    | cons p ps ih => rw [List.flatMap_cons,List.append_assoc]; exact point_ok p ih
  exact single_ok 34 (by decide) (all _)

theorem point_body (p : CodePoint) (tail : Body xs ys) :
    Body (quotePoint p ++ xs) (encode p ++ ys) := by
  unfold quotePoint
  split
  · rename_i h; have : p = 8 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 9 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 10 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 12 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 13 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 34 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · rename_i h; have : p = 92 := Fin.ext h; subst p; exact .escape (by unfold Short; decide) rfl tail
  · split
    · have small : p.val < 65536 := by omega
      rw [encode,dite_eq_left small]
      exact .unicode (digits _) tail
    · exact plain_codepoint p (by exact ⟨by omega,by assumption,by assumption⟩) tail

theorem body (s : JSString) :
    Body ((stringToCodePoints s).flatMap quotePoint ++ [34]) s.val := by
  have all (ps : List CodePoint) : Body (ps.flatMap quotePoint ++ [34]) (ps.flatMap encode) := by
    induction ps with
    | nil => exact .close
    | cons p ps ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc]
      exact point_body p ih
  simpa only [stringToCodePoints,List.flatMap_map,scan_roundtrip] using all (stringToCodePoints s)

theorem injective {s t : JSString} (eq : quotedUnits s = quotedUnits t) : s = t := by
  have same := (List.cons.inj eq).2
  have decode := (body s).decode
  replace decode := (congrArg Parser.decodeStringTail same).symm.trans decode
  exact Subtype.ext (Option.some.inj (decode.symm.trans (body t).decode))

theorem length_bound (s : JSString) :
    s.val.length + 2 ≤ (quotedUnits s).length ∧ (quotedUnits s).length ≤ 6 * s.val.length + 2 := by
  have one (p : CodePoint) : (encode p).length ≤ (quotePoint p).length ∧
      (quotePoint p).length ≤ 6 * (encode p).length := by
    unfold quotePoint encode
    repeat' first | split | (simp only [unicodeEscape,List.length_cons,List.length_nil]; omega)
  have all (ps : List CodePoint) : (ps.flatMap encode).length ≤ (ps.flatMap quotePoint).length ∧
      (ps.flatMap quotePoint).length ≤ 6 * (ps.flatMap encode).length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have := one p
      simp only [List.flatMap_cons,List.length_append]
      omega
  have bounds := all (stringToCodePoints s)
  simp only [stringToCodePoints,List.flatMap_map,scan_roundtrip] at bounds
  simp only [quotedUnits,stringToCodePoints,List.flatMap_map,List.length_cons,List.length_append,
    List.length_nil]
  omega

theorem roundtrip (choice : NumericText.Choice) (s out : JSString)
    (spell : out.val = quotedUnits s) :
    Parser.document choice out = some (.atom out (.string s)) := by
  refine (document_tree _ _ _).mpr ⟨_,?_,.literal⟩
  have ok := Scan.string (choice := choice) (s := s) (source := out) (body s) spell .nil
  rw [spell]
  simpa only [quotedUnits,List.append_nil,List.cons_append] using ok

private def StringLaw (h h' : Heap) {α : Type} (op : Command α) (out : Outcome α) : Prop :=
  match op with
  | .string us => h' = h ∧ ∃ bound, out = .ok ⟨us,bound⟩
  | _ => True

private theorem string_law {δ : Dispatch} {h h' : Heap} {op : Command α} {out : Outcome α}
    (step : Executes δ h op h' out) : StringLaw h h' op out := by
  cases step <;> try exact trivial
  exact ⟨rfl,_,rfl⟩

theorem build_iff {δ : Dispatch} {h h' : Heap} {out : Outcome JSString} {us : Units} :
    Runs δ h (buildString us) h' out ↔ h' = h ∧ ∃ bound, out = .ok ⟨us,bound⟩ := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨rfl,valid,rfl⟩ : _ ∧ ∃ bound, _ = Except.ok (⟨us,bound⟩ : JSString) := string_law cmd
      cases tail
      exact ⟨rfl,valid,rfl⟩
  · rintro ⟨rfl,bound,rfl⟩
    exact .step (.string bound) .done

theorem runs_iff {δ : Dispatch} {h h' : Heap} {out s : JSString} :
    Runs δ h (quoteJSONString s) h' (.ok out) ↔ h' = h ∧ out.val = quotedUnits s := by
  rw [quoteJSONString,build_iff]
  constructor
  · rintro ⟨rfl,_,eq⟩; cases eq; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,eq⟩
    rw [← eq]
    exact ⟨rfl,out.property,rfl⟩

end Ecma262.Runtime.JSON.Quote
