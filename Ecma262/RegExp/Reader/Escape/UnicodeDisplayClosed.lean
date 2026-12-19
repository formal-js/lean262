module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayRules

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar PatternGrammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ρ : Env} {ts rest : Grammar.Stream} {body : List Atom}

/-- All productions of the main Pattern grammar preserve their lexical
state contracts. This covers every derivation, including those that fail
early errors or are not selected by the grammar's priority rules. -/
theorem sound (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (s : State) :
    walk s (spelling (d.forest.flatMap Node.span)) ∈ sequence body s := by
  induction d generalizing s with
  | done => exact .head _
  | noLT _ _ ih | look _ _ ih =>
    rw [sequence]
    exact List.mem_flatMap.mpr ⟨s,.head _,ih _⟩
  | skip _ ih =>
    rw [sequence]
    exact List.mem_flatMap.mpr ⟨s,.head _,ih _⟩
  | take _ ih =>
    rw [sequence]
    obtain ⟨t,h,e⟩ := List.mem_flatMap.mp (ih s)
    exact List.mem_flatMap.mpr ⟨t,.tail _ h,e⟩
  | chars h next ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,append,sequence]
    exact List.mem_flatMap.mpr ⟨_,by
      rw [atom,← h]
      exact List.mem_singleton.mpr (congrArg (walk s) (AnnexAudit.Priority.spelled _)),ih _⟩
  | char h next ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,append,sequence]
    exact List.mem_flatMap.mpr ⟨_,char_ok h s,ih _⟩
  | word _ _ ih | token _ _ _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,append,sequence]
    exact List.mem_flatMap.mpr ⟨_,member _,ih _⟩
  | call mem _ sub guard _ first second =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,append,sequence]
    apply List.mem_flatMap.mpr
    refine ⟨_,?_,second _⟩
    have same := List.append_cancel_right sub.forest_span
    rw [← same] at guard ⊢
    exact production main mem sub guard s (first s)

def Closed (xs : Source) := walk .first (xs.map Fin.val) ∈ [State.first,State.outside]

theorem closed {args : List Argument} {xs : Source} (main : (c.annexB && !c.unicodePattern) = false)
    (d : Parse c .Pattern args (input xs)) : Closed xs := by
  have read := sound main d .first
  have eq := d.forest_span
  rw [List.append_nil] at eq
  rw [eq,AnnexAudit.Priority.spelled] at read
  exact read

theorem closed_success {xs : Source} {u v a : Bool} {tree : Node}
    (main : (a && !(u || v)) = false) (h : success a xs u v tree) : Closed xs := by
  unfold success at h
  split at h
  · contradiction
  rw [ite_eq_right (by rw [main];decide)] at h
  obtain ⟨_,d,_⟩ := h
  exact closed main d

end Ecma262.RegExp.Reader.UnicodeDisplay
