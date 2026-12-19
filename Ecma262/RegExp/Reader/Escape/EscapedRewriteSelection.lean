module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteScan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {xs ys : Source} {slots : Slots} {s : JSString}

private theorem cannot_first (st : State) (ns : List Nat) (ne : st ≠ .first) : walk st ns ≠ .first := by
  induction ns generalizing st with
  | nil => exact ne
  | cons n ns ih =>
    apply ih (advance st n)
    cases st <;> unfold advance <;> first | decide | split <;> decide

/-- A complete Pattern cannot start with a quantifier or leave an open
bracket or backslash. On such patterns the ordinary lexical state suffices
to recognize a nonempty literal body. -/
theorem body_iff (closed : Closed xs) (ne : xs ≠ []) :
    visible xs = true ↔ Valid .outside (xs.map Fin.val) .outside := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    change walk (advance .first p.val) (ps.map Fin.val) ∈ _ at closed
    have no : p.val ≠ 42 := by
      intro eq
      rw [eq] at closed
      change walk .badStart (ps.map Fin.val) ∈ _ at closed
      rw [Ecma262.RegExp.Reader.NestedRewrite.stop_bad] at closed;contradiction
    have step : advance .first p.val = advance .outside p.val := by
      by_cases a : p.val = 91
      · rw [a];rfl
      by_cases b : p.val = 92
      · rw [b];rfl
      simp [advance]
    have last : walk .outside ((p :: ps).map Fin.val) = .outside := by
      rw [step] at closed
      rcases List.mem_cons.mp closed with h|h
      · exact False.elim (cannot_first .outside ((p :: ps).map Fin.val) (by decide) h)
      exact List.mem_singleton.mp h
    rw [Valid,last,visible,List.map_cons,good,good,step]
    simp [allowed]

theorem Plan.ne {ts us : Grammar.Stream} (plan : Plan ts us) (ne : Inverse.pts ts ≠ []) :
    Inverse.pts us ≠ [] := by
  cases plan with
  | keep _ => exact ne
  | @next pre p xs ys valid h more =>
    simp only [Inverse.pts,List.flatMap_append]
    rw [show (input (chunk p)).flatMap Token.text = chunk p from Inverse.pts_input _]
    unfold chunk; split <;> simp

theorem Plan.visible_output (plan : Plan (input xs) (input ys))
    (ne : xs ≠ []) (closed : Closed ys) : visible ys = true := by
  have non := plan.ne (by rw [Inverse.pts_input];exact ne)
  rw [Inverse.pts_input] at non
  apply (body_iff closed non).mpr
  have ok := plan.valid
  rw [AnnexAudit.Priority.spelled] at ok
  exact ok



/-- A second-candidate derivation using the actual proposal, parse,
early-error and compilation relations. First-candidate success is not
required, nor is prior knowledge of a compiled matcher. -/
theorem candidate (uni : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (safe : intact slots.pattern = true) (ne : slots.source.val ≠ [])
    (fits : (propose false slots.source.val).length < 2^53) :
    CanDisplay slots (proposed slots.source fits) := by
  let k := context slots.annexB slots.flags
  have yes : accepted k.annex k.unicode k.sets true (stringToCodePoints slots.source)
      slots.pattern := (accepted_iff uni parsed _ _).mp parsed
  obtain ⟨dest,t,plan,accept,edit⟩ := reparse (k := k) rfl yes safe
  have printed := plan.printed fits
  have closed : Closed dest := by
    obtain ⟨_,d,_⟩ := accept
    exact UnicodeDisplay.closed (c := cfgN k _) k.main d
  refine ⟨?_,t,(accepted_iff uni parsed _ _).mpr (printed.symm ▸ accept),
    edit.aligned (Domain.present uni parsed)⟩
  apply (UnicodeDisplay.literal_iff _ valid).mpr
  · rw [printed]
    exact plan.visible_output (nonempty ne true) closed
  · rw [printed];exact closed

theorem selected (uni : Unicode slots.flags) (ok : Ready slots)
    (safe : intact slots.pattern = true) (ne : slots.source.val ≠ [])
    (fits : (propose false slots.source.val).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (proposed slots.source fits) := by
  by_cases lex : visible (stringToCodePoints slots.source) = true
  · have closed := UnicodeDisplay.main_closed (UnicodeDisplay.main_of_unicode uni) ok.parsed
    have unchanged : proposed slots.source fits = slots.source :=
      Subtype.ext (Tail.suffix ((body_iff closed (nonempty ne true)).mp lex))
    rw [unchanged]
    exact (UnicodeDisplay.unchanged (UnicodeDisplay.main_of_unicode uni) ok budget none).mpr ⟨lex,.inl rfl⟩
  have no : ¬ Escape.literal slots.source slots.flags := fun h => lex (UnicodeDisplay.necessary h)
  have order : ∃ rest, candidates slots.source none = slots.source :: proposed slots.source fits :: rest := by
    have non : slots.source.val.isEmpty = false := by simp [ne]
    rw [candidates,pointwise,non]
    simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
    rw [fromUnits,dite_eq_left fits]
    exact ⟨_,rfl⟩
  obtain ⟨_,position⟩ := order
  have pass := candidate uni ok.flags ok.parsed safe ne fits
  exact display_iff.mpr (.inl (displayOrCompact_of_display (pick_second ok position no pass budget)))

end Ecma262.RegExp.Reader.EscapedRewrite
