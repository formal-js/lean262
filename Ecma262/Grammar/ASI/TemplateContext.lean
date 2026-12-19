module

public import Ecma262.Grammar.ASI.TemplateContext.Rules

@[expose] public section

namespace Ecma262.Grammar.ASI.TemplateContext

/-- Inspect the first code point of each *token*, not its leading trivia.
Embedded backticks in comments or quoted strings cannot start a template. -/
def clean (ts : Stream) := ts.all fun t => t.text.head? != some 96

theorem starts {ps : Source} (d : Derivation c (productions c) env [.call .TemplateHead args] (input ps) []) :
    ps.head? = some 96 := by
  generalize e : input ps = ts at d
  cases d with
  | call mem _ body _ next =>
    cases next
    change _ ∈ rulesTemplateHead at mem
    obtain rfl := List.mem_singleton.mp mem
    generalize f : _ ++ [] = part at body
    cases body with
    | chars same next =>
      rename_i tail points
      rw [f] at e
      cases points with
      | nil => cases same
      | cons p ps' =>
        have eq := (List.cons.inj same).1
        have ep : p = 96 := Fin.ext eq
        cases ps with
        | nil => cases e
        | cons q qs =>
          simp only [input,List.map_cons,List.cons_append,List.cons.injEq,Token.mk.injEq] at e
          simp [e.1.1.1, ep]

theorem no_template_head {suffix : Stream} (clean : TemplateContext.clean part)
    (past : Derives c env [a] (part ++ suffix) suffix) : opensTemplate a = false := by
  cases a <;> try rfl
  rename_i nt args
  by_cases eq : nt = .TemplateHead
  · subst nt
    obtain ⟨d⟩ := past
    generalize e : part ++ suffix = src at d
    cases d with
    | token sub next =>
      cases next
      rename_i t
      have eq : part = [t] := List.append_cancel_right (show part ++ suffix = [t] ++ suffix from e)
      subst part
      have no := List.all_eq_true.mp clean t (.head _)
      simp [starts sub] at no
  · simp [opensTemplate,eq]

def continuation (kind : Option NT) := kind = some .TemplateMiddle ∨ kind = some .TemplateTail

theorem exterior_path (path : Reaches c t rest env parent body before role gap kind)
    (out : exterior body) (clean : TemplateContext.clean before) : ¬continuation kind := by
  induction path with
  | word => simp [continuation]
  | token =>
    have a := (Bool.and_eq_true_iff.mp out).1
    simp [continuation]
    simp [exteriorAtom] at a
    exact a
  | prior past _ ih =>
    simp only [TemplateContext.clean,List.all_append,Bool.and_eq_true] at clean
    obtain ⟨head,tail⟩ := clean
    have safe := (Bool.and_eq_true_iff.mp out).2
    rw [no_template_head head past] at safe
    exact ih safe tail
  | take _ ih =>
    have a := (Bool.and_eq_true_iff.mp out).1
    simp only [exteriorAtom] at a
    exact ih (by simp [exterior,a]) clean
  | call rule _ _ _ ih =>
    exact ih (exterior_sub rule (Bool.and_eq_true_iff.mp out).1) clean
  | restricted _ ih =>
    have b := (Bool.and_eq_true_iff.mp out).2
    simp only [opensTemplate,Bool.false_or,exterior,Bool.and_eq_true] at b
    exact ih (by simp [exterior,b.1]) clean

theorem no_continuation (ext : exteriorNT goal) (clean : TemplateContext.clean before) :
    ¬(permits c goal args before .TemplateMiddle ∨ permits c goal args before .TemplateTail) := by
  rintro (⟨t,role,gap,path⟩|⟨t,role,gap,path⟩)
  · exact exterior_path path (by simpa [exterior,exteriorAtom,opensTemplate] using ext) clean (.inl rfl)
  · exact exterior_path path (by simpa [exterior,exteriorAtom,opensTemplate] using ext) clean (.inr rfl)

end Ecma262.Grammar.ASI.TemplateContext
