module

public import Ecma262.Grammar.Chart.Prefix.Walk
public import Ecma262.Grammar.ASI.TemplateContext

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Substitution
open ASI TemplateContext Levels LexicalAudit

/-- Count only template boundaries, independently of argument lists,
object literals and block nesting inside interpolated expressions. -/
def depth (ts : @& Stream) : Int :=
  (ts.map (fun t => (label .template t).2)).sum

private theorem walk_total (w : Walk .template x y ts) : x + depth ts = y := by
  induction w with
  | nil => simp [depth]
  | cons _ _ ih => simpa only [depth,List.map_cons,List.sum_cons,Int.add_assoc] using ih

private theorem under (path : Reaches c t rest env parent body before role gap kind)
    (syn : body.all syntaxAtoms) (ok : check .template body x y) (hit : continuation kind) :
    0 < x + depth before := by
  induction path generalizing x y with
  | word => simp [continuation] at hit
  | token =>
    have h := (step ok).2.1
    simp [continuation] at hit
    rcases hit with rfl|rfl <;> change 1 ≤ x at h <;> simp [depth] <;> omega
  | @prior _ _ part suffix a _ _ _ _ past _ ih =>
    obtain ⟨s,ss⟩ := Bool.and_eq_true_iff.mp syn
    have pastWalk := walk past (by simpa using s) (single ok)
    have total := walk_total pastWalk
    have next := ih ss (step ok).2.2 hit
    rw [show depth (part ++ suffix) = depth part + depth suffix by simp [depth]]
    omega
  | @take _ _ a _ _ _ _ _ _ ih =>
    obtain ⟨opt,bound,_⟩ := step ok
    have child : check .template [a] x (x + (action .template a).2) := by
      simp [check,(Bool.and_eq_true_iff.mp opt).2,show (action .template a).1 ≤ x from bound]
    exact ih (by simpa [syntaxAtoms] using (Bool.and_eq_true_iff.mp syn).1) child hit
  | call mem _ _ _ ih =>
    have s := (Bool.and_eq_true_iff.mp syn).1
    exact ih (Bool.and_eq_true_iff.mp (syntax_rule s mem)).1 (rule s mem (step ok).2.1) hit
  | restricted _ ih =>
    have ok' := (step ok).2.2
    simp only [action,Int.add_zero] at ok'
    exact ih (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syn).2).1)
      (single ok') hit

private theorem root (ext : exteriorNT goal) :
    check .template [.call goal args] 0 0 := by
  cases goal <;> first | rfl | contradiction

/-- Any possible continuation at an exterior goal requires strictly
positive substitution depth. This includes paths beginning after any
number of completed templates and all nested substitutions. -/
theorem positive (syn : syntactic goal) (ext : exteriorNT goal)
    (hit : permits c goal args before .TemplateMiddle ∨ permits c goal args before .TemplateTail) :
    0 < depth before := by
  have s : [Atom.call goal args].all syntaxAtoms := by simpa [syntaxAtoms] using syn
  rcases hit with ⟨_,_,_,p⟩|⟨_,_,_,p⟩
  · simpa using under p s (root ext) (.inl rfl)
  · simpa using under p s (root ext) (.inr rfl)

end Ecma262.Grammar.Chart.Prefix.Substitution
