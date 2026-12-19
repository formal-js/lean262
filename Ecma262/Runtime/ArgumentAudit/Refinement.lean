module

public import Ecma262.Runtime.ArgumentAudit.Translation
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open Grammar ASI ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem children (refineTree : Refines c (.production nt ts ρ xs) result)
    (tag : nt = .ArgumentList ∨ nt = .Arguments) :
    ∃ ys, result = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  rcases tag with rfl | rfl
  all_goals
    cases refineTree with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

def Form (tree : Node) (path : List Nat) : Prop :=
  ∃ args, Layout tree path args ∧ Assignments args

/-- Supplemental grammars may replace syntax under any assignment expression.
The surrounding punctuation and argument boundaries survive both that
replacement and reinsertion of the original source spans. -/
theorem Layout.restore (shape : Layout raw path items) (ok : Assignments items)
    (changeTree : Refines c raw tree) (mask : List Bool) :
    Form (restoreSpans mask tree) path := by
  induction shape generalizing tree mask with
  | single =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inl rfl)
    cases steps with
    | cons first rest =>
      cases rest
      refine ⟨_,.single,?_⟩
      intro x mem
      cases List.mem_singleton.mp mem
      exact (Ecma262.Grammar.ASI.refines_restoreSpans_symbol first mask).trans (ok _ (.head _))
  | @spread e _ _ _ _ ellipsis =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inl rfl)
    cases steps with
    | cons t rest =>
      cases t
      cases rest with
      | cons first rest =>
        cases rest
        refine ⟨_,.spread ellipsis,?_⟩
        intro x mem
        cases List.mem_singleton.mp mem
        exact (Ecma262.Grammar.ASI.refines_restoreSpans_symbol first (mask.drop e.length)).trans (ok _ (.head _))
  | more _ comma ih =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inl rfl)
    cases steps with
    | cons prev rest =>
      obtain ⟨_,prior,valid⟩ := ih (fun a m => ok a (List.mem_append_left _ m)) prev mask
      cases rest with
      | cons t rest =>
        cases t
        cases rest with
        | cons last rest =>
          cases rest
          exact ⟨_,.more prior comma,pushed valid _ ((Ecma262.Grammar.ASI.refines_restoreSpans_symbol last _).trans
            (ok _ (List.mem_append_right _ (.head _))))⟩
  | moreSpread _ comma ellipsis ih =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inl rfl)
    cases steps with
    | cons prev rest =>
      obtain ⟨_,prior,valid⟩ := ih (fun a m => ok a (List.mem_append_left _ m)) prev mask
      cases rest with
      | cons t rest =>
        cases t
        cases rest with
        | cons e rest =>
          cases e
          cases rest with
          | cons last rest =>
            cases rest
            exact ⟨_,.moreSpread prior comma ellipsis,pushed valid _ ((Ecma262.Grammar.ASI.refines_restoreSpans_symbol last _).trans
              (ok _ (List.mem_append_right _ (.head _))))⟩
  | empty l u =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inr rfl)
    cases steps with
    | cons a rest =>
      cases a
      cases rest with
      | cons b rest =>
        cases b
        cases rest
        exact ⟨_,.empty l u,ok⟩
  | @parens l _ _ _ _ _ _ left _ right ih =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inr rfl)
    cases steps with
    | cons a rest =>
      cases a
      cases rest with
      | cons middle rest =>
        obtain ⟨args,sub,valid⟩ := ih ok middle (mask.drop l.length)
        cases rest with
        | cons b rest =>
          cases b
          cases rest
          exact ⟨_,.parens left sub right,valid⟩
  | @trailing l _ _ _ _ _ _ _ left _ comma right ih =>
    obtain ⟨_,rfl,steps⟩ := children changeTree (.inr rfl)
    cases steps with
    | cons a rest =>
      cases a
      cases rest with
      | cons middle rest =>
        obtain ⟨args,sub,valid⟩ := ih ok middle (mask.drop l.length)
        cases rest with
        | cons t rest =>
          cases t
          cases rest with
          | cons b rest =>
            cases b
            cases rest
            exact ⟨_,.trailing left sub comma right,valid⟩

theorem fromText (d : RefinedText c goal params source tree)
    (kind : goal = .Arguments ∨ goal = .ArgumentList) (path : List Nat) :
    Form tree path := by
  cases d with
  | parsed _ parse _ refined =>
    have form : Form (root parse) path := by
      rcases kind with rfl | rfl
      · exact generated parse path
      · exact argumentList parse path
    obtain ⟨args,layout,valid⟩ := form
    exact layout.restore valid refined.refines _

theorem Layout.compiled (layout : Layout tree path args)
    (ready : runtimeCoversReady tree = true) (ok : Compiles r opts cfg f args) :
    translateBody r cfg opts tree path = .ok (.part (.arguments (args.map (item f)))) := by
  unfold translateBody
  rw [ready]
  exact layout.translate ok _

end Ecma262.Runtime.ArgumentAudit
