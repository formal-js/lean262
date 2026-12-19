module

public import Ecma262.Runtime.StatementAudit.BindingPatterns.Assemble

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ExpressionCoverage
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : ScriptSyntax.Options} {n x y root : Node} {s : Site} {k : NT} {ctx : Context}

namespace BindingPatterns
open SourceAgreement

private theorem spanned_at (h : Spanned n) (pos : Within n x) : Spanned x := by
  obtain ⟨path,found⟩ := pos
  induction path generalizing n with
  | nil => cases found; exact h
  | cons i path ih =>
    cases slot : n.children[i]? with
    | none => simp [AnnexC.occurrence,slot] at found
    | some sub =>
      simp only [AnnexC.occurrence,slot] at found
      apply ih _ found
      have m := List.mem_of_getElem? slot
      cases h with
      | terminal => contradiction
      | token _ each | production _ each => exact each _ m

/-- Direct grammar parses can also be used without constructing an
ASI witness when every span is the concatenation of its children. -/
theorem aligned_of_spanned (h : Spanned n) : Aligned n := by
  intro y pos tag ns bound
  have spans := spanned_at h pos
  cases y with
  | token | terminal => contradiction
  | production nt ts ρ xs =>
    cases tag
    cases spans with
    | production eq _ =>
      suffices ∃ name, ns = [name] by
        obtain ⟨name,rfl⟩ := this
        exact ⟨_,rfl,DeclarationAudit.id_same eq bound⟩
      change Declarations.identifierNames _ = _ at bound
      unfold Declarations.identifierNames at bound
      split at bound
      · rename_i _ _ tok _
        cases dec : ModuleNames.identifier tok with
        | error => rw [dec] at bound; contradiction
        | ok id => rw [dec] at bound; cases bound; exact ⟨_,rfl⟩
      · split at bound <;> first | contradiction | (cases bound; exact ⟨_,rfl⟩)
      · contradiction

theorem Ready.of_smaller (strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict)
    (agree : Aligned n) (ih : Smaller ctx n) : Ready ctx n :=
  ⟨strict,agree,fun y below => (ih y below).get (by decide)⟩

theorem Ready.of_core (strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict)
    (agree : Aligned n) (covered : core n = true) : Ready ctx n :=
  ⟨strict,agree,fun _ below => core_typed covered below.position (by decide) (by decide)⟩

end BindingPatterns

namespace Bindings

/-- Direct declaration support including all nested patterns, using
the same expression translation hypothesis as their computed keys and
initializers. The containing tree can be any ancestor of the site. -/
theorem patterns_within (source : Input (ExpressionCoverage.script r opts n) k s.tree)
    (whereIs : Within root s.tree) (agree : BindingPatterns.Aligned root)
    (expr : ∀ x, Within root x → Input (ExpressionCoverage.script r opts n) .AssignmentExpression x →
      Typed (ExpressionCoverage.script r opts n) x) : Ready r opts n y s k := by
  intro x path route
  have here := whereIs.trans route.within
  unfold Demand
  split
  · rename_i tag
    exact (expr _ here (route.input source tag)).expression path false
  · rename_i tag
    refine BindingPatterns.patternWithin (route.input source tag) here ⟨?_,agree,?_⟩ path
    · exact Bool.or_false _
    · exact fun _ below => expr _ below.position
  · exact True.intro

theorem ready_patterns (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (covered : core n = true) : Ready r opts n y s k := by
  rcases kind with rfl|rfl <;>
    exact patterns_within (declarationInput ok req) ⟨_,req.occurrence⟩
      (BindingPatterns.aligned ok.parsed (.self _))
      (fun _ here => core_typed covered here (by decide) (by decide))

theorem local_patterns (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (covered : core n = true) : Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_patterns ok req kind covered)

end Bindings
end Ecma262.Runtime.StatementAudit
