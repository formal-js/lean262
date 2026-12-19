module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.StatementAudit.BlocksDeclarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs : List Node}

private theorem lexical_using :
    StatementErrors.containsUsing (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]]) =
    StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) := by
  change ((StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) || false) || false) = _
  simp only [Bool.or_false]

/-- Only the direct declaration contributes to ContainsUsing. Any
initializers that contain their own resource scopes are irrelevant. -/
theorem lexical_plain
    (no : StatementErrors.containsUsing (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]]) = false) :
    StaticSeries.declaration (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]]) = true := by
  rw [lexical_using] at no
  exact Bool.not_eq_true' _ |>.mpr no

/-- A positive ContainsUsing on a retained lexical declaration forces a
resource production. The accepted statement check excludes an unrefined
cover. The words of the supplemental await-using head are recovered from
its own parse, with the ASI-restored spans. -/
theorem lexical_resource
    (site : Site ctx (.production .LexicalDeclaration vs τ xs))
    (yes : StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) = true) :
    StaticSeries.Resources.resource (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]]) = true := by
  obtain ⟨_,retained⟩ := generated site
  obtain ⟨_,_,_,_,ok,loc,_,_⟩ := site
  have checked := StaticSeries.lexical_checked ok ⟨_,loc⟩ (.self _)
  obtain ⟨_,_,_,_,rfl,kind,head,_,_,_,_,rfl,rfl,on,shape,_⟩ :=
    StatementAudit.Blocks.Resource.form retained checked yes
  cases shape with
  | letHead | constHead => contradiction
  | resource word => exact beq_iff_eq.mpr word
  | asyncResource a u => exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr a,beq_iff_eq.mpr u⟩

theorem lexical
    (site : Site ctx (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]])) :
    StaticSeries.Resources.declaration (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .LexicalDeclaration vs τ xs]]) = true := by
  apply Bool.or_eq_true_iff.mpr
  cases yes : StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) with
  | false => exact .inl (lexical_plain (lexical_using.trans yes))
  | true => exact .inr (lexical_resource (site.down ⟨[0,0],rfl⟩) yes)

end Ecma262.Runtime.ExpressionCoverage.Total
