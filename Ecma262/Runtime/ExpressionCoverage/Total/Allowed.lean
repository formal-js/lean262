module

public import Ecma262.Runtime.ExpressionCoverage.Total.Arrows
public import Ecma262.Runtime.ExpressionCoverage.Total.Functions
public import Ecma262.Runtime.ExpressionCoverage.Total.Methods
public import Ecma262.Runtime.ExpressionCoverage.Total.Static
public import Ecma262.Runtime.ExpressionCoverage.Script.Definitions

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)

theorem member (site : Site ctx x) : Nested.memberCheck x = true := by
  unfold Nested.memberCheck
  split
  · rename_i h
    cases x with
    | terminal => contradiction
    | token => cases Option.some.inj h; have := noToken site; contradiction
    | production => cases Option.some.inj h; exact methodCheck site
  · rename_i h
    cases x with
    | terminal => contradiction
    | token => cases Option.some.inj h; have := noToken site; contradiction
    | production =>
      cases Option.some.inj h
      exact staticBlock site (fun _ _ => rfl)
  · rfl

theorem allowed (site : Site ctx x) (given : SmallerItems x) : Script.allowed x = true := by
  cases x with
  | terminal => rfl
  | token k t xs =>
    have no := noToken site
    simp only [Script.allowed,Node.symbol]
    repeat' split
    · rename_i m
      simp only [List.contains_iff_mem,Arrow.kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> contradiction
    · rename_i m
      simp only [List.contains_iff_mem,Functions.kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> contradiction
    · subst k; contradiction
    · subst k; contradiction
    · rfl
  | production k ts ρ xs =>
    simp only [Script.allowed,Node.symbol]
    repeat' split
    · exact arrows site (List.contains_iff_mem.mp (by assumption)) given
    · exact functions site (List.contains_iff_mem.mp (by assumption)) given
    · subst k; exact methodBody site given
    · subst k; exact staticBlock site given
    · rfl

theorem coverage (site : Site ctx x) (given : SmallerItems x) : Script.covers x = true := by
  induction x using WellFounded.induction (measure (fun node : Node => sizeOf node)).wf
  rename_i x ih
  refine Script.syntax_iff.mpr ⟨allowed site given,?_⟩
  intro y mem
  have pos := (Within.self x).child mem
  refine ih y pos.smaller (site.down pos.position) ?_
  intro ts ρ xs here valid
  exact given (pos.position.below here) valid

end Ecma262.Runtime.ExpressionCoverage.Total
