module

public import Ecma262.Runtime.ExpressionCoverage.Context
public import Ecma262.Runtime.CheckedTree
public import Ecma262.Runtime.DynamicAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage
open LegacyAudit (Pass)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
variable {kind : DynamicKind} {texts : List JSString} {text : JSString}
  {source : DynamicSource kind texts text} {p b e : Node}

private theorem preserved {c : Config} (step : Refines c (.production k ts ρ xs) y) :
    ∃ ys, y = .production k ts ρ ys := by
  cases step <;> exact ⟨_,rfl⟩

/-- No outer syntactic nonterminal is fabricated for a fragment.
Recover its precise goal before and after applying supplemental rules. -/
theorem shape {c : Config} {args : List Argument} (parse : ASI.RefinedText c k args src n) :
    ∃ t a cs, n = .production k t a cs := by
  cases parse with
  | parsed _ raw _ refined =>
    have step := refined.refines
    cases raw with
    | call _ _ _ _ last =>
      cases last
      simp only [Grammar.root,List.append_nil] at step
      obtain ⟨_,rfl⟩ := preserved step
      rw [LegacyAudit.production]
      exact ⟨_,_,_,rfl⟩

end Ecma262.Runtime.DynamicCoverage
