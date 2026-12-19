module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Address
public import Ecma262.Runtime.ExpressionCoverage.Core
public import Ecma262.Runtime.ModuleCoverage.Header
public import Ecma262.Runtime.StrictMode

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar SourceCode StrictMode AnnexC ScriptSyntax ExportAudit ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- Modules are strict at the parse goal and throughout translation.
The optional web-compatible checks are the same ones used by acceptance. -/
def context (r : Realm) (opts : Options) : Context :=
  ⟨r,opts,ModuleBody.cfg r,ModuleBody.cfg r⟩

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source} {path : List Nat}
    {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

theorem valid (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some x) : Valid (context r opts) x := by
  refine ⟨complete_at ok.parsed.complete pos,?_⟩
  intro suffix y strict inside query
  have strictAt : some true = some strict := (inherited inside false).symm.trans query
  cases Option.some.inj strictAt
  have checks := module_at ok (occurrence_append pos inside)
  exact ⟨checks.expression,checks.primary⟩

theorem input (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some (.production k ts ρ xs)) :
    Input (context r opts) k (.production k ts ρ xs) :=
  ⟨retained ok.parsed pos,valid ok pos⟩

theorem typed (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some (.production k ts ρ xs))
    (supported : core (.production k ts ρ xs) = true)
    (m : k ∈ categories) (ordinary : k ≠ .CoalesceExpressionHead) :
    Typed (context r opts) (.production k ts ρ xs) :=
  core_typed supported (.self _) m ordinary (input ok pos)

/-- The compiler's base path can differ from the path of the occurrence.
For the body of an export it is the singleton module item index. -/
theorem translated (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some x)
    (code : Typed (context r opts) x) (base : List Nat) :
    ∃ e, translateBody r (ModuleBody.cfg r) opts x base = .ok (.expr e) ∧
      Metadata (context r opts) x e := by
  have ready : runtimeCoversReady x = true := by
    have complete := (valid ok pos).complete
    rw [runtimeCoversReady_eq]
    rwa [Supplemental.normalize_complete complete]
  unfold translateBody
  rw [ready]
  exact code base (Tail.functionRoot true x)

end Ecma262.Runtime.ModuleCoverage.Expressions
