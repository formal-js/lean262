module

public import Ecma262.Runtime.DynamicCoverage.Shape
public import Ecma262.Runtime.EvalCoverage.Supply
public import Ecma262.Runtime.DynamicAudit

@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
variable {kind : DynamicKind} {texts : List JSString} {text : JSString}
  {source : DynamicSource kind texts text} {p b e : Node}

def context (r : Realm) (opts : Options) (n : Node) : ExpressionCoverage.Context :=
  ⟨r,opts,{annexB := r.browser},{annexB := r.browser,strict := hasUseStrictDirective n}⟩

def Fragment (r : Realm) (opts : Options) (k : NT) (x : Node) : Prop :=
  let ctx := context r opts x
  Site ctx x ∧ Directive.Supply ctx x ∧ Input ctx k x

theorem fragment {args : List Argument}
    (parse : ASI.RefinedText (dynamicParseConfig (sourceFeatures r opts)) k args src n)
    (check : checkTree (dynamicConfig (sourceFeatures r opts) n) (sourceFeatures r opts) n = .ok ()) :
    Fragment r opts k n := by
  have h : CheckedTree .script (sourceFeatures r opts) src n :=
    ⟨⟨_,_,parse⟩,check⟩
  have site : Site (context r opts n) n := by
    refine ⟨.script,_,_,[],h,rfl,?_,rfl⟩
    intro strict
    rw [Flow.scriptMode]
    change scriptIsStrict n = true at strict
    rw [strict]
    exact inherited (path := []) (root := n) rfl false
  refine ⟨site,EvalCoverage.supply site h rfl rfl (Bool.or_false _),?_,parse.complete,?_⟩
  · obtain ⟨_,_,_,rfl⟩ := shape parse
    exact ModuleCoverage.Expressions.retained (path := []) parse rfl
  intro path y q found mode
  have checks := h.checks
  have complete := parse.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checks
  simp only [stable,complete,ite_true,sequence_ok] at checks
  have expr := checks.1
  unfold ExpressionErrors.check at expr
  simp only [stable,complete,ite_true] at expr
  have query : atPath (Flow.outer .script (sourceFeatures r opts) n) n path = some q := by
    rw [Flow.scriptMode]; exact mode
  have here := checked_at expr found query
  split at here
  next good => exact ⟨good,here⟩
  next => contradiction

end Ecma262.Runtime.DynamicCoverage
