module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Static
public import Ecma262.Runtime.ArrowAudit.Concise

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar SourceCode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x : Node} {ts us es l u : Grammar.Stream} {ρ σ τ : Env} {cfg : Config} {f : Frame}

/-- A wrapper forwards the declaration scope and starts label checks
at the same inherited context as its function body. -/
theorem forward {parent child : Node}
    (scope : Declarations.scopes parent = Declarations.scopes child)
    (labels : ∀ check ctx, Labels.inspect check parent ctx = Labels.inspect check child ctx)
    (ok : checkScope child = .ok () ∧ validLabelsFor cfg child = true) :
    validLabelsFor cfg parent = true ∧ checkScope parent = .ok () := by
  constructor
  · unfold validLabelsFor validLabels containsDuplicateLabels containsUndefinedBreakTarget
      containsUndefinedContinueTarget
    simp only [labels]
    exact ok.2
  · unfold checkScope lexicallyDeclaredNames varDeclaredNames
    rw [scope]
    exact ok.1

theorem ordinary_checks (test : items x = true)
    (eq : f.node .FunctionBody =
      .production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]]) :
    let b := block false es τ l f u
    validLabelsFor cfg b = true ∧ checkScope b = .ok () := by
  change validLabelsFor cfg (.production .ConciseBody es τ
      [.terminal l,f.node .FunctionBody,.terminal u]) = true ∧
    checkScope (.production .ConciseBody es τ
      [.terminal l,f.node .FunctionBody,.terminal u]) = .ok ()
  rw [eq]
  refine forward (child := .production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]])
    rfl ?_ (checks (ts := ts) (ρ := ρ) (us := us) (σ := σ) test cfg)
  intro check labels
  change (false || (Labels.inspect check (.production .FunctionBody ts ρ
    [.production .FunctionStatementList us σ [x]]) labels || (false || false))) = _
  simp

theorem async_checks (test : items x = true)
    (eq : f.children =
      [.production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]]]) :
    let b := block true es τ l f u
    validLabelsFor cfg b = true ∧ checkScope b = .ok () := by
  unfold block Frame.node
  rw [eq]
  refine forward (child := .production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]])
    rfl ?_ (checks (ts := ts) (ρ := ρ) (us := us) (σ := σ) test cfg)
  intro check labels
  change (false || ((Labels.inspect check (.production .FunctionBody ts ρ
    [.production .FunctionStatementList us σ [x]]) labels || false) || (false || false))) = _
  simp

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
