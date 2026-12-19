module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Syntax
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x y : Node} {ts us : Grammar.Stream} {ρ σ : Env}

/-- These lists contain neither declarations nor jumps. Expressions
may contain arbitrary further code, whose scope is checked separately. -/
private structure Summary (k : NT) (x : Node) : Prop where
  shape : ∃ ts ρ xs, x = .production k ts ρ xs
  scope : scopes x = .ok (.same {})
  labels : ∀ check labels, Labels.inspect check x labels = false

private theorem one (test : item x = true) : Summary .StatementListItem x := by
  unfold item at test
  split at test <;> try contradiction
  split at test <;> try contradiction
  all_goals exact ⟨⟨_,_,_,rfl⟩,rfl,fun _ _ => rfl⟩

private theorem single (last : Summary .StatementListItem x) :
    Summary .StatementList (.production .StatementList ts ρ [x]) := by
  refine ⟨⟨_,_,_,rfl⟩,?_,?_⟩
  · obtain ⟨_,_,_,rfl⟩ := last.shape
    exact last.scope
  · intro check labels
    change (Labels.inspect check x labels || false) = false
    rw [last.labels]; rfl

private theorem append (prior : Summary .StatementList x) (last : Summary .StatementListItem y) :
    Summary .StatementList (.production .StatementList ts ρ [x,y]) := by
  refine ⟨⟨_,_,_,rfl⟩,?_,?_⟩
  · have eq : scopes (.production .StatementList ts ρ [x,y]) =
        (do return (← scopes x).append (← scopes y)) := by
      obtain ⟨_,_,_,rfl⟩ := prior.shape
      obtain ⟨_,_,_,rfl⟩ := last.shape
      rfl
    rw [eq,prior.scope,last.scope]
    rfl
  · intro check labels
    let cleared := Labels.clearPending check labels
    change (Labels.inspect check x cleared || (Labels.inspect check y cleared || false)) = false
    rw [prior.labels,last.labels]; rfl

private theorem summarize (test : items x = true) : Summary .StatementList x := by
  fun_induction items x
  · exact single (one test)
  · rename_i ih
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
    exact append (ih left) (one right)
  · contradiction

theorem closed (test : items x = true) : ∀ check labels, Labels.inspect check x labels = false :=
  (summarize test).labels

theorem scopes_empty (test : items x = true) : scopes x = .ok (.same {}) :=
  (summarize test).scope

theorem names (test : items x = true) :
    lexicallyDeclaredNames x = .ok [] ∧ varDeclaredNames x = .ok [] ∧
    topLevelLexicallyDeclaredNames x = .ok [] ∧ topLevelVarDeclaredNames x = .ok [] := by
  unfold lexicallyDeclaredNames varDeclaredNames topLevelLexicallyDeclaredNames topLevelVarDeclaredNames
  rw [scopes_empty test]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem body (test : items x = true) :
    Summary .FunctionBody (.production .FunctionBody ts ρ
      [.production .FunctionStatementList us σ [x]]) := by
  refine ⟨⟨_,_,_,rfl⟩,?_,?_⟩
  · obtain ⟨_,_,_,rfl⟩ := (summarize test).shape
    change (do return Scopes.same (← scopes _).top : Declarations.Result) = _
    rw [scopes_empty test]; rfl
  · intro check labels
    change ((Labels.inspect check x labels || false) || false) = false
    rw [closed test]; rfl

theorem checks (test : items x = true) (cfg : Config) :
    let b := Node.production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]]
    checkScope b = .ok () ∧ validLabelsFor cfg b = true := by
  have h := body (ts := ts) (ρ := ρ) (us := us) (σ := σ) test
  dsimp only
  constructor
  · unfold checkScope lexicallyDeclaredNames varDeclaredNames
    rw [h.scope]; rfl
  · simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
      containsUndefinedContinueTarget,h.labels]
    rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
