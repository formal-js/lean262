import Ecma262.Runtime.ExpressionCoverage.Assignment
import Checks.AssignmentAudit

namespace Checks.AssignmentSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Grammar.ASI ExpressionCoverage.Assignment
open Checks.AssignmentAudit (parsed bare)
open Checks.PatternAudit (arrayLhs replaceArray emptyPattern rhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

private def checks (ctx : Context) (t : Node) := forEachWithMode ctx.cfg.strict t
  (fun strict node => do
    unless validExpressionNode strict ctx.cfg.moduleGoal ctx.web node do
      throw ModuleSyntaxError.syntaxError
    ExpressionErrors.checkPrimary strict ctx.cfg.moduleGoal false node)

private theorem inputOf {ctx : Context} (d : Parse ctx.grammar .AssignmentExpression args ts)
    (step : FullyRefines ctx.grammar (root d) t) (same : restoreSpans [] t = t)
    (ok : checks ctx t = .ok ()) : Input ctx .AssignmentExpression t := by
  refine ⟨same ▸ (before_parse d).retained step.refines [],step.complete,?_⟩
  intro path y strict whereIs mode
  have localOk := AnnexC.checked_at ok whereIs mode
  split at localOk
  · exact ⟨by assumption,localOk⟩
  · contradiction

private theorem operands {ctx : Context} {t a op b : Node}
    (kids : t.children = [a,op,b])
    (left : (a.symbol = some .LeftHandSideExpression ∧ Typed ctx a) ∨
      (a.symbol = some .AssignmentPattern ∧ Pattern ctx a))
    (tok : op.symbol = none ∨ op.symbol = some .AssignmentOperator)
    (last : b.symbol = some .AssignmentExpression) (right : Typed ctx b) : Ready ctx t := by
  constructor
  · intro y mem k kind h
    have sym := Ecma262.Runtime.ExpressionCoverage.Input.symbol_eq h
    rw [kids] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · rcases left with plain|pat
      · exact plain.2
      · cases sym.symm.trans pat.1; contradiction
    · rcases tok with eq|eq
      · cases sym.symm.trans eq
      · cases sym.symm.trans eq; contradiction
    · exact right
  · intro y mem h
    have sym := Ecma262.Runtime.ExpressionCoverage.Input.symbol_eq h
    rw [kids] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · rcases left with plain|pat
      · cases sym.symm.trans plain.1
      · exact pat.2
    · rcases tok with eq|eq <;> cases sym.symm.trans eq
    · cases sym.symm.trans last

def child (t : Node) (i : Nat) := t.children[i]?.getD (.terminal [])

def ctx (r : Realm) : Context := ⟨r,{},{},{}⟩

variable (r : Realm)

theorem logical :
    let t := root (parsed bare (.logical .coalesce))
    Input (ctx r) .AssignmentExpression t ∧ Typed (ctx r) t := by
  intro t
  have h : Input (ctx r) .AssignmentExpression t :=
    inputOf (parsed bare (.logical .coalesce)) ⟨.unchanged,rfl⟩ rfl rfl
  refine ⟨h,typed h ?_⟩
  apply operands (a := child t 0) (op := child t 1) (b := child t 2) rfl
    (.inl ⟨rfl,?_⟩) (.inl rfl) rfl
  · intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · intro path tail
    cases tail <;> exact ⟨Syntax.identifierExpr false (lit "eval").val,rfl,rfl,rfl,rfl⟩

theorem destructuring :
    let t := replaceArray (root (parsed arrayLhs .plain))
    Input (ctx r) .AssignmentExpression t ∧ Typed (ctx r) t := by
  intro t
  have h : Input (ctx r) .AssignmentExpression t :=
    inputOf (parsed arrayLhs .plain) (Checks.AssignmentAudit.array_assignment r).1 rfl rfl
  refine ⟨h,typed h ?_⟩
  apply operands (a := child t 0) (op := child t 1) (b := child t 2) rfl
    (.inr ⟨rfl,?_⟩) (.inl rfl) rfl
  · intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · intro path
    exact ⟨emptyPattern,rfl⟩

theorem unsigned_shift :
    let t := root (parsed bare (.compound .ushr))
    Input (ctx r) .AssignmentExpression t ∧ Typed (ctx r) t := by
  intro t
  have h : Input (ctx r) .AssignmentExpression t :=
    inputOf (parsed bare (.compound .ushr)) ⟨.unchanged,rfl⟩ rfl rfl
  refine ⟨h,typed h ?_⟩
  apply operands (a := child t 0) (op := child t 1) (b := child t 2) rfl
    (.inl ⟨rfl,?_⟩) (.inr rfl) rfl
  · intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · intro path tail
    cases tail <;> exact ⟨Syntax.identifierExpr false (lit "eval").val,rfl,rfl,rfl,rfl⟩

def inherited : Parse {} .AssignmentExpression [.on .In] [Checks.PatternAudit.thisT] :=
  Checks.PatternAudit.thisRhs (rest := []) .done

theorem ordinary :
    Input (ctx r) .AssignmentExpression (root inherited) ∧ Typed (ctx r) (root inherited) := by
  have h : Input (ctx r) .AssignmentExpression (root inherited) :=
    inputOf inherited ⟨.unchanged,rfl⟩ rfl rfl
  have kids : (root inherited).children = [child (root inherited) 0] := rfl
  refine ⟨h,typed h ⟨?_,?_⟩⟩
  · intro x mem k kind item
    rw [kids,List.mem_singleton] at mem
    subst x
    intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · intro x mem p
    rw [kids,List.mem_singleton] at mem
    subst x
    have sym := Ecma262.Runtime.ExpressionCoverage.Input.symbol_eq p
    contradiction

end Checks.AssignmentSupport
