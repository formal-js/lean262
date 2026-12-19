module

public import Ecma262.Runtime.SourceDecision.Blocks
public import Ecma262.Grammar.Traversal

@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI Grammar.Declarations SourceCode Conformance
open SourceTranslation SourceAgreement SourceAgreement.Blocks

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

/-- Facts needed at each syntax node. For a Block the actual declaration
calculation must succeed, including both the lexical and the var scopes. -/
inductive Plain : Node → Prop
  | terminal : Plain (.terminal ts)
  | production (kind : nt ∈ relevant)
      (scope : nt = .Block → scopes (.production nt ts e xs) = .ok (.same {}))
      (below : ∀ x ∈ xs, Plain x) : Plain (.production nt ts e xs)

namespace Plain
variable {n : Node} {ts : Grammar.Stream} {e : Env} {xs : List Node} {nt : NT}

theorem parent (ok : nt ∈ relevant) (other : nt ≠ .Block)
    (below : ∀ x ∈ xs, Plain x) : Plain (.production nt ts e xs) :=
  .production ok (fun eq => False.elim (other eq)) below

theorem one (ok : nt ∈ relevant) (other : nt ≠ .Block)
    (child : Plain n) : Plain (.production nt ts e [n]) :=
  .parent ok other (by simpa using child)

theorem child (ok : Plain n) : ∀ x ∈ n.children, Plain x := by
  cases ok with
  | terminal => simp [Node.children]
  | production _ _ below => exact below

theorem neutral (ok : Plain n) : Neutral n := by
  induction ok with
  | terminal => exact .terminal _
  | production tag _ _ ih =>
    have included : ∀ x ∈ relevant, x ∈ tags := by decide
    exact .parent (included _ tag) ih

theorem noPatterns (ok : Plain n) : regularExpressions n = [] := by
  induction ok with
  | terminal => rfl
  | @production nt ts e xs tag _ _ ih =>
    unfold regularExpressions at *
    rw [Node.fold,Supplemental.fold_children]
    change (xs.map _).flatten = []
    exact List.flatten_eq_nil_iff.mpr (fun _ mem => by
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
      exact ih _ m)

theorem expressions (ok : Plain n) (strict mod web json : Bool) :
    validExpressionNode strict mod web n = true ∧
    ExpressionErrors.checkPrimary strict mod json n = .ok () := by
  cases ok with
  | terminal => exact ⟨rfl,rfl⟩
  | production tag _ _ =>
    simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | exact ⟨rfl,rfl⟩ | (rcases tag with rfl | tag) | subst_vars

theorem functions (ok : Plain n) (cfg : Config) :
    (match n.symbol with
    | some .FunctionBody => checkScope n
    | some .ClassTail => do unless validClassTail n do throw ModuleSyntaxError.syntaxError
    | _ => checkFunction cfg n) = .ok () := by
  cases ok with
  | terminal => rfl
  | production tag _ _ =>
    simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | rfl | (rcases tag with rfl | tag) | subst_vars

theorem statements (ok : Plain n) (cfg : Config) (web catchVar : Bool) :
    validStatementNode cfg web catchVar n = .ok () := by
  cases ok with
  | terminal => rfl
  | @production k d env children tag scope next =>
    simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at tag
    rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    · have valid := BlockList.valid (scope rfl)
      simp only [validStatementNode,Node.symbol,valid]; rfl
    · have none : (StatementErrors.direct (.production .ScriptBody d env children)
          .StatementList).any StatementErrors.containsUsing = false := by
        simp only [StatementErrors.direct,Node.children,Option.any]
        split <;> try rfl
        rename_i eq
        exact (next _ (List.mem_of_find?_eq_some eq)).neutral.usingFree
      simp only [validStatementNode,Node.symbol,none]; rfl


theorem checked (ok : Plain n) (ready : fullyRefined n = true)
    (cfg : Config) (f : Features) (json : Bool) : checkTreeMode cfg f n json = .ok () := by
  have expr : ExpressionErrors.check cfg f.callTargets json n = .ok () := by
    simp only [ExpressionErrors.check,Supplemental.normalize_complete ready,ready,
      ite_true,Bind.bind,Except.bind]
    apply Traversal.walk ok child
    intro x p mode
    obtain ⟨yes,done⟩ := p.expressions mode cfg.moduleGoal f.callTargets json
    rw [yes]
    exact done
  have stmt : validStatements cfg f.callTargets f.catchVariables n = .ok () := by
    simp only [validStatements,Supplemental.normalize_complete ready,ready,
      ite_true,Bind.bind,Except.bind,pure,Except.pure]
    apply Traversal.walk ok child
    intro x p mode
    rw [p.statements]
    have labels := p.neutral.validLabels {cfg with strict := mode}
    have noIf : x.symbol ≠ some .IfStatement := by
      cases p with
      | terminal => exact fun h => nomatch h
      | production kind _ _ =>
        intro eq
        cases eq
        exact (by decide : NT.IfStatement ∉ relevant) kind
    cases e : x.symbol with
    | none => rfl
    | some nt =>
      simp only [labels]
      split <;> first | rfl | exact False.elim (noIf (by grind))
  simp only [checkTreeMode,Supplemental.normalize_complete ready,ready,
    ite_true,expr,stmt,Bind.bind,Except.bind,pure,Except.pure]
  apply Traversal.walk ok child
  exact fun _ h mode => h.functions {cfg with strict := mode}

end Plain
end Ecma262.Runtime.SourceDecision.Blocks
