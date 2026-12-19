module

public import Ecma262.Runtime.EvalCoverage.Supply

@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {d : Option EvalContext} {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
open StatementAudit (tree inner)

def context (r : Realm) (opts : Options) (d : Option EvalContext) (n : Node) : ExpressionCoverage.Context :=
  ⟨r,opts,(Entry.eval d).config (sourceFeatures r opts),
    {annexB := r.browser, strict := (Entry.eval d).origin.initial n}⟩

theorem outer (d : Option EvalContext) (f : Features) (n : Node) :
    Flow.outer (.eval d) f n = (Entry.eval d).origin.initial n := by
  cases d <;> simp [Flow.outer,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial,
    show (NT.Script == NT.Module) = false from rfl]

theorem root (ok : Accepted (.eval d) (sourceFeatures r opts) src n) : Site (context r opts d n) n := by
  refine ⟨.eval d,_,_,[],CheckedTree.of_accepted ok,rfl,?_,rfl⟩
  intro strict
  rw [outer]
  change (Entry.eval d).origin.initial n = true at strict
  rw [strict]
  exact inherited (path := []) (root := n) rfl false

theorem expressions (ok : Accepted (.eval d) (sourceFeatures r opts) src n) :
    Directive.Supply (context r opts d n) n :=
  supply (root ok) (CheckedTree.of_accepted ok) rfl rfl (Bool.or_false _)

theorem valid (ok : Accepted (.eval d) (sourceFeatures r opts) src n) :
    Valid (context r opts d n) n := by
  have complete := ok.parsed.complete
  refine ⟨complete,?_⟩
  intro path y q occ query
  have checked := ((sequence_ok _ _).mp ok.errors).1
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have expr := checked.1
  unfold ExpressionErrors.check at expr
  simp only [stable,complete,ite_true] at expr
  have mode : atPath (Flow.outer (.eval d) (sourceFeatures r opts) n) n path = some q := by
    rw [outer]; exact query
  have here := checked_at expr occ mode
  split at here
  next good => exact ⟨good,here⟩
  next => contradiction

theorem checked (ok : Accepted (.eval d) (sourceFeatures r opts) src (tree ts us ρ σ x))
    (kind : x.symbol = some .StatementList) :
    let n := tree ts us ρ σ x
    validLabelsFor (context r opts d n).cfg n = true ∧ StatementErrors.containsUsing x = false := by
  let n := tree ts us ρ σ x
  have pass := ((sequence_ok _ _).mp ok.errors).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at pass
  simp only [stable,complete,ite_true,sequence_ok] at pass
  have stmts := pass.2.1
  unfold validStatements at stmts
  simp only [stable,complete,ite_true] at stmts
  have pos : occurrence n [0] = some (inner us σ x) := rfl
  have mode : atPath (Flow.outer (.eval d) (sourceFeatures r opts) n) n [0] =
      some ((Entry.eval d).origin.initial n) := by
    rw [outer]
    cases (Entry.eval d).origin.initial n <;> rfl
  obtain ⟨localOk,labels⟩ := (sequence_ok _ _).mp (checked_at stmts pos mode)
  constructor
  · unfold inner at labels
    simp only [Node.symbol] at labels
    split at labels
    · rename_i valid
      exact (labelEq (x := tree ts us ρ σ x) (y := inner us σ x) (fun _ => Bool.or_false _)).trans valid
    · split at labels <;> contradiction
  · have direct : StatementErrors.direct (inner us σ x) .StatementList = some x := by
      simp [inner,StatementErrors.direct,Node.children,kind]
    simp only [validStatementNode,inner,Node.symbol,show StatementErrors.direct
        (.production .ScriptBody us σ [x]) .StatementList = some x from direct,Option.any_some] at localOk
    split at localOk
    · contradiction
    · exact Bool.eq_false_iff.mpr (by assumption)

end Ecma262.Runtime.EvalCoverage
