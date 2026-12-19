module

public import Ecma262.Runtime.ModuleCoverage.Switch.Items

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Switch
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items Order)
open StatementAudit.Switch (Inputs Clean allParts compiled web result)
open LoopAudit
open Grammar.Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c cfg : Config}
    {s : Site} {a : Article} {articles : List Article} {i : Nat} {path pos : List Nat}
    {k : NT} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

theorem checked (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production k ts ρ xs)) :
    LoopAudit.accepted r opts (ModuleBody.cfg r) (.production k ts ρ xs) = .ok () := by
  obtain ⟨_,found⟩ := pos
  simpa [LoopAudit.accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures]
    using (module_at ok found).statement


private theorem noUsing
    (valid : accepted r opts cfg (.production k ts ρ xs) = .ok ())
    (kind : k = .CaseClause ∨ k = .DefaultClause)
    (direct : StatementErrors.direct (.production k ts ρ xs) .StatementList = some x) :
    StatementErrors.containsUsing x = false := by
  rcases kind with rfl|rfl <;>
    simp only [accepted,validStatementNode,Node.symbol,direct,Option.any_some] at valid
  all_goals
    split at valid
    · cases valid
    · exact Bool.eq_false_iff.mpr (by assumption)


def caseTest : Node → Bool
  | .production .CaseClause _ _ [.terminal _,.production .Expression ..,.terminal _] => true
  | .production .CaseClause _ _ [.terminal _,.production .Expression ..,.terminal _,
      list@(.production .StatementList _ ρ _)] => !ρ .Return && simple list
  | _ => false

def defaultTest : Node → Bool
  | .production .DefaultClause _ _ [.terminal _,.terminal _] => true
  | .production .DefaultClause _ _ [.terminal _,.terminal _,list@(.production .StatementList _ ρ _)] =>
      !ρ .Return && simple list
  | _ => false

def clausesTest : Node → Bool
  | .production .CaseClauses _ _ [x@(.production .CaseClause ..)] => caseTest x
  | .production .CaseClauses _ _ [prev@(.production .CaseClauses ..),x@(.production .CaseClause ..)] =>
      clausesTest prev && caseTest x
  | _ => false

theorem clause (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (test : caseTest x = true) (path : List Nat) :
    ∃ e p, compile r opts x path (ModuleBody.cfg r) false = .ok (.cases [(e,p)]) ∧
      Agrees (scopes x) [p] := by
  unfold caseTest at test
  split at test
  · obtain ⟨_,done⟩ := Branches.guard ok (pos.child (.tail _ (.head _))).position supply (1::path)
    rw [compiled (by decide) (checked ok pos) (.word (.call done (.word .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,StatementAudit.Switch.Good.empty⟩
  · obtain ⟨_,done⟩ := Branches.guard ok (pos.child (.tail _ (.head _))).position supply (1::path)
    obtain ⟨off,pass⟩ := Bool.and_eq_true_iff.mp test
    have valid := checked ok pos
    obtain ⟨_,code,names⟩ := list ok (pos.child (.tail _ (.tail _ (.tail _ (.head _))))).position
      supply pass (by simpa using off) (noUsing valid (.inl rfl) rfl) (3::path)
    rw [compiled (by decide) valid (.word (.call done (.word (.call code .done)))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,names.group⟩
  · contradiction

theorem fallback (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (test : defaultTest x = true) (path : List Nat) :
    ∃ p, compile r opts x path (ModuleBody.cfg r) false = .ok (.defaultClause p) ∧
      Agrees (scopes x) [p] := by
  unfold defaultTest at test
  split at test
  · rw [compiled (path := path) (by decide) (checked ok pos) (.word (.word .done)) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,StatementAudit.Switch.Good.empty⟩
  · obtain ⟨off,pass⟩ := Bool.and_eq_true_iff.mp test
    have valid := checked ok pos
    obtain ⟨_,code,names⟩ := list ok (pos.child (.tail _ (.tail _ (.head _)))).position
      supply pass (by simpa using off) (noUsing valid (.inr rfl) rfl) (2::path)
    rw [compiled (by decide) valid (.word (.word (.call code .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names.group⟩
  · contradiction

theorem clauses {x : Node} (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (test : clausesTest x = true) (path : List Nat) :
    ∃ cs, compile r opts x path (ModuleBody.cfg r) false = .ok (.cases cs) ∧
      Agrees (scopes x) (cs.map Prod.snd) := by
  rw [clausesTest.eq_def] at test
  split at test
  · obtain ⟨_,_,code,names⟩ := clause ok (pos.child (.head _)).position supply test (0::path)
    rw [compiled (by decide) (checked ok pos) (.call code .done) (.inr ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names⟩
  · obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨cs,first,a⟩ := clauses ok (pos.child (.head _)).position supply prior (0::path)
    obtain ⟨e,p,code,b⟩ := clause ok (pos.child (.tail _ (.head _))).position supply last (1::path)
    rw [compiled (by decide) (checked ok pos) (.call first (.call code .done)) (.inr ⟨_,_,rfl⟩)]
    refine ⟨cs ++ [(e,p)],rfl,?_⟩
    rw [List.map_append]
    exact a.append b
  · contradiction
termination_by sizeOf x
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ModuleCoverage.Switch
