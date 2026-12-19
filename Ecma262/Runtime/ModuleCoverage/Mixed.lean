module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Shape
public import Ecma262.Runtime.ModuleCoverage.For.Strong

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}

open ExportAudit

theorem iteration (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n (.production k vs τ ys))
    (test : loop k τ ys = true)
    (bodies : ∀ ls α ns, Node.production .Statement ls α ns ∈ ys →
      While.Code r opts false (.production .Statement ls α ns)) :
    While.Code r opts close (While.iterate ts ρ us σ ws υ (.production k vs τ ys)) := by
  unfold loop at test
  split at test
  · exact While.pre ok pos supply (bodies _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · exact While.post ok pos supply (bodies _ _ _ (.tail _ (.head _)))
  · exact For.nested ok supply pos (.inl rfl) (by simpa using test) bodies
  · exact For.nested ok supply pos (.inr rfl) (by simpa using test) bodies
  · contradiction

theorem compiled {x : Node} {close : Bool} (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x) (test : shape close x = true) :
    Compiled r opts close x := by
  rw [shape.eq_def] at test
  split at test <;> subst_vars
  · obtain ⟨valid,inside⟩ := Bool.and_eq_true_iff.mp test
    apply iteration ok supply _ valid
    · intro t e ns mem
      have pass := List.all_eq_true.mp inside ⟨_,mem⟩ (List.mem_attach ..)
      change (false || shape false (.production .Statement t e ns)) = true at pass
      have sub := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
      exact compiled ok supply (sub.child mem).position (show shape false _ = true from pass)
    · exact pos.trans ⟨[0,0,0],rfl⟩
  · obtain ⟨mark,inside⟩ := Bool.and_eq_true_iff.mp test
    apply While.label ok _ (eq_of_beq mark) (compiled ok supply (pos.trans ⟨[0,2,0],rfl⟩) inside)
    exact pos.trans ⟨[0,0],rfl⟩
  · apply single ok _ supply (compiled ok supply (pos.trans ⟨[0,4],rfl⟩) test)
    exact pos.trans ⟨[0],rfl⟩
  · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp test
    apply double ok _ supply (compiled ok supply (pos.trans ⟨[0,4],rfl⟩) l)
      (compiled ok supply (pos.trans ⟨[0,6],rfl⟩) h)
    exact pos.trans ⟨[0],rfl⟩
  · apply empty ok
    exact pos.trans ⟨[0,0],rfl⟩
  · apply blockWhen ok _ (compiled ok supply (pos.trans ⟨[0,0,1],rfl⟩) test)
    exact pos.trans ⟨[0,0],rfl⟩
  · simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with simpleKind|⟨rfl,kind⟩
    · apply leaf ok _ supply (.inl simpleKind)
      exact pos.trans ⟨[0],rfl⟩
    · exact While.jump kind
  · simp only [Bool.or_eq_true,beq_iff_eq] at test
    apply named ok _ test
    exact pos.trans ⟨[0,1],rfl⟩
  · simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    apply leaf ok _ supply test
    exact pos.trans ⟨[0],rfl⟩
  · apply firstWhen (compiled ok supply (pos.trans ⟨[0],rfl⟩) test)
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    apply moreWhen (compiled ok supply (pos.trans ⟨[0],rfl⟩) a)
      (compiled ok supply (pos.trans ⟨[1],rfl⟩) b)
  · apply statementWhen (compiled ok supply (pos.trans ⟨[0],rfl⟩) test)
  · apply declarationWhen ok _ supply
    exact pos.trans ⟨[0,0],rfl⟩
  · contradiction
termination_by sizeOf x
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem mem; simp at h
    simp
    omega


theorem ready {a : Article} {articles : List Article} {i : Nat}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,found⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,found⟩
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      have inner := compiled ok supply (pos.child (.head _)).position test
      exact ⟨⟨_,_,_,rfl⟩,(Bindings.Body.wrap (While.Code.closed inner) (by decide)).statement ok pos rfl⟩
    · contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed
