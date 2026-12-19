module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Shape

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}

open ExportAudit

theorem compiled {x : Node} {m : Mode} (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x) (test : shape m x = true) :
    Compiled r opts m x := by
  rw [shape.eq_def] at test
  split at test <;> subst_vars
  · have sub := (pos.child (.head _)).position
    apply assemble ok sub
    constructor
    · intro t e ns mem
      have pass := List.all_eq_true.mp test ⟨_,mem⟩ (List.mem_attach ..)
      exact compiled ok supply (sub.child mem).position (show shape m _ = true from pass)
    · intro t e ns mem
      have pass := List.all_eq_true.mp test ⟨_,mem⟩ (List.mem_attach ..)
      exact compiled ok supply (sub.child mem).position (show shape m _ = true from pass)
    · intro t e ns mem
      have pass := List.all_eq_true.mp test ⟨_,mem⟩ (List.mem_attach ..)
      exact compiled ok supply (sub.child mem).position (show shape m _ = true from pass)
  · apply handler ok supply pos
    intro t e ns mem
    have pass := List.all_eq_true.mp test ⟨_,mem⟩ (List.mem_attach ..)
    exact compiled ok supply (pos.child mem).position (show shape m _ = true from pass)
  · apply cleanup ok pos
    intro t e ns mem
    have pass := List.all_eq_true.mp test ⟨_,mem⟩ (List.mem_attach ..)
    exact compiled ok supply (pos.child mem).position (show shape m _ = true from pass)
  · exact empty_arm ok pos
  · exact block_arm ok pos (compiled ok supply (pos.trans ⟨[1],rfl⟩) test)
  · obtain ⟨layout,all⟩ := Bool.and_eq_true_iff.mp test
    have sub := ((pos.child (.head _)).position.child (.head _)).position
    apply switch ok supply sub _ layout
    intro y mem
    obtain ⟨tag,loc,small⟩ := member mem
    have pass := List.all_eq_true.mp all ⟨y,mem⟩ (List.mem_attach ..)
    have proof := compiled ok supply (sub.trans loc) (show shape (underSwitch m) y = true from pass)
    unfold Compiled at proof
    rw [tag] at proof
    exact proof
  · obtain ⟨valid,inside⟩ := Bool.and_eq_true_iff.mp test
    apply loopCode ok supply _ valid
    · intro t e ns mem
      have pass := List.all_eq_true.mp inside ⟨_,mem⟩ (List.mem_attach ..)
      have sub := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
      exact compiled ok supply (sub.child mem).position (show shape iteration _ = true from pass)
    · exact pos.trans ⟨[0,0,0],rfl⟩
  · obtain ⟨mark,inside⟩ := Bool.and_eq_true_iff.mp test
    apply label ok _ (eq_of_beq mark) (compiled ok supply (pos.trans ⟨[0,2,0],rfl⟩) inside)
    exact pos.trans ⟨[0,0],rfl⟩
  · apply single ok _ supply (compiled ok supply (pos.trans ⟨[0,4],rfl⟩) test)
    exact pos.trans ⟨[0],rfl⟩
  · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp test
    apply double ok _ supply (compiled ok supply (pos.trans ⟨[0,4],rfl⟩) l)
      (compiled ok supply (pos.trans ⟨[0,6],rfl⟩) h)
    exact pos.trans ⟨[0],rfl⟩
  · apply block ok _ (compiled ok supply (pos.trans ⟨[0,0,1],rfl⟩) test)
    exact pos.trans ⟨[0,0],rfl⟩
  · apply first (compiled ok supply (pos.trans ⟨[0],rfl⟩) test)
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    apply more (compiled ok supply (pos.trans ⟨[0],rfl⟩) a)
      (compiled ok supply (pos.trans ⟨[1],rfl⟩) b)
  · apply statement (compiled ok supply (pos.trans ⟨[0],rfl⟩) test)
  · exact atomic ok supply pos test
termination_by sizeOf x
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem mem; simp at h
    try simp at small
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
      exact ⟨⟨_,_,_,rfl⟩,(Bindings.Body.wrap (Code.closed inner) (by decide)).statement ok pos rfl⟩
    · contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
