module

public import Ecma262.Runtime.ModuleCoverage.While.Shape

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.While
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

theorem compiled (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x) (test : shape close x = true) :
    Compiled r opts close x := by
  induction close, x using shape.induct with
  | case1 =>
    rename_i ih
    rw [shape] at test
    apply pre ok _ supply (ih (pos.trans ⟨[0,0,0,4],rfl⟩) test)
    exact pos.trans ⟨[0,0,0],rfl⟩
  | case2 =>
    rename_i ih
    rw [shape] at test
    apply post ok _ supply (ih (pos.trans ⟨[0,0,0,1],rfl⟩) test)
    exact pos.trans ⟨[0,0,0],rfl⟩
  | case3 =>
    rename_i ih
    rw [shape] at test
    obtain ⟨mark,inside⟩ := Bool.and_eq_true_iff.mp test
    apply label ok _ (eq_of_beq mark) (ih (pos.trans ⟨[0,2,0],rfl⟩) inside)
    exact pos.trans ⟨[0,0],rfl⟩
  | case4 =>
    rename_i ih
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    obtain ⟨rfl,inside⟩ := test
    apply single ok _ supply (ih (pos.trans ⟨[0,4],rfl⟩) inside)
    exact pos.trans ⟨[0],rfl⟩
  | case5 =>
    rename_i left right
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    obtain ⟨⟨rfl,l⟩,h⟩ := test
    apply double ok _ supply (left (pos.trans ⟨[0,4],rfl⟩) l) (right (pos.trans ⟨[0,6],rfl⟩) h)
    exact pos.trans ⟨[0],rfl⟩
  | case6 =>
    rw [shape,Bool.not_eq_true'] at test
    cases test
    apply empty_block ok
    exact pos.trans ⟨[0,0],rfl⟩
  | case7 =>
    rename_i ih
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    obtain ⟨rfl,list⟩ := test
    apply block ok _ (ih (pos.trans ⟨[0,0,1],rfl⟩) list)
    exact pos.trans ⟨[0,0],rfl⟩
  | case8 =>
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with ⟨rfl,(simpleKind|br)|ct⟩
    · apply simple ok _ supply simpleKind
      exact pos.trans ⟨[0],rfl⟩
    · exact jump (.inl br)
    · exact jump (.inr ct)
  | case9 =>
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at test
    obtain ⟨rfl,kind⟩ := test
    apply named_jump ok _ kind
    exact pos.trans ⟨[0,1],rfl⟩
  | case10 =>
    rw [shape] at test
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with ⟨rfl,kind|rfl⟩
    · apply simple ok _ supply kind
      exact pos.trans ⟨[0],rfl⟩
    · apply varStmt ok _ supply
      exact pos.trans ⟨[0],rfl⟩
    all_goals assumption
  | case11 =>
    rename_i ih
    rw [shape] at test
    apply first (ih (pos.trans ⟨[0],rfl⟩) (Bool.and_eq_true_iff.mp test).2)
  | case12 =>
    rename_i left right
    rw [shape] at test
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    apply more (left (pos.trans ⟨[0],rfl⟩) (Bool.and_eq_true_iff.mp a).2)
      (right (pos.trans ⟨[1],rfl⟩) b)
  | case13 =>
    rename_i ih
    rw [shape] at test
    apply statement_item (ih (pos.trans ⟨[0],rfl⟩) (Bool.and_eq_true_iff.mp test).2)
  | case14 =>
    apply declaration_item ok _ supply
    exact pos.trans ⟨[0,0],rfl⟩
  | case15 =>
    rw [shape] at test
    all_goals first | contradiction | assumption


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

end Ecma262.Runtime.ModuleCoverage.While
