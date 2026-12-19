module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Input

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source} {path : List Nat}
    {xs : List Article} {a : Article} {i : Nat}

def listPath (count i : Nat) : List Nat :=
  List.replicate (count - (i+1)) 0 ++ [if i = 0 then 0 else 1]

/-- Module and ModuleBody, the left-associated ModuleItemList, then the
sole child of the indexed ModuleItem. -/
def itemPath (count i : Nat) : List Nat := [0,0] ++ listPath count i ++ [0]

private theorem positive (list : Articles n xs) : 0 < xs.length := by
  cases list <;> simp

private theorem at_list (list : Articles n xs) (member : xs[i]? = some a) :
    ∃ item, Item item a ∧ occurrence n (listPath xs.length i) = some item := by
  induction list with
  | first item =>
    cases i with
    | zero => cases member; exact ⟨_,item,rfl⟩
    | succ => contradiction
  | @more prev earlier last current _ _ prior item ih =>
    rw [List.getElem?_append] at member
    simp only [List.length_append,List.length_singleton]
    split at member
    · rename_i lt
      obtain ⟨part,shape,pos⟩ := ih member
      have down : listPath (earlier.length + 1) i = 0 :: listPath earlier.length i := by
        unfold listPath
        rw [show earlier.length + 1 - (i+1) = earlier.length - (i+1) + 1 by omega,
          List.replicate_succ,List.cons_append]
      rw [down]
      exact ⟨part,shape,pos⟩
    · rename_i ge
      have eq : i = earlier.length := by
        have bound := (List.getElem?_eq_some_iff.mp member).choose
        simp only [List.length_singleton] at bound
        omega
      subst i
      rw [Nat.sub_self] at member
      cases member
      have nonzero := Nat.ne_of_gt (positive prior)
      simp only [listPath,Nat.sub_self,List.replicate_zero,List.nil_append,nonzero,ite_false]
      exact ⟨_,item,rfl⟩

theorem at_item (doc : Document n xs) (member : (a,i) ∈ xs.zipIdx) :
    (∃ part, Item part a) ∧ occurrence n (itemPath xs.length i) = some a.node := by
  have index : xs[i]? = some a := List.mem_zipIdx_iff_getElem?.mp member
  cases doc with
  | empty => simp at index
  | body list =>
    obtain ⟨part,item,found⟩ := at_list list index
    refine ⟨⟨_,item⟩,?_⟩
    unfold itemPath
    apply occurrence_append (x := part)
    · exact found
    · cases item <;> rfl

theorem at_default (doc : Document n xs)
    (member : (Article.exported x (.defaultExpression y),i) ∈ xs.zipIdx) :
    Declaration x (.defaultExpression y) ∧
      occurrence n (itemPath xs.length i ++ [2]) = some y := by
  obtain ⟨⟨_,item⟩,loc⟩ := at_item doc member
  cases item with
  | exported decl =>
    refine ⟨decl,occurrence_append loc ?_⟩
    cases decl
    rfl

/-- The static input, metadata, item compilation and synthetic default
binding all refer to the very same expression occurrence. -/
theorem default_item (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) (member : (Article.exported x (.defaultExpression y),i) ∈ xs.zipIdx)
    (supported : core y = true) :
    Input (context r opts) .AssignmentExpression y ∧
    ∃ e, translateBody r (ModuleBody.cfg r) opts y [i] = .ok (.expr e) ∧
      Metadata (context r opts) y e ∧
      ModuleBody.item r i x opts = .ok (expressionBody e) ∧
      blockDecls (expressionBody e) = [.lexical [syntheticDefault] false] ∧
      moduleSyntax x = .ok (defaultSyntax syntheticDefault) := by
  obtain ⟨decl,found⟩ := at_default doc member
  have expr := decl
  cases decl
  have code := typed ok found supported (by decide) (by decide)
  obtain ⟨e,done,metaInfo⟩ := translated ok found code [i]
  exact ⟨input ok found,e,done,metaInfo,expression_compile expr done⟩

end Ecma262.Runtime.ModuleCoverage.Expressions
