import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
import Ecma262.Runtime.SourceTest

namespace Checks.FunctionIteration
open Ecma262 Grammar Runtime SourceCode ExpressionCoverage FunctionLists

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Require a function body that needs the new loop rule. A source
accepted solely through the preceding statement-list test does not count. -/
def extension : Node → Bool := Node.fold fun node below =>
  (node.symbol.any FunctionBody.kinds.contains && body Iteration.family.accepts node && !body Conditions.direct node) ||
    below.any id

theorem locate {n : Node} (yes : extension n = true) :
    ∃ x k, Within n x ∧ x.symbol = some k ∧ k ∈ FunctionBody.kinds ∧
      body Iteration.family.accepts x = true ∧ body Conditions.direct x = false := by
  have atNode : (n.symbol.any FunctionBody.kinds.contains && body Iteration.family.accepts n &&
      !body Conditions.direct n || n.children.any extension) = true := by
    unfold extension at *
    cases n <;> rw [Node.fold] at yes <;>
      simp only [Supplemental.fold_children,List.any_map,Function.comp_def,id_eq,Node.children] at yes ⊢ <;> exact yes
  rcases Bool.or_eq_true_iff.mp atNode with here|more
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at here
    obtain ⟨⟨tag,test⟩,old⟩ := here
    cases h : n.symbol with
    | none => rw [h] at tag; contradiction
    | some k =>
      rw [h] at tag
      exact ⟨n,k,.self _,h,by simpa using tag,test,old⟩
  · obtain ⟨y,mem,p⟩ := List.any_eq_true.mp more
    obtain ⟨x,k,loc,h⟩ := locate p
    exact ⟨x,k,(child mem).position.trans loc,h⟩
termination_by sizeOf n
decreasing_by exact (child mem).smaller

theorem witness {entry : Entry} {features : Features} {src : Source} {budget : Nat}
    (yes : SourceTest.checkTree entry extension features src budget = some true) :
    ∃ n x k, Accepted entry features src n ∧ Within n x ∧ x.symbol = some k ∧
      (∀ cfg, validLabelsFor cfg x = true) ∧
      ∀ (ctx : Context), ParameterOperands.Supply ctx x → Input ctx k x →
        ∀ path tail, Complete ctx x path tail := by
  obtain ⟨n,ok,pass⟩ := SourceTest.check_some.mp yes
  obtain ⟨x,k,pos,tag,kind,test,_⟩ := locate pass
  refine ⟨n,x,k,ok,pos,tag,Family.labels (a := Iteration.family) test,?_⟩
  intro ctx s p
  exact compile_body (Iteration.family.compile s (StaticSeries.lexical_checked (Ecma262.Runtime.CheckedTree.of_accepted ok) pos)) (.self _) p kind test

def read (entry : Entry) (src : String) :=
  SourceTest.checkTree entry extension {} (src.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩)

#guard read .script "function f(){while(x)return x;}" == some true
#guard read .script "function f(){do if(x)return;else throw y;while(z);}" == some true
#guard read .script "function f(){if(a)while(b)do x();while(c);else;}" == some true
#guard read .script "function f(){'use strict';while(a)if(b)return g();}" == some true
#guard read .module "async function* f(){await using x=g();do yield x;while(y);}" == some true
#guard read .script "function f(){do;while(x)}" == some true
#guard read .script "function f(){while(x)break missing;}" == none
#guard read .script "function f(){if(x)return y;}" == some false
#guard read .script "function f(){while(x)break;}" == some false

end Checks.FunctionIteration
