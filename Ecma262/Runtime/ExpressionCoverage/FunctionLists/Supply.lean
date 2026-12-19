module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.List
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar ScriptSyntax LoopAudit FunctionBody
open StatementAudit (Matches)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x : Node} {ts us : Grammar.Stream} {ρ σ : Env}

def direct (x : Node) := Series.item x || StaticSeries.Resources.declaration x

private theorem simple (test : Series.item x = true) :
    (∃ ts ρ xs, x = .production .StatementListItem ts ρ xs) ∧
    ∀ run : IR.Stmt, Matches x [{code := run}] := by
  unfold Series.item at test
  split at test <;> try contradiction
  split at test <;> try contradiction
  all_goals exact ⟨⟨_,_,_,rfl⟩,fun _ => ⟨.same {},rfl,rfl,rfl⟩⟩

theorem supplied (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root) :
    Supplied ctx direct root := by
  intro x pos valid test
  rcases Bool.or_eq_true_iff.mp test with stmt|decl
  · obtain ⟨⟨_,_,_,rfl⟩,matchNames⟩ := simple stmt
    refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path tail
    obtain ⟨run,done⟩ := Series.item_compiled ⟨s.grammar pos,valid⟩ stmt
      (Expressions.of_smaller s.smaller pos) path tail
    exact ⟨_,done,matchNames run,rfl,rfl⟩
  · constructor
    · rcases Bool.or_eq_true_iff.mp decl with decl|decl
      · unfold StaticSeries.declaration at decl
        split at decl <;> first | contradiction | exact ⟨_,_,_,rfl⟩
      · unfold StaticSeries.Resources.resource at decl
        split at decl <;> first | contradiction | exact ⟨_,_,_,rfl⟩
    · intro path tail
      obtain ⟨_,done,matchNames,brk,cont⟩ :=
        StaticSeries.Resources.declaration_item s pos valid checked decl path tail
      exact ⟨_,done,matchNames,brk,cont⟩

theorem contains_old (test : Series.items x = true) : items direct x = true := by
  fun_induction Series.items x
  · rw [items,direct,test]; rfl
  · rename_i ih
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp test
    rw [items,ih prior,direct,last]; rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
