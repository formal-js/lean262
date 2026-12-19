module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep : Grammar.Stream}
    {ρ σ τ α β : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : IR.Stmt} {test : Syntax.Expr}

private theorem inside {j : NT} (valid : Valid ctx (.production k ts ρ xs))
    (m : k ∈ [.StatementListItem,.Statement,.IfStatement,.ExpressionStatement,.ReturnStatement,.ThrowStatement])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine valid.child mem ?_
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl

theorem expression (s : ParameterOperands.Supply ctx root)
    (loc : Below root (.production .Expression us σ ys))
    (valid : Valid ctx (.production .Expression us σ ys)) (path : List Nat) (tail : Bool) :
    ∃ e, compile ctx.realm ctx.opts (.production .Expression us σ ys) path ctx.cfg tail = .ok (.expr e) :=
  ((s.smaller _ loc).typed (by decide) (by decide) ⟨s.grammar loc.position,valid⟩).expression path tail

private theorem action (a : StatementAudit.Action r opts cfg path k xs run) :
    compile r opts (.production k ts ρ xs) path cfg tail = .ok (.body {code := run}) := by
  have h := a.compiled (ts := ts) (ρ := ρ)
  cases a <;> cases tail <;> exact h

private theorem wrap
    (done : compile r opts x (0::path) cfg tail = .ok (.body {code := yes})) :
    compile r opts (.production .Statement ts ρ [x]) path cfg tail = .ok (.body {code := yes}) := by
  cases tail <;> exact pass .stmt done

/-- Compiles under any incoming tail flag, including when disposal of a
resource acquired by a preceding statement has suppressed tail position. -/
theorem Arm.compiled (p : Arm x) (s : ParameterOperands.Supply ctx root)
    (loc : Within root x) (valid : Valid ctx x) (path : List Nat) (tail : Bool) :
    ∃ run : IR.Stmt, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body {code := run}) := by
  induction p generalizing path with
  | simple ok =>
    have here := (loc.child (.head _)).position
    have seen := inside valid (by decide) (.head _)
    simp only [leaf,Series.item] at ok
    split at ok
    · exact ⟨_,wrap (action .empty)⟩
    · exact ⟨_,wrap (action .debugger)⟩
    · exact ⟨_,wrap bare_statement⟩
    · obtain ⟨_,done⟩ := expression s (here.child (.head _))
        (inside seen (by decide) (.head _)) (0::0::path) false
      exact ⟨_,wrap (action (.expr done))⟩
    · obtain ⟨_,done⟩ := expression s (here.child (.tail _ (.head _)))
        (inside seen (by decide) (.tail _ (.head _))) (1::0::path) false
      exact ⟨_,wrap (action (.thrown done))⟩
    · obtain ⟨_,done⟩ := expression s (here.child (.tail _ (.head _)))
        (inside seen (by decide) (.tail _ (.head _))) (1::0::path) tail
      exact ⟨_,wrap (value_statement done)⟩
    · contradiction
  | single yes ih =>
    have here := (loc.child (.head _)).position
    have seen := inside valid (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.head _))))
      (inside seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    exact ⟨_,wrap (Conditions.single yes.notLabelled test left)⟩
  | double yes no ih jh =>
    have here := (loc.child (.head _)).position
    have seen := inside valid (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.head _))))
      (inside seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    obtain ⟨_,right⟩ := jh
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (6::0::path)
    exact ⟨_,wrap (Conditions.double yes.notLabelled no.notLabelled test left right)⟩

theorem supplied (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root) :
    Supplied ctx direct root := by
  intro x pos valid test
  rcases Bool.or_eq_true_iff.mp test with old|cond
  · exact FunctionLists.supplied s checked x pos valid old
  · unfold conditional at cond
    split at cond
    · refine ⟨⟨_,_,_,rfl⟩,?_⟩
      intro path tail
      have form := arm_of_test cond
      obtain ⟨run,done⟩ := form.compiled s (pos.child (.head _)).position
        (inside valid (by decide) (.head _)) (0::path) tail
      refine ⟨{code := run},?_,⟨_,form.empty,rfl,rfl⟩,rfl,rfl⟩
      cases tail <;> exact pass .item done
    · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
