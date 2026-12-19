module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

theorem inside {j : NT} (valid : Valid ctx (.production k ts ρ xs))
    (m : k ∈ [.StatementListItem,.Statement,.IfStatement,.BreakableStatement,.IterationStatement,.WhileStatement,.DoWhileStatement])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine valid.child mem ?_
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl


theorem wrap
    (done : compile r opts x (0::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .Statement ts ρ [x]) path cfg tail = .ok (.body yes) :=
  (StatementAudit.compile_wrapper (by decide) x ts ρ r opts path cfg tail).trans done

theorem loop
    (done : compile r opts x (0::0::0::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .Statement ts ρ [.production .BreakableStatement br φ
        [.production .IterationStatement it κ [x]]]) path cfg tail = .ok (.body yes) := by
  apply wrap
  rw [StatementAudit.compile_wrapper (by decide),StatementAudit.compile_wrapper (by decide)]
  exact done

/-- A loop has an additional labelled entry point, so it cannot be
identified with a record containing just its statement action. -/
structure Closed (p : ScriptBody) : Prop where
  lex : p.lexical = []
  vars : p.variables = []
  noBreak : p.freeBreak = false
  noContinue : p.freeContinue = false
  noResource : p.usingDecl = false
  noScope : p.blockScope = none

theorem Closed.single (p : Closed yes) (run : IR.Stmt) : Closed (yes.nested run) :=
  ⟨rfl,p.vars,p.noBreak,p.noContinue,rfl,rfl⟩

theorem Closed.double (p : Closed yes) (q : Closed no) (run : IR.Stmt) :
    Closed ((ScriptBody.list [yes,no]).nested run) := by
  constructor <;> simp [ScriptBody.nested,ScriptBody.list,p.vars,q.vars,p.noBreak,p.noContinue,
    q.noBreak,q.noContinue]

theorem Closed.loop (p : Closed yes) (run : IR.Labelled) : Closed (loopBody run yes.variables) :=
  ⟨rfl,p.vars,rfl,rfl,rfl,rfl⟩

theorem Arm.compiled (p : Arm x) (s : ParameterOperands.Supply ctx root)
    (loc : Within root x) (valid : Valid ctx x) (path : List Nat) (tail : Bool) :
    ∃ body : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body body) ∧ Closed body := by
  induction p generalizing path with
  | past before =>
    obtain ⟨_,done⟩ := before.compiled s loc valid path tail
    exact ⟨_,done,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | single yes ih =>
    have here := (loc.child (.head _)).position
    have seen := inside valid (by decide) (.head _)
    obtain ⟨_,test⟩ := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.expression s (here.child (.tail _ (.tail _ (.head _))))
      (inside seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    exact ⟨_,wrap (Iteration.single yes.notLabelled test left),lc.single _⟩
  | double yes no ih jh =>
    have here := (loc.child (.head _)).position
    have seen := inside valid (by decide) (.head _)
    obtain ⟨_,test⟩ := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.expression s (here.child (.tail _ (.tail _ (.head _))))
      (inside seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    obtain ⟨_,right,rc⟩ := jh
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (6::0::path)
    exact ⟨_,wrap (Iteration.double yes.notLabelled no.notLabelled test left right),lc.double rc _⟩
  | pre inner ih =>
    have here := (((loc.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := inside (inside (inside valid (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.expression s (here.child (.tail _ (.tail _ (.head _))))
      (inside seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::0::0::path)
    exact ⟨_,loop (Iteration.pre inner.notLabelled test code),good.loop _⟩
  | post inner ih =>
    have here := (((loc.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := inside (inside (inside valid (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.expression s (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (inside seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.head _))).position
      (inside seen (by decide) (.tail _ (.head _))) (1::0::0::0::path)
    exact ⟨_,loop (Iteration.post inner.notLabelled test code),good.loop _⟩

theorem supplied (s : ParameterOperands.Supply ctx root) (_ : StaticSeries.Checked root) :
    Supplied ctx item root := by
  intro x pos valid test
  unfold item at test
  split at test
  · refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path tail
    have form := arm_of_test test
    obtain ⟨body,done,good⟩ := form.compiled s (pos.child (.head _)).position
      (inside valid (by decide) (.head _)) (0::path) tail
    refine ⟨body,?_,⟨_,form.empty,?_,?_⟩,good.noBreak,good.noContinue⟩
    · cases tail <;> exact pass .item done
    · simp [StatementAudit.lexical,good.lex]; rfl
    · simp [StatementAudit.variables,good.vars]; rfl
  · contradiction

def previous : Family := ⟨Conditions.direct,Conditions.supplied,Conditions.item_closed⟩

def family : Family := previous.union ⟨item,supplied,item_closed⟩

theorem includes (x : Node) (yes : Conditions.direct x = true) : family.accepts x = true :=
  Bool.or_eq_true_iff.mpr (.inl yes)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
