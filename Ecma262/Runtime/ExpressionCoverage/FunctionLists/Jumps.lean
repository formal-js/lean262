module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps.Labels

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open Iteration (after)
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {inside : Bool} {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

theorem child_valid {j : NT} (valid : Valid ctx (.production k ts ρ xs))
    (m : k ∈ [.StatementListItem,.Statement,.IfStatement,.BreakableStatement,.IterationStatement,.WhileStatement,.DoWhileStatement])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration.inside valid m mem

theorem expression (s : ParameterOperands.Supply ctx root)
    (loc : Below root (.production .Expression us σ ys))
    (valid : Valid ctx (.production .Expression us σ ys)) (path : List Nat) (tail : Bool) :
    ∃ e, compile ctx.realm ctx.opts (.production .Expression us σ ys) path ctx.cfg tail = .ok (.expr e) := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.expression s loc valid path tail


theorem wrap
    (done : compile r opts x (0::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .Statement ts ρ [x]) path cfg tail = .ok (.body yes) := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration.wrap done

theorem loop
    (done : compile r opts x (0::0::0::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .Statement ts ρ [.production .BreakableStatement br φ
        [.production .IterationStatement it κ [x]]]) path cfg tail = .ok (.body yes) := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration.loop done


/-- Only the nearest enclosing loop may discharge the two open control
flags. Outside an iteration, both flags must already be false. -/
structure Flags (inside : Bool) (p : ScriptBody) : Prop where
  lex : p.lexical = []
  vars : p.variables = []
  noBreak : inside = false → p.freeBreak = false
  noContinue : inside = false → p.freeContinue = false
  noResource : p.usingDecl = false
  noScope : p.blockScope = none

theorem Flags.closed (p : Flags inside yes) (off : inside = false) : Iteration.Closed yes :=
  ⟨p.lex,p.vars,p.noBreak off,p.noContinue off,p.noResource,p.noScope⟩

theorem Flags.single (p : Flags inside yes) (run : IR.Stmt) : Flags inside (yes.nested run) :=
  ⟨rfl,p.vars,p.noBreak,p.noContinue,rfl,rfl⟩

theorem Flags.double (p : Flags inside yes) (q : Flags inside no) (run : IR.Stmt) :
    Flags inside ((ScriptBody.list [yes,no]).nested run) := by
  constructor
  · rfl
  · simp [ScriptBody.nested,ScriptBody.list,p.vars,q.vars]
  · intro off
    simp [ScriptBody.nested,ScriptBody.list,p.noBreak off,q.noBreak off]
  · intro off
    simp [ScriptBody.nested,ScriptBody.list,p.noContinue off,q.noContinue off]
  · rfl
  · rfl

theorem Flags.loop (p : Flags true yes) (run : IR.Labelled) :
    Flags inside (loopBody run yes.variables) :=
  ⟨rfl,p.vars,fun _ => rfl,fun _ => rfl,rfl,rfl⟩

theorem stop_code :
    compile r opts (.production .Statement vs τ
      [.production .BreakStatement ts ρ [.terminal kw,.terminal semi]]) path cfg tail =
      .ok (.body {code := .break none,freeBreak := true}) := by
  cases tail <;> rfl

theorem skip_code :
    compile r opts (.production .Statement vs τ
      [.production .ContinueStatement ts ρ [.terminal kw,.terminal semi]]) path cfg tail =
      .ok (.body {code := .continue none,freeContinue := true}) := by
  cases tail <;> rfl

theorem Arm.compiled (p : Arm inside x) (s : ParameterOperands.Supply ctx root)
    (loc : Within root x) (valid : Valid ctx x) (path : List Nat) (tail : Bool) :
    ∃ body : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body body) ∧ Flags inside body := by
  induction p generalizing path with
  | past before =>
    obtain ⟨_,done⟩ := before.compiled s loc valid path tail
    exact ⟨_,done,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  | stop => exact ⟨_,stop_code,rfl,rfl,by simp,by simp,rfl,rfl⟩
  | skip => exact ⟨_,skip_code,rfl,rfl,by simp,by simp,rfl,rfl⟩
  | single yes ih =>
    have here := (loc.child (.head _)).position
    have seen := child_valid valid (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    exact ⟨_,wrap (Iteration.single yes.notLabelled test left),lc.single _⟩
  | double yes no ih jh =>
    have here := (loc.child (.head _)).position
    have seen := child_valid valid (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::path)
    obtain ⟨_,right,rc⟩ := jh
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (6::0::path)
    exact ⟨_,wrap (Iteration.double yes.notLabelled no.notLabelled test left right),lc.double rc _⟩
  | pre inner ih =>
    have here := (((loc.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := child_valid (child_valid (child_valid valid (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::0::0::path)
    exact ⟨_,loop (Iteration.pre inner.notLabelled test code),good.loop _⟩
  | post inner ih =>
    have here := (((loc.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := child_valid (child_valid (child_valid valid (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := expression s (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.head _))).position
      (child_valid seen (by decide) (.tail _ (.head _))) (1::0::0::0::path)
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
      (child_valid valid (by decide) (.head _)) (0::path) tail
    refine ⟨body,?_,⟨_,form.empty,?_,?_⟩,good.noBreak rfl,good.noContinue rfl⟩
    · cases tail <;> exact pass .item done
    · simp [StatementAudit.lexical,good.lex]; rfl
    · simp [StatementAudit.variables,good.vars]; rfl
  · contradiction

def family : Family := ⟨item,supplied,item_closed⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
