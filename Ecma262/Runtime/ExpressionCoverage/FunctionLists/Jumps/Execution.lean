module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
public import Ecma262.Runtime.LoopAudit.Iteration

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
open LoopAudit ReferenceRecords

variable {δ : Dispatch} {r : Realm} {guard : Evaluation} {labels : List JSString}
  {next : Step} {prior : Value} {h final : Heap} {out : Outcome Completion}

theorem break_step :
    bodyStep δ (breakStatement none) labels next prior =
      success (.inr (.breakLoop (some prior) none)) := by
  simp only [bodyStep,breakStatement,pure,run_done,followed_success]
  rfl

theorem continue_step :
    bodyStep δ (continueStatement none) labels next prior = next prior := by
  simp only [bodyStep,continueStatement,pure,run_done,followed_success]
  rfl

/-- A break skips the do-while guard even when its evaluation would
have thrown. The breakable statement consumes the unlabelled target. -/
theorem do_break :
    run δ (breakable (fun ls => doWhileLoop r (breakStatement none) guard ls) labels) =
      success (.normal (some .undefined)) := by
  have stop : run δ (doWhileLoop r (breakStatement none) guard labels) =
      success (.breakLoop (some .undefined) none) := by
    funext h final out
    apply propext
    rw [run_doWhile,Iterations.unroll]
    simp only [doStep,break_step,success]
    grind
  simp only [breakable,Bind.bind,pure,run_bind,stop,followed_success,run_done]
  rfl

/-- With an unconditional continue body, both loop forms evaluate the
guard in exactly the same sequence of heaps. This is equality of run
relations, without imposing a bound on the number of tests. -/
theorem do_continue :
    run δ (doWhileLoop r (continueStatement none) guard labels) =
      run δ (whileLoop r guard (continueStatement none) labels) := by
  rw [run_doWhile,run_while]
  have step : bodyStep δ (continueStatement none) labels = id := by
    funext k v
    exact continue_step
  simp only [doStep,whileStep,step,id]

/-- UpdateEmpty at the if is observable in the value propagated by
continue or break. Evaluating the test can still complete abruptly. -/
theorem conditional_step :
    bodyStep δ (ifStatement r guard (breakStatement none) (continueStatement none))
        labels next prior =
      followed (evaluateValue δ r guard) (fun v =>
        if v.toBoolean r.options.web then success (.inr (.breakLoop (some .undefined) none))
        else next .undefined) := by
  simp only [bodyStep,ifStatement,Bind.bind,pure,run_bind,run_eval,ArgumentAudit.followed_assoc]
  congr 1
  funext v
  split <;> simp only [breakStatement,continueStatement,pure,run_done,followed_success] <;> rfl


end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
