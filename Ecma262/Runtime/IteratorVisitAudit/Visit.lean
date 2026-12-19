module

public import Ecma262.Runtime.IteratorVisitAudit.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ArgumentAudit (stepValue run_take)
open IteratorFn (Visit)
open ObjectGrouping (run_guard)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def visitPlan (r : Realm) (mode : Visit) : Plan Unit Number where
  pack _ k := k
  args _ v k := [v,.number k]
  exhaust _ := match mode with
    | .every => .boolean true
    | .some => .boolean false
    | .find | .forEach => .undefined
  decide _ v ans :=
    match mode with
    | .every => if ans.toBoolean r.options.web then .inl () else .inr (.boolean false)
    | .some => if ans.toBoolean r.options.web then .inr (.boolean true) else .inl ()
    | .find => if ans.toBoolean r.options.web then .inr v else .inl ()
    | .forEach => .inl ()

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {mode : Visit}
  {recv cb : Value} {h f : Heap} {n : Nat} {v : Value}

private def visitTurn (r : Realm) (mode : Visit) (it : IteratorRecord) (cb : Value)
    (index : Number) : Program (Number ⊕ Value) := do
  let some v ← it.takeValue r | return .inr mode.exhausted
  let ans ← it.onAbrupt r (call cb .undefined [v,.number index])
  if let some x := mode.stop v (ans.toBoolean r.options.web) then
    return .inr (← it.close r (.ok x))
  return .inl (index.add .one)

private theorem run_visitTurn (a : Unit) (n : Nat) :
    run δ (visitTurn r mode it cb ((visitPlan r mode).pack a (counter n))) =
      (visitPlan r mode).round δ r it cb a n := by
  simp only [visitTurn,visitPlan,Plan.round,Bind.bind,pure,run_bind,run_take]
  apply congrArg (followed _)
  funext result
  cases result with
  | none => cases mode <;> exact run_done _
  | some v =>
    simp only [run_bind,run_guard,run_call]
    apply congrArg (followed _)
    funext ans
    cases mode <;> cases b : ans.toBoolean r.options.web <;>
      simp only [Visit.stop,run_bind,run_close,run_done,counter_succ,ite_true,
        Bool.false_eq_true,ite_false]

def visit (δ : Dispatch) (r : Realm) (mode : Visit) (recv cb : Value) : Effect Value :=
  followed (start δ r recv cb) fun it => (visitPlan r mode).walk δ r it cb () 0

theorem run_visit :
    run δ (IteratorFn.visit r mode recv cb) = visit δ r mode recv cb := by
  change run δ (Program.bind (IteratorFn.withCallback r recv cb) fun it =>
    Program.repeatFrom .zero (visitTurn r mode it cb)) = _
  rw [run_bind,run_start,visit]
  apply congrArg (followed _)
  funext record
  rw [← Plan.run_walk (run_visitTurn (mode := mode)),counter_zero]
  rfl

/-- Normal short-circuit results are the selected input (find) or the
corresponding Boolean. An invalid cleanup prevents any such result. -/
theorem visit_ok :
    visit δ r mode recv cb h f (.ok v) ↔
      ∃ ready it mid log, start δ r recv cb h ready (.ok it) ∧
        (visitPlan r mode).Prefix δ r it cb () 0 ready mid log () ∧
        (visitPlan r mode).normal δ r it cb () log.length mid f v := by
  rw [visit,followed_ok]
  constructor
  · rintro ⟨_,_,before,_,log,_,history,last⟩
    rw [Nat.zero_add] at last
    exact ⟨_,_,_,_,before,history,last⟩
  · rintro ⟨_,_,_,_,before,history,last⟩
    exact ⟨_,_,before,_,_,_,history,by rw [Nat.zero_add]; exact last⟩

theorem visit_error :
    visit δ r mode recv cb h f (.error e) ↔
      start δ r recv cb h f (.error e) ∨
      ∃ ready it mid log, start δ r recv cb h ready (.ok it) ∧
        (visitPlan r mode).Prefix δ r it cb () 0 ready mid log () ∧
        (visitPlan r mode).failed δ r it cb () log.length mid f e := by
  rw [visit,followed_error]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_,before,_,log,_,history,last⟩
    rw [Nat.zero_add] at last
    exact ⟨_,_,_,_,before,history,last⟩
  · rintro ⟨_,_,_,_,before,history,last⟩
    exact ⟨_,_,before,_,_,_,history,by rw [Nat.zero_add]; exact last⟩

end Ecma262.Runtime.IteratorVisitAudit
