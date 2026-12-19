module

public import Ecma262.Runtime.Recording
public import Ecma262.Memory.Agents
public import Ecma262.Memory.Waiters.Extension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence
open Memory.Waiters
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A step of one actual agent. The input cluster includes any intervening
actions by other agents. Only the surrounding agent's step is recorded.
The index is the number of memory events before the step. -/
structure Entry where
  index : Nat
  type : Type
  operation : Op type
  answer : type
  before : State
  after : State
  emit : Bool

def observe : Recording.Emitter Entry
  | α, h, .waiter op, f, .ok answer, some before =>
    [⟨h.memoryEvents.length,α,op,answer,before,f.waiters,h.memoryEvents.length < f.memoryEvents.length⟩]
  | _, _, _, _, _, _ => []

theorem waiter {δ : Dispatch} {h : Heap} {α} {op : Op α} {before after : State} {out flag}
    (others : Access δ.host.isolatedWaiters δ.host.agentSignifier op h.waiters before)
    (step : Step δ.host.agentSignifier h.memoryEvents.length δ.host.agentCanSuspend
      before op after out flag) :
    Recording.Executes @observe δ h (.waiter op) {h with waiters := after, memoryEvents :=
      if flag then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents} (.ok out)
      [⟨h.memoryEvents.length,α,op,out,before,after,flag⟩] := by
  have run := Recording.Executes.waiter (emit := @observe) others step
  cases flag <;> simpa only [observe,Bool.false_eq_true,ite_false,ite_true,List.length_append,
    List.length_singleton,Nat.lt_succ_self,Nat.lt_irrefl,decide_true,decide_false] using run

/-- The selected local action is a real invocation on the agent, with
precisely the stated answer and pre/post state. -/
def Invoked (δ : Dispatch) (e : Entry) : Prop :=
  ∃ h : Heap, e.index = h.memoryEvents.length ∧
    Access δ.host.isolatedWaiters δ.host.agentSignifier e.operation h.waiters e.before ∧
    Step δ.host.agentSignifier e.index δ.host.agentCanSuspend e.before e.operation
      e.after e.answer e.emit

theorem Invoked.command {δ : Dispatch} {e : Entry} (invoked : Invoked δ e) :
    ∃ h f, Executes δ h (.waiter e.operation) f (.ok e.answer) ∧
      e.index = h.memoryEvents.length ∧ f.waiters = e.after ∧
      f.memoryEvents = (if e.emit then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents) := by
  obtain ⟨h,idx,others,step⟩ := invoked
  rw [idx] at step
  exact ⟨h,_,.waiter others step,idx,rfl,rfl⟩

private def All (δ : Dispatch) (xs : List Entry) := ∀ e ∈ xs, Invoked δ e

private theorem append {δ : Dispatch} {xs ys : List Entry}
    (left : ∀ e ∈ xs, Invoked δ e) (right : ∀ e ∈ ys, Invoked δ e) :
    ∀ e ∈ xs ++ ys, Invoked δ e := by
  intro e mem
  exact (List.mem_append.mp mem).elim (left e) (right e)

theorem invoked {δ : Dispatch} {α} {p : Program α} {h f out log}
    (run : Recording.Runs @observe δ h p f out log) :
    ∀ e ∈ log, Invoked δ e := by
  change All δ log
  induction run using Recording.Runs.rec
    (motive_2 := fun {_ _} _ _ _ _ _ log _ => All δ log)
    (motive_3 := fun {_} _ _ _ _ _ log _ => All δ log)
    (motive_4 := fun _ _ _ _ _ log _ => All δ log)
    (motive_5 := fun {_} _ _ _ _ log _ => All δ log)
  case saveGenerator => assumption
  case step => exact append (by assumption) (by assumption)
  case saveGenerator => intro ih; exact ih
  case step => intro ih; exact append (by assumption) ih
  all_goals try assumption
  all_goals try exact append (by assumption) (by assumption)
  all_goals try exact (show All δ [] from fun _ mem => by cases mem)
  case leaf => simp [All,observe]
  case waiter flag origin others step =>
    intro e mem
    cases flag <;>
      simp only [observe,Bool.false_eq_true,ite_false,ite_true,List.length_append,
        List.length_singleton,Nat.lt_succ_self,Nat.lt_irrefl,decide_true,decide_false,
        List.mem_singleton] at mem <;>
      subst e <;> exact ⟨origin,rfl,others,step⟩

end Ecma262.Runtime.WaitCorrespondence
