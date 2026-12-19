module

public import Ecma262.Memory.Waiters.Choose.Step

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Waiters

def Choose.fixed : Op α → Prop
  | .dequeue => False
  | _ => True

set_option maxHeartbeats 1000000 in
private theorem outputs {op : Op α} {op' : Op β}
    (one : Step a i canBlock s op next out emit)
    (two : Step a i canBlock s op' next' out' emit') (fixed : Choose.fixed op)
    (same : (⟨α,op⟩ : Sigma Op) = ⟨β,op'⟩) :
    next = next' ∧ HEq out out' ∧ emit = emit' := by
  have tag := congrArg (fun p : Sigma Op => p.2.ctorIdx) same
  cases one <;> cases two <;> simp [Op.ctorIdx] at tag
  all_goals
    have eq := eq_of_heq (Sigma.mk.inj same).2
    cases eq
    try exact ⟨rfl,HEq.rfl,rfl⟩
  all_goals simp_all [Choose.fixed]

/-- The operation fixes its successor, returned value and synchronization
bit except for dequeue, where several pending jobs can be chosen. -/
theorem Step.unique {op : Op α} (one : Step a i canBlock s op next out emit)
    (two : Step a i canBlock s op next' out' emit') (fixed : Choose.fixed op) :
    next = next' ∧ out = out' ∧ emit = emit' := by
  obtain ⟨state,value,event⟩ := outputs one two fixed rfl
  exact ⟨state,eq_of_heq value,event⟩

end Ecma262.Memory.Waiters
