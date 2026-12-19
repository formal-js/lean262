module

public import Ecma262.Runtime.History

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory Memory.Waiters

/-- The projection of a single agent's derivation onto its shared-memory
log and its waiter cluster. Protocol steps need not emit an event. -/
inductive Trace (a : Agent) (block : Bool) : List MemoryEntry → State → Prop
  | start : Trace a block [] {}
  | event (prev : Trace a block log s) (m : MemoryEntry) (plain : m.event ≠ .synchronize) :
      Trace a block (log ++ [m]) s
  | move (prev : Trace a block log s) (protocol : Op.protocol a op)
      (step : Step a log.length block s op t v emit) :
      Trace a block (if emit then log ++ [⟨.synchronize,[]⟩] else log) t

abbrev Reached (δ : Dispatch) (h : Heap) :=
  Trace δ.host.agentSignifier δ.host.agentCanSuspend h.memoryEvents h.waiters

namespace Trace

def Advances (δ : Dispatch) (xs : List MemoryEntry) (s : State) (ys : List MemoryEntry) (t : State) :=
  Trace δ.host.agentSignifier δ.host.agentCanSuspend xs s →
  Trace δ.host.agentSignifier δ.host.agentCanSuspend ys t

abbrev Between (δ : Dispatch) (h f : Heap) :=
  Advances δ h.memoryEvents h.waiters f.memoryEvents f.waiters

theorem trans (l : Advances δ xs s ys t) (r : Advances δ ys t zs u) :
    Advances δ xs s zs u := fun tr => r (l tr)

theorem emit (xs s) (m : MemoryEntry) (plain : m.event ≠ .synchronize) :
    Advances δ xs s (xs ++ [m]) s := fun tr => tr.event m plain

set_option maxHeartbeats 3000000 in
theorem runtime {p : Program α} (iso : δ.host.isolatedWaiters = true)
    (run : Runs δ h p f out) : Between δ h f := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Between δ a b)
    (motive_3 := fun {_} a _ b _ _ _ => Between δ a b)
    (motive_4 := fun a _ _ _ b _ => Between δ a b)
    (motive_5 := fun {_} a _ b _ _ => Between δ a b)
  all_goals unfold Between at *
  all_goals try first
    | exact id
    | assumption
    | exact emit _ _ _ (by intro eq; contradiction)
    | apply trans <;> assumption
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case waiter flag h access step =>
    cases access with
    | localStep protocol => exact fun tr => tr.move protocol step
    | cluster many _ => simp [iso] at many
  case growBuffer allowed ih => cases allowed <;> exact ih
  case compareExchange =>
    apply emit
    simp only
    split <;> simp

end Trace
end Ecma262.Runtime.Runner.Waiters
