module

public import Ecma262.Runtime.PromiseElements.Capture

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 880000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {cap : PromiseCapability} {kind : Combinator} {results : RecordId}
    {index : Nat} {ctor resolve : ObjectId} {next : Value} {out : Outcome Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

def bump (mid : Heap) (id : RecordId) (current : List Value) (remaining : Nat) :=
  store mid id (.results current (remaining+1))

/-- At a successful re-entry checkpoint after resolve the resolver may
already have changed both fields. Closure allocation cannot touch that
record. The increment and the false gate both precede the Get of then. -/
theorem reentered {pair : ObjectId × ObjectId} {current : List Value} {remaining : Nat}
    (live : h.promiseRecords results = some (.results current remaining))
    (created : built r kind cap results index h f (.ok pair)) :
    let nextHeap := bump f results current remaining
    f.promiseRecords results = some (.results current remaining) ∧
    nextHeap.promiseRecords results = some (.results current (remaining+1)) ∧
    ∃ gate, gate ≠ results ∧ h.promiseRecords gate = none ∧
      nextHeap.promiseRecords gate = some (.called false) ∧
      Captures r kind cap results index h f pair gate := by
  obtain ⟨_,gate,eq,info⟩ := built_ok created
  cases eq
  obtain ⟨ne,same⟩ := info.preserved live
  refine ⟨same,stored ..,gate,ne.symm,info.fresh,?_,info⟩
  simp only [bump,store,ite_eq_right ne.symm,info.gate_open]

/-- Position of both observable calls in PerformPromiseAll,
PerformPromiseAllSettled and PerformPromiseAny. On a failing first
call no closures are needed. On a failing Invoke the earlier updates
are already visible. Successful Invoke ignores its result. -/
theorem subscription :
    Runs dispatch h (PromiseCombinators.subscribe r kind ctor cap resolve results index next) f out ↔
    ∃ items count, h.promiseRecords results = some (.results items count) ∧
      let reserved := store h results (.results (items ++ [.undefined]) count)
      ((∃ e, dispatchCall dispatch (.object resolve) (.object ctor) [next] reserved f (.error e) ∧
        out = .error e) ∨
      ∃ resolved promise, dispatchCall dispatch (.object resolve) (.object ctor) [next]
          reserved resolved (.ok promise) ∧
        ∃ prepared pair, built r kind cap results index resolved prepared (.ok pair) ∧
        ∃ current remaining, prepared.promiseRecords results = some (.results current remaining) ∧
          let before := bump prepared results current remaining
          let invoke := invokeValue dispatch r promise (key "then")
            [.object pair.1,.object pair.2]
          ((∃ e, invoke before f (.error e) ∧ out = .error e) ∨
           (∃ v, invoke before f (.ok v) ∧ out = .ok (index+1)))) := by
  rw [←run,run_subscribe,subscribe,withResults_iff]
  apply exists_congr
  intro items
  apply exists_congr
  intro count
  apply and_congr_right
  intro live
  rw [update_iff live]
  simp only [followed,exact_callbacks]
  constructor
  · rintro (⟨_,_,called,(⟨_,_,made,more⟩|⟨_,bad,_⟩)⟩|failed)
    · obtain ⟨_,_,current,tail⟩ := withResults_iff.mp more
      rw [update_iff current] at tail
      refine .inr ⟨_,_,called,_,_,made,_,_,current,?_⟩
      rcases tail with ⟨_,_,ok,rfl,rfl⟩|failed
      · exact .inr ⟨_,ok,rfl⟩
      · exact .inl failed
    · obtain ⟨_,_,eq,_⟩ := built_ok bad; cases eq
    · exact .inl failed
  · rintro (failed|⟨_,_,called,_,_,made,_,_,current,reply⟩)
    · exact .inr failed
    refine .inl ⟨_,_,called,.inl ⟨_,_,made,withResults_iff.mpr
      ⟨_,_,current,(update_iff current).mpr ?_⟩⟩⟩
    rcases reply with failed|⟨_,ok,rfl⟩
    · exact .inr failed
    · exact .inl ⟨_,_,ok,rfl,rfl⟩

end Ecma262.Runtime.PromiseElements
