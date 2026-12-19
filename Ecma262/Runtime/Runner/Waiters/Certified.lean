module

public import Ecma262.Runtime.Runner.Waiters.Schedule

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory

def eligible : Event → Bool
  | .synchronize => true
  | e => Single.ordinary e

def Regular (h : Heap) := h.memoryEvents.all (fun m => eligible m.event) = true

instance (h : Heap) : Decidable (Regular h) := by unfold Regular; infer_instance

theorem Regular.event {h : Heap} (ok : Regular h) (a : Nat)
    (e : Fin h.memoryEvents.length) : eligible ((execution a h).event e) = true :=
  List.all_eq_true.mp ok _ (List.get_mem h.memoryEvents e)

theorem alignment {e : Event} (ok : eligible e = true)
    (reg : e.region = some r) (read : e.reads) (nt : e.noTear) :
    r.start % r.size = 0 := by
  have plain : Single.ordinary e = true := by cases e <;> first | contradiction | exact ok
  exact Single.alignment plain reg read nt

/-- An operational trace accounts for the synchronization edges.
They all point forward in agent order, so the finite validity check
can reuse the one-agent algorithm without discarding the edges. -/
structure Verified (a : Nat) (block : Bool) (h : Heap) : Prop where
  trace : Trace a block h.memoryEvents h.waiters
  valid : (execution a h).Valid
  bounds : Single.Bounded h
  standard : h.growthCalls = []
  regular : Regular h

variable {a : Nat} {block : Bool} {h : Heap}

def certify (a : Nat) (block : Bool) (h : Heap) (tr : Trace a block h.memoryEvents h.waiters) :
    Except String (PLift (Verified a block h)) :=
  if empty : h.growthCalls.isEmpty then
    if bounds : Single.Bounded h then
      if reg : Regular h then
        if ok : Sequential.Check (Single.execution a h) then
          .ok ⟨⟨tr,(valid_iff a h).mpr (ok.valid (Single.one a h)),bounds,List.isEmpty_iff.mp empty,reg⟩⟩
        else .error "the proposed memory execution violates the draft memory model"
      else .error "host event or unaligned NoTear read"
    else .error "shared access exceeds the registered block capacity"
  else .error "host growth observations need a separate schedule"

theorem accepts_iff (tr : Trace a block h.memoryEvents h.waiters) :
    (certify a block h tr).isOk = true ↔ Verified a block h := by
  constructor
  · intro ok
    cases result : certify a block h tr with
    | ok proof => exact proof.down
    | error => rw [result] at ok; contradiction
  · intro proof
    unfold certify
    rw [dite_eq_left (List.isEmpty_iff.mpr proof.standard),dite_eq_left proof.bounds,
      dite_eq_left proof.regular,dite_eq_left ((Sequential.check_iff (Single.one a h)).mpr
        ((valid_iff a h).mp proof.valid))]
    rfl

def checked {δ : Dispatch} {rel : Heap → Outcome α → Prop} (search : Search rel)
    (trace : ∀ {h res}, rel h res → Reached δ h) :
    Search (fun h res => rel h res ∧ Verified δ.host.agentSignifier δ.host.agentCanSuspend h) := do
  let ans ← search
  match certify _ _ ans.heap (trace ans.proof) with
  | .ok proof => return ⟨ans.heap,ans.result,ans.next,ans.proof,proof.down⟩
  | .error message => throw message

def checkRuns {δ : Dispatch} {p : Program α} (iso : δ.host.isolatedWaiters = true)
    (search : Search (Runs δ empty p)) :=
  checked (δ := δ) search fun run => Trace.runtime iso run .start

namespace Verified

noncomputable def timeline (ok : Verified a block h) : Sequential.Timeline (execution a h) :=
  (Trace.timeline (h := h) ok.trace).choose

theorem canBlock (ok : Verified a block h) : ok.timeline.schedule.canBlock = fun _ => block :=
  (Trace.timeline (h := h) ok.trace).choose_spec

noncomputable def witness (ok : Verified a block h) : ExecutionWitness (execution a h) :=
  ok.timeline.witness (agent := a) (fun _ => rfl) (fun _ => rfl) ok.valid
    (fun e _ => alignment (ok.regular.event a e)) (hostSpecific _ _)

noncomputable def completed {δ : Dispatch} {p : Program α} {out : Outcome α}
    (ok : Verified δ.host.agentSignifier δ.host.agentCanSuspend h)
    (run : Runs δ empty p h out) :
    CompletedRuns ok.witness (Platform.ofSettings δ.host.agent) (Single.runs (Single.pack run)) := by
  refine .ofValidRuns _ (joint run ok.valid ok.standard ok.bounds) ?_ ?_ ?_
  · intro e eq
    have reg := ok.regular.event δ.host.agentSignifier e
    rw [eq] at reg
    contradiction
  · intro i
    change i ∈ [δ.host.agentSignifier] ↔ _
    simp [Single.runs_iff,Single.pack]
  · intro i r hit
    obtain ⟨rfl,rfl⟩ := (Single.runs_iff ..).mp hit
    exact ⟨rfl,rfl,congrFun ok.canBlock.symm _⟩

end Verified
end Ecma262.Runtime.Runner.Waiters
