module

public import Ecma262.Runtime.Runner.Single
public import Ecma262.Runtime.Runner.Base
public import Ecma262.Memory.Sequential.History

@[expose] public section

namespace Ecma262.Runtime.Runner.Single
open Memory

def execution (agent : Nat) (h : Heap) :=
  candidate agent h.memoryEvents (Propose.sources h.memoryEvents)

theorem one (agent : Nat) (h : Heap) : Sequential.Local (execution agent h) :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => id,fun _ _ => id⟩

/-- Only ordinary memory operations are emitted in this local mode.
A NoTear read must additionally meet the draft alignment assertion. -/
def ordinary : Event → Bool
  | .host | .synchronize => false
  | .read r _ true | .rmw r .. => r.start % r.size == 0
  | _ => true

def Regular (h : Heap) := h.memoryEvents.all (fun m => ordinary m.event) = true

instance (h : Heap) : Decidable (Regular h) := inferInstanceAs
  (Decidable (h.memoryEvents.all (fun m => ordinary m.event) = true))

theorem Regular.event {h : Heap} (ok : Regular h) (agent : Nat)
    (e : Fin h.memoryEvents.length) : ordinary ((execution agent h).event e) = true :=
  List.all_eq_true.mp ok _ (List.get_mem h.memoryEvents e)

theorem alignment {e : Event} (ok : ordinary e = true)
    (reg : e.region = some r) (read : e.reads) (nt : e.noTear) :
    r.start % r.size = 0 := by
  cases e <;> try contradiction
  case read t =>
    cases t <;> try contradiction
    cases reg
    exact eq_of_beq ok
  case rmw => cases reg; exact eq_of_beq ok

/-- The default growth hook falls back to the specification's CAS
algorithm. That algorithm emits ordinary memory events. Other host
growth observations need additional evidence. -/
structure Verified (agent : Nat) (h : Heap) : Prop where
  valid : (execution agent h).Valid
  bounds : Bounded h
  standard : h.growthCalls = []
  regular : Regular h

def certify (agent : Nat) (h : Heap) : Except String (PLift (Verified agent h)) :=
  if empty : h.growthCalls.isEmpty then
    if bounds : Bounded h then
      if reg : Regular h then
        if ok : Sequential.Check (execution agent h) then
          .ok ⟨⟨ok.valid (one agent h),bounds,List.isEmpty_iff.mp empty,reg⟩⟩
        else .error "the proposed memory execution violates the draft memory model"
      else .error "unhandled synchronization event or unaligned NoTear read"
    else .error "shared access exceeds the registered block capacity"
  else .error "host growth observations need a separate schedule"

theorem accepts_iff (agent : Nat) (h : Heap) :
    (certify agent h).isOk = true ↔ Verified agent h := by
  constructor
  · intro ok
    cases result : certify agent h with
    | ok proof => exact proof.down
    | error => rw [result] at ok; contradiction
  · intro proof
    unfold certify
    rw [dite_eq_left (List.isEmpty_iff.mpr proof.standard),dite_eq_left proof.bounds,dite_eq_left proof.regular,
      dite_eq_left ((Sequential.check_iff (one agent h)).mpr proof.valid)]
    rfl

def checked (agent : Nat) {rel : Heap → Outcome α → Prop} (search : Search rel) :
    Search (fun h res => rel h res ∧ Verified agent h) := do
  let a ← search
  match certify agent a.heap with
  | .ok evidence => return ⟨a.heap,a.result,a.next,a.proof,evidence.down⟩
  | .error message => throw message

def pack {δ : Dispatch} {p : Program α} {final : Heap} {out : Outcome α}
    (run : Runs δ empty p final out) : AgentRun :=
  ⟨α,δ,empty,final,p,out,rfl,rfl,run⟩

theorem Verified.joint {δ : Dispatch} {p : Program α} {final : Heap} {out : Outcome α}
    (ok : Verified δ.host.agentSignifier final) (run : Runs δ empty p final out) :
    ValidRuns (execution δ.host.agentSignifier final) (runs (pack run)) :=
  validRuns (pack run) ok.valid ok.standard ok.bounds

def Verified.witness {agent : Nat} {h : Heap} (ok : Verified agent h) (canBlock : Bool) :
    ExecutionWitness (execution agent h) :=
  Sequential.witness (one agent h) (agent := agent) (fun _ => rfl) ok.valid canBlock
    (by
      intro e sync
      have eq := ok.regular.event agent e
      rw [sync] at eq
      contradiction)
    (fun e _ => alignment (ok.regular.event agent e))

def Verified.completed {δ : Dispatch} {p : Program α} {final : Heap} {out : Outcome α}
    (ok : Verified δ.host.agentSignifier final) (run : Runs δ empty p final out) :
    CompletedRuns (ok.witness δ.host.agentCanSuspend) (Platform.ofSettings δ.host.agent)
      (runs (pack run)) := by
  refine .ofValidRuns _ (ok.joint run) ?_ ?_ ?_
  · intro e eq
    have reg := ok.regular.event δ.host.agentSignifier e
    rw [eq] at reg
    contradiction
  · intro i
    change i ∈ [δ.host.agentSignifier] ↔ _
    simp [runs_iff,pack]
  · intro i r hit
    obtain ⟨rfl,rfl⟩ := (runs_iff ..).mp hit
    exact ⟨rfl,rfl,rfl⟩

end Ecma262.Runtime.Runner.Single
