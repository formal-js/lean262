module

public import Ecma262.Runtime.GeneratorAudit.Steps

@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ArrayIteration (presentation)
open Enumeration (publish)

theorem preserved {v : Value} {d : Bool} (live : h.objects g = some c)
    (result : presentation r v d h f out) :
    f.objects g = some c ∧ f.contexts = h.contexts ∧ f.generators = h.generators := by
  obtain ⟨id,free,rfl,_⟩ := result
  have diff : g ≠ id := by rintro rfl; rw [live] at free; contradiction
  exact ⟨by simp only [publish,Heap.get_other _ _ _ _ diff,live],rfl,rfl⟩

theorem closed_unchanged (live : h.objects g = some c) (go : closed r v op h f out) :
    f.objects g = some c ∧ f.contexts = h.contexts ∧ f.generators = h.generators := by
  cases op
  · exact preserved live go
  · exact preserved live go
  · obtain ⟨rfl,_⟩ := go; exact ⟨live,rfl,rfl⟩

/-- Completed is absorbing on every subsequent method call. In
particular no new context is entered and the frame table is unchanged. -/
theorem completed (live : h.objects g = some c) (found : c.generatorSlots = some s)
    (sync : s.asynchronous = false) (right : s.brand = none) (done : s.state = .completed) :
    Runs dispatch h (generatorMethod r op (.object g) v) f out ↔
      closed r v op h f out ∧ f.objects g = some c ∧
      f.contexts = h.contexts ∧ f.generators = h.generators := by
  change run dispatch _ _ _ _ ↔ _
  rw [method_iff,accepted live found sync right (by simp [done]),done]
  exact ⟨fun go => ⟨go,closed_unchanged live go⟩,fun go => go.1⟩

def discarded (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots) : Heap :=
  (h.set g (changed c s .completed)).storeFrame g none

/-- No assumption on the saved continuation is needed. Even a body
which would immediately throw cannot run on either abrupt first call. -/
theorem before_start (live : h.objects g = some c) (found : c.generatorSlots = some s)
    (sync : s.asynchronous = false) (right : s.brand = none)
    (ready : s.state = .suspendedStart) (abrupt : op ≠ .next) :
    Runs dispatch h (generatorMethod r op (.object g) v) f out ↔
      closed r v op (discarded h g c s) f out ∧
      f.objects g = some (changed c s .completed) ∧ f.contexts = h.contexts ∧ f.generators g = none := by
  change run dispatch _ _ _ _ ↔ _
  rw [method_iff,accepted live found sync right (by simp [ready]),ready]
  have eq : transition dispatch r op v g .suspendedStart = skip r g v op := by
    cases op <;> first | contradiction | rfl
  rw [eq,skip,put_at live found]
  have gone : (discarded h g c s).generators g = none := by simp [discarded,Heap.storeFrame]
  constructor
  · rintro (⟨_,_,⟨rfl,_⟩,tail⟩|⟨_,⟨_,bad⟩,_⟩)
    · obtain ⟨latest,stack,same⟩ := closed_unchanged
        (show (discarded h g c s).objects g = some (changed c s .completed) from h.get_set _ _) tail
      exact ⟨tail,latest,stack,by rw [same];exact gone⟩
    · contradiction
  · exact fun go => .inl ⟨_,(),⟨rfl,rfl⟩,go.1⟩

/-- Returning either restores a completed state, or saves the exact
continuation and yields. A normal completion's optional payload is
ignored, while a return completion's payload is exposed. -/
theorem body_post {stack : ContextStack} {body : Statement}
    (go : BodyStep δ r g stack body h f out) :
    f.contexts = stack ∧ ∃ mid latest slots, mid.objects g = some latest ∧
      latest.generatorSlots = some slots ∧
      ((f.objects g = some (changed latest slots .completed) ∧ f.generators = mid.generators ∧
        ∃ result, Runs δ h body mid (.ok result) ∧
          finish r result (afterFinish mid stack g latest slots) f out) ∨
       (f.objects g = some (changed latest slots .suspendedYield) ∧
         ∃ ctx k v, f.generators g = some ⟨ctx,k⟩ ∧ mid.contexts = ctx :: stack ∧
           Suspends δ h body mid (.yielding v) k ∧ out = .ok v)) := by
  obtain ⟨mid,latest,slots,live,found,done|yielded⟩ := go
  · obtain ⟨result,ended,last⟩ := done
    have fresh : (afterFinish mid stack g latest slots).objects g =
        some (changed latest slots .completed) := Heap.get_set ..
    have keep : f.objects g = some (changed latest slots .completed) ∧
        f.contexts = stack ∧ f.generators = mid.generators := by
      cases result
      · exact preserved fresh last
      · obtain ⟨rfl,_⟩ := last; exact ⟨fresh,rfl,rfl⟩
      · exact preserved fresh last
      · exact False.elim last
      · exact False.elim last
    exact ⟨keep.2.1,mid,latest,slots,live,found,.inl ⟨keep.1,keep.2.2,_,ended,last⟩⟩
  · obtain ⟨ctx,k,v,susp,same,rfl,rfl⟩ := yielded
    refine ⟨rfl,mid,latest,slots,live,found,.inr ⟨Heap.get_set ..,ctx,k,v,?_,same,susp,rfl⟩⟩
    simp [afterYield,Heap.pauseGenerator,Heap.set,Heap.storeFrame]

end Ecma262.Runtime.GeneratorAudit
