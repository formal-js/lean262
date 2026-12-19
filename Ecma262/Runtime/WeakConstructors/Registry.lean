module

public import Ecma262.Runtime.WeakConstructors.Ref
public import Ecma262.Runtime.HostLayer.Fields.Jobs

@[expose] public section

namespace Ecma262.Runtime.WeakConstructors
open CollectionKeys.Methods HostLayer.Fields

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h mid final : Heap} {o ctor proto fn : ObjectId} {r : Realm}
  {v : Value} {c : Cell} {callback : JobCallback}

def registryCell (r : Realm) (p : ObjectId) (cb : JobCallback) : Cell :=
  registryAfterCapture (registryBeforeCapture r p) cb

def registryHeap (h : Heap) (o : ObjectId) (r : Realm) (p : ObjectId) (cb : JobCallback) :=
  (h.set o (registryBeforeCapture r p)).set o (registryCell r p cb)

/-- The callback hook sees the constructor realm and the allocated,
uninitialized slots. Their typed replacements are present at return. -/
theorem registry_shape (h : Heap) (o : ObjectId) (r : Realm) (p : ObjectId) (cb : JobCallback) :
    let first := registryBeforeCapture r p
    let c := registryCell r p cb
    first.realm = some r ∧ first.undefinedSlots = ["CleanupCallback","Cells"] ∧
    (registryHeap h o r p cb).objects o = some c ∧ Instances.FreshOrdinary c p ∧
    c.realm = some r ∧ c.finalization = some ⟨cb,[]⟩ ∧ c.undefinedSlots = [] ∧
    c.hasInternalSlot .Cells = true :=
  ⟨rfl,rfl,Heap.get_set ..,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- Exact postcondition for arbitrary host effects. Only the host
capture may occur between initial allocation and the final slot write. -/
theorem registry_iff (found : h.objects fn = some c) :
    Runs δ h (finalizationRegistryConstructor r (some ctor) (.object fn)) final out ↔
    if c.callable then
      (∃ before p o after token current,
        Runs δ h (getPrototypeFromConstructor r ctor (fun owner => owner.weakProto .registry))
          before (.ok p) ∧ before.objects o = none ∧
        Captured δ r.browser (before.set o (registryBeforeCapture r p)) after fn token ∧
        after.objects o = some current ∧
        final = after.set o (registryAfterCapture current ⟨fn,token⟩) ∧ out = .ok o) ∨
      (∃ err, Runs δ h (getPrototypeFromConstructor r ctor (fun owner => owner.weakProto .registry))
        final (.error err) ∧ out = .error err)
    else final = h ∧ out = .error (.fault .typeError) := by
  constructor
  · intro run
    cases run with
    | step read next =>
      obtain ⟨_,seen,rfl,eq⟩ := EnvironmentRecords.evidence read
      cases eq
      cases Option.some.inj (seen.symm.trans found)
      cases callable : c.callable with
      | false =>
        simp only [Program.bind,callable] at next
        cases next
        exact ⟨rfl,rfl⟩
      | true =>
        simp only [Program.bind,callable] at next
        dsimp only [pure,Bind.bind,requireObject,Program.bind,Program.done] at next
        rcases Conventions.question_iff.mp next with ⟨before,p,lookup,allocate⟩|abrupt
        · obtain ⟨_,_,new,rest⟩ := Conventions.steps_iff.mp allocate
          obtain ⟨obj,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp new
          obtain ⟨after,_,captured,post⟩ := Conventions.steps_iff.mp rest
          obtain ⟨cb,rfl,id⟩ := JobCallback.preserves_function captured
          obtain ⟨current,token⟩ := cb
          cases id
          obtain ⟨_,_,readBack,write⟩ := Conventions.steps_iff.mp post
          obtain ⟨now,present,rfl,rfl⟩ := EnvironmentRecords.issued readBack
          dsimp only [Conventions.continueWith] at write
          erw [write_at present] at write
          cases write
          exact .inl ⟨before,p,obj,_,token,now,lookup,free,(capture.mp captured).2,
            present,rfl,rfl⟩
        · exact .inr abrupt
  · cases callable : c.callable with
    | false =>
      rintro ⟨rfl,rfl⟩
      refine .step (.read found) ?_
      simp only [Program.bind,callable]
      exact .done
    | true =>
      rintro (⟨_,_,_,_,_,_,lookup,fresh,made,seen,rfl,rfl⟩|⟨_,abrupt,rfl⟩)
      · exact (registry found callable lookup fresh made seen).1
      · refine .step (.read found) ?_
        simp only [Program.bind,callable]
        dsimp only [pure,Bind.bind,requireObject,Program.bind,Program.done]
        exact Runs.bind_abrupt abrupt

theorem registry_primitive (notObject : ∀ o, v ≠ .object o) :
    finalizationRegistryConstructor r (some ctor) v = .raise .typeError := by
  cases v <;> first | rfl | exact False.elim (notObject _ rfl)

/-- Host callback records retain the identity of the function even
with a browser-specific host-defined payload. -/
theorem registry_slots (found : h.objects fn = some c)
    (run : Runs δ h (finalizationRegistryConstructor r (some ctor) (.object fn)) final (.ok o)) :
    c.callable = true ∧ ∃ stored token, final.objects o = some stored ∧
      stored.finalization = some ⟨⟨fn,token⟩,[]⟩ := by
  have proof := (registry_iff found).mp run
  split at proof
  · rcases proof with ⟨_,_,_,_,token,_,_,_,_,_,rfl,eq⟩|⟨_,_,bad⟩
    · cases eq
      exact ⟨by assumption,_,token,Heap.get_set ..,rfl⟩
    · contradiction
  · cases proof.2

def Preserves (δ : Dispatch) (r : Realm) (fn : ObjectId) : Prop :=
  ∀ (before after : Heap) o p token, Captured δ r.browser (before.set o (registryBeforeCapture r p))
    after fn token → after.objects o = some (registryBeforeCapture r p)

theorem standard_preserves (standard : r.browser = false ∨ δ.host.makeJobCallback fn = .done none) :
    Preserves δ r fn := by
  intro before after o p token made
  unfold Captured at made
  split at made
  · rcases standard with off|normal
    · rename_i enabled
      rw [off] at enabled
      contradiction
    · rw [normal] at made
      cases made
      exact Heap.get_set ..
  · rw [made.1]
    exact Heap.get_set ..

theorem registry_success (found : h.objects fn = some c)
    (frame : Preserves δ r fn)
    (run : Runs δ h (finalizationRegistryConstructor r (some ctor) (.object fn)) final (.ok o)) :
    ∃ before p token,
      Runs δ h (getPrototypeFromConstructor r ctor (fun owner => owner.weakProto .registry))
        before (.ok p) ∧ before.objects o = none ∧
      final.objects o = some (registryCell r p ⟨fn,token⟩) := by
  have proof := (registry_iff found).mp run
  split at proof
  · rcases proof with ⟨before,p,_,_,token,_,lookup,fresh,made,seen,rfl,eq⟩|⟨_,_,bad⟩
    · cases eq
      cases Option.some.inj (seen.symm.trans (frame _ _ _ _ _ made))
      exact ⟨before,p,token,lookup,fresh,Heap.get_set ..⟩
    · contradiction
  · cases proof.2

end Ecma262.Runtime.WeakConstructors
