module

public import Ecma262.Runtime.Uint8Audit.Store

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {h mid after final : Heap} {o : ObjectId}
  {c backing : Cell} {view : TypedArraySlots} {b : BufferSlots} {xs : Bytes}
  {s : JSString} {opts recv : Value} {alpha : Alphabet} {mode : LastChunkHandling}
  {w : TypedWitness} {out : Outcome Value} {err : Abrupt}

def localView (o : ObjectId) (v : TypedArraySlots) (xs : Bytes) : TypedWitness :=
  ⟨o,v,some xs.length⟩

theorem witness (object : h.objects o = some c) (typed : c.typedArray = some view)
    (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length) :
    Runs δ h (makeTypedArrayWithBufferWitnessRecord o .sc) h (.ok (localView o view xs)) := by
  have live : b.detached = false := by simp [BufferSlots.detached,data]
  have fixed : b.growable = false := by simp [BufferSlots.growable,BufferSlots.isShared,data]
  unfold makeTypedArrayWithBufferWitnessRecord
  apply Runs.bind_normal (typedSlots object typed)
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  simp only [live,Bool.false_eq_true,↓reduceIte]
  have length : Runs δ h (arrayBufferByteLength view.buffer .sc) h (.ok xs.length) := by
    unfold arrayBufferByteLength
    apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
    simp only [fixed,live,Bool.false_eq_true,↓reduceIte,size]
    exact .done
  exact Runs.bind_normal length .done

theorem inBounds (sample : Runs δ h (makeTypedArrayWithBufferWitnessRecord o .sc) mid (.ok w))
    (ok : w.outOfBounds = false) :
    Runs δ h (validateTypedArrayBounds o .sc) mid (.ok w) := by
  unfold validateTypedArrayBounds
  apply Runs.bind_normal sample
  simp only [ok,Bool.false_eq_true,↓reduceIte]
  exact .done

theorem invalid (sample : Runs δ h (makeTypedArrayWithBufferWitnessRecord o .sc) mid (.ok w))
    (bad : w.outOfBounds = true) :
    Runs δ h (validateTypedArrayBounds o .sc) mid (.error (.fault .typeError)) := by
  unfold validateTypedArrayBounds
  apply Runs.bind_normal sample
  rw [ite_eq_left bad]
  exact .done

theorem detached (object : h.objects o = some c) (typed : c.typedArray = some view)
    (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (gone : b.data = none) :
    Runs δ h (validateTypedArrayBounds o .sc) h (.error (.fault .typeError)) := by
  apply invalid (w := ⟨o,view,none⟩) _ rfl
  unfold makeTypedArrayWithBufferWitnessRecord
  apply Runs.bind_normal (typedSlots object typed)
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  simp only [BufferSlots.detached,gone,Option.isNone_none,↓reduceIte]
  exact .done

theorem fits (u8 : view.element = .u8) (ok : (localView o view xs).outOfBounds = false) :
    view.byteOffset + (localView o view xs).length ≤ xs.length := by
  cases len : view.arrayLength <;>
    simp [localView,TypedWitness.outOfBounds,TypedWitness.length,len,u8,Buffer.Element.size] at ok ⊢ <;>
    omega

theorem other (object : h.objects o = some c) (typed : c.typedArray = some view)
    (ne : view.element ≠ .u8) :
    Runs δ h (validateUint8Array (.object o)) h (.error (.fault .typeError)) := by
  unfold validateUint8Array
  apply Runs.bind_normal (show Runs δ h (requireObject (.object o)) h (.ok o) from .done)
  apply Runs.bind_normal (typedSlots object typed)
  simp only [ne,↓reduceIte]
  exact .done

theorem untyped (object : h.objects o = some c) (missing : c.typedArray = none) :
    Runs δ h (validateUint8Array (.object o)) h (.error (.fault .typeError)) := by
  refine .step (.read object) ?_
  simp only [Program.bind,missing]
  exact .done

theorem static64 (options : Runs δ h (decodingOptions r opts) mid (.ok (alpha,mode)))
    (decode : Runs δ mid (allocateResult r (fromBase64 s alpha mode)) final out) :
    Runs δ h (staticBase64 r (.string s) opts) final out := by
  simp only [staticBase64]
  exact Runs.bind_normal options decode

theorem setHex (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (bounds : Runs δ h (validateTypedArrayBounds o .sc) mid (.ok w))
    (store : Runs δ mid (storeResult r o (fromHex s w.length)) final out) :
    Runs δ h (setFromHex r recv (.string s)) final out := by
  unfold setFromHex
  exact Runs.bind_normal check (Runs.bind_normal bounds store)

/-- Option evaluation may run arbitrary user code. Bounds, maximum output
length and stores all use the heap produced by that evaluation. -/
theorem set64 (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (options : Runs δ h (decodingOptions r opts) mid (.ok (alpha,mode)))
    (bounds : Runs δ mid (validateTypedArrayBounds o .sc) after (.ok w))
    (store : Runs δ after (storeResult r o (fromBase64 s alpha mode w.length)) final out) :
    Runs δ h (setFromBase64 r recv (.string s) opts) final out := by
  unfold setFromBase64
  exact Runs.bind_normal check (Runs.bind_normal options (Runs.bind_normal bounds store))

theorem bounds_error (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (options : Runs δ h (decodingOptions r opts) mid (.ok (alpha,mode)))
    (failed : Runs δ mid (validateTypedArrayBounds o .sc) final (.error err)) :
    Runs δ h (setFromBase64 r recv (.string s) opts) final (.error err) := by
  unfold setFromBase64
  exact Runs.bind_normal check (Runs.bind_normal options (Runs.bind_abrupt failed))

theorem option_error (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (failed : Runs δ h (decodingOptions r opts) final (.error err)) :
    Runs δ h (setFromBase64 r recv (.string s) opts) final (.error err) ∧
    Runs δ h (staticBase64 r (.string s) opts) final (.error err) := by
  simp only [staticBase64,setFromBase64]
  exact ⟨Runs.bind_normal check (Runs.bind_abrupt failed),Runs.bind_abrupt failed⟩

end Ecma262.Runtime.Uint8Audit
