import Ecma262.Runtime.Conformance

namespace Checks.SharedAccess
open Ecma262 Ecma262.Runtime

theorem exact_bindings (access : SharedAccess) (i : Intrinsic) :
    i ∈ access.bindings ↔ i ∈ Intrinsic.constructors ∧
      (i = .SharedArrayBuffer → access.exposed = true) := by
  unfold SharedAccess.bindings
  cases access.exposed <;> simp

theorem omission_iff (access : SharedAccess) :
    Intrinsic.SharedArrayBuffer ∉ access.bindings ↔ access = .nonconcurrent false := by
  have present : Intrinsic.SharedArrayBuffer ∈ Intrinsic.constructors := by decide
  rw [exact_bindings]
  cases access with
  | concurrent => simp [present,SharedAccess.exposed]
  | nonconcurrent b => cases b <;> simp [present,SharedAccess.exposed]

theorem nonconcurrent_count :
    (SharedAccess.nonconcurrent false).bindings.length = 44 := by decide

theorem concurrent_global (ok : Conformance.OptionalProperties p h)
    (concurrent : p.hooks.sharedAccess = .concurrent) :
    Conformance.hasOwn h p.realm.globalObject (lit "SharedArrayBuffer")
      (some ⟨.data (.object p.realm.sharedArrayBufferConstructor) true,false,true⟩) := by
  simpa only [concurrent,SharedAccess.exposed,↓reduceIte] using ok.shared

theorem intrinsic_still_present (wf : Intrinsic.WellFormed r h) :
    (h.objects r.sharedArrayBufferConstructor).isSome = true := wf.2 .SharedArrayBuffer

end Checks.SharedAccess
