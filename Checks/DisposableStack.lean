import Ecma262.Runtime.DisposableStack

namespace Checks.DisposableStack
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem no_call (r : Realm) (mode : Bool) :
    disposableConstructor r mode none = .raise .typeError := rfl

theorem separate_brands (c : Cell) (mode : Bool) (slots : DisposableSlots) :
    (c.withStack mode slots).stackSlots (!mode) = c.stackSlots (!mode) := by
  cases mode <;> rfl

theorem observed_after_transfer (δ : Dispatch) (h : Heap) (r : Realm) (mode : Bool)
    (xs : List DisposableResource) (src dst : ObjectId)
    (live : h.objects src = some (movedStack r mode xs))
    (fresh : h.objects dst = none) :
    let next := h.set dst (movedStack r mode xs)
    let old := (movedStack r mode xs).withStack mode {disposed := true,movedTo := some dst}
    Runs δ h (disposableMethod r mode .move (.object src) [])
      (next.set src old) (.ok (.object dst)) := by
  intro next old
  have ne : src ≠ dst := by rintro rfl; simp [live] at fresh
  have after : next.objects src = some (movedStack r mode xs) := by
    rw [show next = _ from rfl,Heap.get_other _ _ _ _ ne,live]
  cases mode <;> exact .step (.read live) (.step (.alloc fresh) (.step (.write after) .done))

/-- The list reference was acquired before a property getter moved the stack.
Appending afterwards updates the destination and preserves earlier resources. -/
theorem pending_use_follows_move (δ : Dispatch) (h : Heap) (r : Realm) (mode : Bool)
    (xs : List DisposableResource) (resource : DisposableResource) (src dst : ObjectId)
    (old : h.objects src = some ((movedStack r mode []).withStack mode
      {disposed := true,movedTo := some dst}))
    (live : h.objects dst = some (movedStack r mode xs)) :
    Runs δ h (appendStackResource src mode resource)
      (h.set dst (movedStack r mode (xs ++ [resource]))) (.ok ()) := by
  cases mode <;>
    exact .loop (.more (next := dst) (.step (.read old) (.step .resolve .done))
      (.stop (.step (.read live) (.step .resolve (.step (.write live) .done))))) .done

theorem already_disposed (δ : Dispatch) (h : Heap) (r : Realm) (o : ObjectId)
    (c : Cell) (xs : List DisposableResource)
    (live : h.objects o = some (c.withStack false {disposed := true,resources := xs})) :
    Runs δ h (disposableMethod r false .dispose (.object o) []) h (.ok .undefined) :=
  .step (.read live) .done

theorem disposed_precedes_callable_check (δ : Dispatch) (h : Heap) (r : Realm)
    (o : ObjectId) (c : Cell) (mode : Bool)
    (live : h.objects o = some (c.withStack mode {disposed := true})) :
    Runs δ h (disposableMethod r mode .adopt (.object o) [.null,.null]) h
      (.error (.fault .referenceError)) := by
  cases mode <;> exact .step (.read live) .done

theorem use_undefined_sync (δ : Dispatch) (h : Heap) (r : Realm)
    (o : ObjectId) (c : Cell) (live : h.objects o = some (c.withStack false {})) :
    Runs δ h (disposableMethod r false .use (.object o) []) h (.ok .undefined) :=
  .step (.read live) .done

theorem use_undefined_async (δ : Dispatch) (h : Heap) (r : Realm)
    (o : ObjectId) (c : Cell) (live : h.objects o = some (c.withStack true {})) :
    Runs δ h (disposableMethod r true .use (.object o) [])
      (h.set o (c.withStack true {resources := [⟨none,true,none,by simp⟩]})) (.ok .undefined) :=
  .step (.read live) (.loop (.stop (.step (.read live) (.step .resolve (.step (.write live) .done)))) .done)

theorem adopted_callback (fn : ObjectId) (v : Value) :
    disposeAdopt fn v = call (.object fn) .undefined [v] := rfl

def callback (fn : ObjectId) : DisposableResource := ⟨none,false,some fn,by simp⟩

def twoStack (c : Cell) (first last : ObjectId) (disposed : Bool) :=
  c.withStack false {disposed,resources := [callback first,callback last]}

/-- Both callbacks execute even when the first invocation throws.
The later registration runs first and sees the disposed state. -/
theorem lifo_despite_error (r : Realm) (δ : Dispatch)
    (h h₁ h₂ : Heap) (obj first last : ObjectId) (stack a b : Cell)
    (error normal : Value) (live : h.objects obj = some (twoStack stack first last false))
    (lastLive : (h.set obj (twoStack stack first last true)).objects last =
      some {b with callable := true})
    (late : Executes δ (h.set obj (twoStack stack first last true))
      (.invoke last (.call .undefined [])) h₁ (.error (.thrown error)))
    (firstLive : h₁.objects first = some {a with callable := true})
    (early : Executes δ h₁ (.invoke first (.call .undefined [])) h₂ (.ok normal)) :
    Runs δ h (disposableMethod r false .dispose (.object obj) []) h₂ (.error (.thrown error)) := by
  refine .step (.read live) (.step (.write live) ?_)
  exact .step (.read lastLive) (.step late (.step (.read firstLive) (.step early .done)))

theorem disposed_accessor (δ : Dispatch) (h : Heap)
    (r : Realm) (o : ObjectId) (c : Cell) (xs : List DisposableResource)
    (live : h.objects o = some (c.withStack false {disposed := true, resources := xs})) :
    Runs δ h (disposableMethod r false .disposed (.object o) []) h (.ok (.boolean true)) :=
  .step (.read live) .done

/-- The synchronous adapter resolves with undefined even when the
cleanup returned an object. It does not assimilate that object. -/
theorem adapter_ignores_normal_result (δ : Dispatch) (r : Realm) (h h₀ h₁ h₂ : Heap)
    (newCapability : NewDisposalCapability) (cap : DisposalCapability) (fn : ObjectId)
    (a b : Cell) (recv value : Value)
    (created : Runs δ h (newCapability r) h₀ (.ok cap))
    (live : h₀.objects fn = some {a with callable := true})
    (disposed : Executes δ h₀ (.invoke fn (.call recv [])) h₁ (.ok value))
    (resolveLive : h₁.objects cap.resolve = some {b with callable := true})
    (resolved : Executes δ h₁ (.invoke cap.resolve (.call .undefined [.undefined])) h₂
      (.ok .undefined)) :
    Runs δ h (disposeSyncAdapter r newCapability fn recv) h₂ (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  exact .step (.read live) (.step disposed (.step (.read resolveLive) (.step resolved .done)))

theorem adapter_rejects_throw (δ : Dispatch) (r : Realm) (h h₀ h₁ h₂ : Heap)
    (newCapability : NewDisposalCapability) (cap : DisposalCapability) (fn : ObjectId)
    (a b : Cell) (recv err : Value)
    (created : Runs δ h (newCapability r) h₀ (.ok cap))
    (live : h₀.objects fn = some {a with callable := true})
    (disposed : Executes δ h₀ (.invoke fn (.call recv [])) h₁ (.error (.thrown err)))
    (rejectLive : h₁.objects cap.reject = some {b with callable := true})
    (rejected : Executes δ h₁ (.invoke cap.reject (.call .undefined [err])) h₂ (.ok .undefined)) :
    Runs δ h (disposeSyncAdapter r newCapability fn recv) h₂ (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  exact .step (.read live) (.step disposed (.step (.read rejectLive) (.step rejected .done)))

end Checks.DisposableStack
