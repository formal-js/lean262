module

public import Ecma262.Runtime.BufferConstructors.Direct

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 768
set_option maxHeartbeats 180000
set_option exponentiation.threshold 2200
open Sharing StandardObjects
open WeakConstructors (Entry enter)

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {shared : Bool} {access : SharedAccess} {initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {v : Value} {optionId fn : ObjectId}

def propertyResult (o : ObjectId) (arity : Option Nat) (fn : ObjectId) : Program Value :=
  if arity.isSome then .done (.object fn) else call (.object fn) (.object o) []

/-- Lookup on an instance traverses to the ordinary prototype.
Accessor calls receive the instance itself as their receiver. -/
theorem Record.inherited (installed : Record r h shared access)
    (live : mid.objects o = some (filled (proto shared r) b))
    (same : mid.objects (proto shared r) = h.objects (proto shared r))
    {k : Key} {arity : Option Nat}
    (data : own h (proto shared r) k = some (memberProperty arity fn))
    (action : Runs (ecmaDispatch initial opts host policy) mid (propertyResult o arity fn) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) mid (get o k) final (.ok v) := by
  obtain ⟨pc,seen,flavor,untyped,_⟩ := installed.ordinary
  simp only [own,seen,Option.bind_some] at data
  refine .step (.invoke live (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  refine .step (.invoke live (body := .done (some (proto shared r))) rfl .done) ?_
  refine .step (.invoke (same.trans seen) (body := ordinaryGet (proto shared r) k (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody]
  refine .step (.invoke (same.trans seen) (body := .done (some (memberProperty arity fn))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody,data]
  cases arity <;> exact action

theorem Record.distinct (installed : Record r h shared access) (fresh : h.objects o = none) :
    proto shared r ≠ o := by
  obtain ⟨_,found,_⟩ := installed.ordinary
  rintro rfl; rw [found] at fresh; contradiction

theorem unchanged {j : ObjectId} (ne : j ≠ o) (h : Heap) (p : ObjectId)
    (n : Nat) (limit : Option Nat) :
    (ready h o p n limit).objects j = h.objects j := by
  cases limit <;> simp [ready,staged,Heap.set,ne]

/-- Full public sequence from construction to an inherited accessor,
including its actual getter function, re-entry, and context restoration. -/
theorem Record.new_length (installed : Record r h false access)
    (found : h.objects optionId = some (optionCell cap)) (fresh : h.objects o = none)
    (fits : n ≤ cap) (upper : cap < 2^53) :
    let last := ready h o r.arrayBufferProto n (some cap)
    Runs (ecmaDispatch r) h (construct r.arrayBufferConstructor (arguments n optionId)) last (.ok o) ∧
    Runs (ecmaDispatch r) last (get o (key "byteLength")) last (.ok (.number (Number.ofInt n))) := by
  intro last
  obtain ⟨getter,label,link,_,entry⟩ := installed.methods
    (lit "byteLength",none,.byteLength false) (by decide)
  refine ⟨installed.new_resizable found fresh fits upper,?_⟩
  have same : last.objects getter = h.objects getter := unchanged (entry.fresh_ne fresh) ..
  have current := entry.after same
  apply installed.inherited (mid := last) (ready_at ..) (unchanged (installed.distinct fresh) ..) link
  apply current.call_iff (args := []) (recv := .object o) |>.mpr
  let start := enter last r getter
  have read := (public_state (δ := ecmaDispatch r)
    (show start.objects o = some (filled r.arrayBufferProto (localSlots n (some cap))) from
      ready_at h o r.arrayBufferProto n (some cap))
    (b := localSlots n (some cap)) rfl rfl r []).1
  simp only [show (localSlots n (some cap)).detached = false from rfl,
    Bool.false_eq_true,ite_false,show (localSlots n (some cap)).byteLength = n from rfl] at read
  exact withContext_restores (ecmaDispatch r) last start (WeakConstructors.active r getter) _ _ (read.expose_normal r)

/-- Transfer the shared fixed-length instance through ordinary lookup.
The global name may be omitted without affecting this intrinsic. -/
theorem Record.shared_length (installed : Record r h true access)
    (fresh : h.objects o = none) (small : n < 2^53) (unused : h.sharedBlocks d = none) :
    let last := fixedReady h o r.sharedArrayBufferProto d n
    Runs (ecmaDispatch r) h (construct r.sharedArrayBufferConstructor [.number (Number.ofInt n)]) last (.ok o) ∧
    Runs (ecmaDispatch r) last (get o (key "byteLength")) last (.ok (.number (Number.ofInt n))) := by
  intro last
  have keep (j : ObjectId) (ne : j ≠ o) : last.objects j = h.objects j := by
    simp [last,fixedReady,DataBlocks.initialized,DataBlocks.emit,DataBlocks.install,Heap.set,ne]
  obtain ⟨getter,label,link,_,entry⟩ := installed.methods
    (lit "byteLength",none,.byteLength true) (by decide)
  refine ⟨installed.new_shared fresh small unused,?_⟩
  have current := entry.after (keep getter (entry.fresh_ne fresh))
  apply installed.inherited (mid := last) (fixed_at ..) (keep _ (installed.distinct fresh)) link
  apply current.call_iff (args := []) (recv := .object o) |>.mpr
  let start := enter last r getter
  let slots : BufferSlots := {data := some (.shared d n),byteLength := n}
  have live : start.objects o = some (filled r.sharedArrayBufferProto slots) := fixed_at h o r.sharedArrayBufferProto d n
  have read : Runs (ecmaDispatch r) start (arrayBufferMethod r (.byteLength true) (.object o) [])
      start (.ok (.number (Number.ofInt n))) := by
    apply (receiver live (b := slots) rfl rfl).mpr
    exact .step (.read live) (.step .resolve .done)
  exact withContext_restores (ecmaDispatch r) last start (WeakConstructors.active r getter) _ _ (read.expose_normal r)

end Ecma262.Runtime.BufferConstructors
