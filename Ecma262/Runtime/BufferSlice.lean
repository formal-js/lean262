module

public import Ecma262.Runtime.BufferSlice.Default

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem listed (isShared : Bool) :
    (lit "slice",some 2,ArrayBufferMethod.slice isShared) ∈ arrayBufferProperties isShared := by
  cases isShared <;> decide +kernel

variable {δ : Dispatch} {r initial : Realm} {h : Heap} {isShared : Bool}
  {access : SharedAccess} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value}

theorem algorithm :
    run δ (arrayBufferMethod r (.slice isShared) recv args) =
      effect δ r isShared recv (argument args 0) (argument args 1) :=
  complete

/-- Lookup and invoke the installed slice of either prototype. This
keeps the method's own realm during coercion, species selection, and
construction, including when the receiver belongs to another realm. -/
theorem installed (ins : BufferConstructors.Record r h isShared access)
    (recv : Value) (args : List Value) :
    ∃ fn, BufferPublic.Link r h isShared (lit "slice") 2 (.slice isShared) fn ∧
      ∀ final out, Runs (ecmaDispatch initial opts host policy) h
        (BufferPublic.publicCall r isShared (lit "slice") recv args) final out ↔
        ArrayPublic.observe r fn (effect (ecmaDispatch initial opts host policy) r isShared
          recv (argument args 0) (argument args 1)) h final out :=
  BufferPublic.all_methods ins (listed isShared) algorithm

end Ecma262.Runtime.BufferSlice
