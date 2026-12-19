import Ecma262.Runtime.TypedConstructors

namespace Checks.TypedConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.TypedConstructors Ecma262.Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {e : Element} {o b err : ObjectId} {access : SharedAccess}

example (installed : Abstract r h) (fresh : h.objects err = none) (args : List Value)
    (nt : Option ObjectId) :
    Runs (ecmaDispatch r) h (construct r.typedArrayConstructor args nt)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  installed.reject_construct fresh args nt

example (installed : Installed r h) (fresh : h.objects err = none) (recv : Value)
    (args : List Value) :
    Runs (ecmaDispatch r) h (call (.object (r.typedConstructor e)) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  (installed e).reject_call fresh recv args

/-- All twelve element kinds share the same public invocation and access
path. The typed numeric conversion depends on the selected constructor. -/
example (installed : Installed r h) (buffer : BufferConstructors.Record r h false access)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b)
    {num : Numeric} (compatible : e.compatible num) :
    let d := ecmaDispatch r
    let f := finished h r e o b 1
    Runs d h (construct (r.typedConstructor e) [.number (Number.ofInt 1)]) f (.ok o) ∧
    Runs d f (get o (key "0")) f (.ok (typedValue (zero e))) ∧
    ∃ updated result, Runs d f (invoke o (.set (key "0") (typedValue num) (.object o)))
        updated (.ok true) ∧
      operation r.options (typedValue num) e = .done result ∧
      Runs d updated (get o (key "0")) updated (.ok (typedValue result)) := by
  have fit : e.size * 1 < 2^53 := by
    cases e with | float f => cases f <;> decide | _ => decide
  obtain ⟨made,_,_,get,rest⟩ :=
    (installed e).roundtrip buffer fresh free ne fit (Ecma262.Index.integerIndex_zero r) (by decide) compatible []
  exact ⟨made,get,rest⟩

example (installed : Record r h e) (buffer : BufferConstructors.Record r h false access)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b) :
    let d := ecmaDispatch r
    let f := finished h r e o b 0
    Runs d h (construct (r.typedConstructor e) []) f (.ok o) ∧
    Runs d f (get o (key "0")) f (.ok .undefined) ∧
    Runs d f (invoke o (.has (key "0"))) f (.ok false) ∧
    Runs d f (invoke o (.own (key "0"))) f (.ok none) ∧
    Runs d f (invoke o (.delete (key "0"))) f (.ok true) := by
  have fit : e.size * 0 < 2^53 := by simp
  have fixed : Zeroed (finished h r e o b 0) r e o b 0 :=
    ⟨ne,finished_view ..,finished_buffer _ _ _ _ _ _ ne,fit⟩
  exact ⟨installed.construct_sized buffer rfl fresh free ne fit,
    fixed.observations (Ecma262.Index.integerIndex_zero r) (.object o)⟩

/-- A valid element count, but a byte count exactly at the exclusive limit. -/
example (installed : Record r h .i64) (buffer : BufferConstructors.Record r h false access)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b)
    (unused : h.objects err = none) (ea : err ≠ o) (eb : err ≠ b) :
    let base := WeakConstructors.enter h r (r.typedConstructor .i64)
    let refused := (staged base r .i64 o).set b
      (BufferConstructors.blank r.arrayBufferProto false none)
    Runs (ecmaDispatch r) h (construct (r.typedConstructor .i64) [.number (Number.ofInt (2^50 : Nat))])
      {(refused.set err (errorCell (r.errorProto (.native .rangeError)))) with contexts := h.contexts}
      (.error (.thrown (.object err))) := by
  apply installed.refused buffer (Sized.number _ (n := 2^50) (by decide) []) fresh free ne
  · intro denied
    exact (by decide : ¬Element.i64.size * 2^50 < 2^53) denied.1
  · rw [Heap.get_other _ _ _ _ eb,staged,Heap.get_other _ _ _ _ ea]
    exact unused

example (b : ObjectId) :
    typedArrayLayout b .u16 true 7 2 none = .error .rangeError ∧
    typedArrayLayout b .u16 false 7 2 none = .ok ⟨b,.u16,2,none,none⟩ ∧
    typedArrayLayout b .u16 false 7 2 (some 2) = .ok (fixedTypedArray b .u16 2 2) :=
  ⟨rfl,rfl,rfl⟩

end Checks.TypedConstructors
