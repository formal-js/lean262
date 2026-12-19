import Ecma262.Runtime.ReflectAudit

namespace Checks.ReflectAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ReflectAudit
open Ecma262.Runtime.WeakConstructors (Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o p fn err : ObjectId}

theorem all_methods (installed : Installed r h) (fresh : h.objects err = none) :
    ∀ op ∈ methods, Public (ecmaDispatch r) r h op []
      (typeError r h err) (.error (.thrown (.object err))) :=
  fun op _ => installed.omitted fresh op

theorem invalid_and_fixed (installed : Installed r h)
    (free : h.objects o = none) (room : h.objects err = none) (ne : err ≠ o) :
    let state := h.set o (lock (key "x") .null)
    Public (ecmaDispatch r) r state .get [.object o,.string (lit "x")] state (.ok .null) ∧
    Public (ecmaDispatch r) r state .has [.object o,.string (lit "x")] state (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r state .deleteProperty [.object o,.string (lit "x")] state
      (.ok (.boolean false)) ∧
    Public (ecmaDispatch r) r state .set [.object o,.string (lit "x"),.boolean true] state
      (.ok (.boolean false)) ∧
    Public (ecmaDispatch r) r state .setPrototypeOf [.object o,.undefined]
      (typeError r state err) (.error (.thrown (.object err))) := by
  intro state
  have more := installed.fresh free (lock (key "x") .null)
  have current : state.objects o = some (lock (key "x") .null) := Heap.get_set ..
  have space : state.objects err = none := (Heap.get_other _ _ _ _ ne).trans room
  obtain ⟨remove,put⟩ := more.fixed_data current (.boolean true)
  exact ⟨more.get_data current,more.present current,remove,put,
    more.bad_proto space o .undefined (by decide) (by decide)⟩

theorem symbol_receiver (installed : Installed r h)
    (free : h.objects o = none) (room : h.objects p = none) (ne : p ≠ o) (value : Value) :
    let state := (h.set o blank).set p blank
    let k := Key.sym r.tagSymbol
    Public (ecmaDispatch r) r state .set [.object o,keyValue k,value,.object p]
      (state.set p (updated k value)) (.ok (.boolean true)) ∧
    (state.set p (updated k value)).objects o = some blank ∧
    Public (ecmaDispatch r) r state .set [.object o,keyValue k,value,.undefined]
      state (.ok (.boolean false)) := by
  intro state k
  have openSpace : (h.set o blank).objects p = none := (Heap.get_other _ _ _ _ ne).trans room
  have current : Installed r state := (installed.fresh free blank).fresh openSpace blank
  have target : state.objects o = some blank := (Heap.get_other _ _ _ _ ne.symm).trans (Heap.get_set ..)
  obtain ⟨_,yes,no⟩ := current.set_receiver target (Heap.get_set ..) k value
  exact ⟨yes,(Heap.get_other _ _ _ _ ne.symm).trans target,no⟩

def mixed (r : Realm) :=
  ((Ordinary.create none).put (.sym r.tagSymbol) ⟨.data .null false,false,false⟩).put
    (key "7") ⟨.data .undefined true,true,true⟩

theorem keys_sorted (installed : Installed r h) (found : h.objects o = some (plain (mixed r)))
    (free : h.objects p = none) :
    Public (ecmaDispatch r) r h .ownKeys [.object o]
      (ContainerIterators.pairHeap r h p (.string (lit "7")) (.symbol r.tagSymbol)) (.ok (.object p)) ∧
    StandardConstructors.Array.Contents r.arrayProto 2 [.string (lit "7"),.symbol r.tagSymbol]
      (ContainerIterators.pairCell r (.string (lit "7")) (.symbol r.tagSymbol)) :=
  installed.keys (k := key "7") (l := .sym r.tagSymbol) found (by
    simp [mixed,Ordinary.ownPropertyKeys,Ordinary.put,Ordinary.create,
      show Ordinary.arrayIndex (key "7") = some 7 by decide +kernel,
      show Ordinary.arrayIndex (.sym r.tagSymbol) = none from rfl,
      show key "7" ≠ .sym r.tagSymbol by intro bad; cases bad]
    simp [key,show Ordinary.arrayIndex (.str (lit "7")) = some 7 by decide +kernel]) free

theorem successful_apply (installed : Installed r h) (free : h.objects o = none) (recv : Value) :
    let state := h.set o (StandardConstructors.Generic.inserted (.object r.reflectObject))
    ∃ fn, Link r state .getPrototypeOf fn ∧ Public (ecmaDispatch r) r state .apply [.object fn,recv,.object o]
      state (.ok (.object r.objectProto)) := by
  intro state
  have more : Installed r state := installed.fresh free _
  obtain ⟨id,link⟩ := more.methods .getPrototypeOf
  exact ⟨id,link,more.apply_one link (Heap.get_set ..) recv⟩

theorem key_effect (installed : Installed r h) (entry : Order.Pop r h fn)
    (free : h.objects o = none) (room : h.objects err = none) (ne : err ≠ o) :
    let state := h.set o (plain (Order.hooked r fn))
    let after := state.set o (Order.mark (Order.hooked r fn))
    Public (ecmaDispatch r) r state .defineProperty [.null,.object o,.null]
      (typeError r state err) (.error (.thrown (.object err))) ∧
    Public (ecmaDispatch r) r state .defineProperty [.object o,.object o,.null]
      (typeError r after err) (.error (.thrown (.object err))) ∧
    (typeError r state err).objects o ≠ (typeError r after err).objects o := by
  intro state after
  have live : Installed r state := installed.fresh free _
  have same : state.objects fn = h.objects fn := Heap.get_other _ _ _ _ (Entry.fresh_ne entry free)
  have pop : Order.Pop r state fn := Entry.after entry same
  have space : state.objects err = none := (Heap.get_other _ _ _ _ ne).trans room
  exact (Order.define_order live pop (Heap.get_set ..) space).2.2.2

theorem revoked_all (installed : Installed r h) (target : h.objects o = some revoked)
    (items : h.objects p = some (StandardConstructors.Generic.inserted .null))
    (attrs : h.objects a = some blank) (free : h.objects err = none) :
    ∀ op ∈ methods, Public (ecmaDispatch r) r h op (revokedArgs o p a op)
      (typeError r h err) (.error (.thrown (.object err))) :=
  fun op _ => installed.revoked target items attrs free op

end Checks.ReflectAudit
