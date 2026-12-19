module

public import Ecma262.Runtime.TypedCallbacks.Static
public import Ecma262.Runtime.TypedIndex.Fixed
public import Ecma262.Runtime.ArrayCallbacks.Sparse

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

namespace Concrete
open TypedConstructors
open WeakConstructors (Entry enter)
open BufferConstructors (localSlots)
open StandardConstructors.Generic (asReceiver readOwn sized)
open DestructuringAudit.Fresh (data)
variable {b : ObjectId} {access : SharedAccess}

def input : Value := .number (.ofInt 257)

def source (r : Realm) : Cell :=
  let c := sized 1 false
  {c with base := (c.base.put (key "0") (data input)).put (.sym r.iteratorSymbol) (data .undefined)}

def after (r : Realm) (h : Heap) (t b : ObjectId) :=
  (finished h r .u8 t b 1).set b (localBuffer r .u8 1 [1])

theorem validConstructor (sub : Record r h .u8) :
    constructor (.object (r.typedConstructor .u8)) h h (.ok (r.typedConstructor .u8)) := by
  obtain ⟨c,live,_,_,_,yes,_⟩ := sub.constructor
  exact .inl ⟨_,true,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,rfl,congrArg Except.ok yes.symm⟩,rfl,rfl⟩

theorem create_one (sub : Record r h .u8) (buffers : BufferConstructors.Record r h false access)
    (free : h.objects t = none) (space : h.objects b = none) (ne : t ≠ b) :
    create (ecmaDispatch r) (r.typedConstructor .u8) 1 h (finished h r .u8 t b 1) (.ok t) := by
  let w : TypedWitness := ⟨t,fixedTypedArray b .u8 0 1,some 1⟩
  let last := finished h r .u8 t b 1
  have validate : Runs (ecmaDispatch r) last (validateTypedArray (.object t) .sc) last (.ok w) := by
    change run _ _ _ _ _
    rw [TypedIndex.run_validate]
    exact (TypedIndex.fixed_validate (view := fixedTypedArray b .u8 0 1)
      (b := localSlots 1 none) (finished_view h r .u8 t b 1) rfl
      (finished_buffer h r .u8 t b 1 ne) rfl rfl).mpr ⟨rfl,rfl⟩
  unfold create run typedArrayCreateFromConstructor
  apply Runs.bind_normal (sub.construct_sized buffers (Sized.number _ (n := 1) (by decide) [])
    free space ne (by decide))
  apply Runs.bind_normal validate
  have ok : (numericLess (.bigint w.length) (.number (.ofInt (1 : Nat))) == some true) = false := by
    change (numericLess (.bigint 1) (.number (.ofInt 1)) == some true) = false
    decide +kernel
  simp only [ok,Bool.false_eq_true,ite_false]
  exact .done

theorem convert (ne : t ≠ b) :
    store (ecmaDispatch r) r t 0 input (finished h r .u8 t b 1)
      (after r h t b) (.ok ()) := by
  have fresh : Zeroed (finished h r .u8 t b 1) r .u8 t b 1 :=
    ⟨ne,finished_view ..,finished_buffer _ _ _ _ _ _ ne,by decide⟩
  have put := fresh.localBuffer.write (δ := ecmaDispatch r) (x := .ofInt 0) (i := 0)
    (num := .number (.ofInt 257)) (by decide +kernel) (by decide) rfl r
  exact put

theorem of_one (sub : Record r h .u8) (buffers : BufferConstructors.Record r h false access)
    (free : h.objects t = none) (space : h.objects b = none) (ne : t ≠ b) :
    ofItems (ecmaDispatch r) r (.object (r.typedConstructor .u8)) [input] h
      (after r h t b) (.ok (.object t)) := by
  refine .inl ⟨_,_,validConstructor sub,.inl ⟨_,_,create_one sub buffers free space ne,?_⟩⟩
  simp only [emit_cons]
  exact .inl ⟨_,_,convert ne,rfl,rfl⟩

theorem source_get (found : h.objects o = some (source r)) :
    Runs (ecmaDispatch r) h (get o (key "0")) h (.ok input) := by
  apply readOwn (w := true) (e := true) (config := true) found rfl rfl
  rfl

theorem from_one (sub : Record r h .u8) (buffers : BufferConstructors.Record r h false access)
    (free : h.objects t = none) (space : h.objects b = none) (ne : t ≠ b)
    (found : h.objects o = some (source r)) :
    fromSource (ecmaDispatch r) r (.object (r.typedConstructor .u8)) (.object o)
      .undefined .undefined h (after r h t b) (.ok (.object t)) := by
  have read : Runs (ecmaDispatch r) h (get o (.sym r.iteratorSymbol)) h (.ok .undefined) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl (by simp [source,Ordinary.put,data])
  have method : ArgumentAudit.syncMethod (ecmaDispatch r) r (.object o) h h (.ok none) :=
    .inl ⟨_,o,⟨rfl,rfl⟩,.inl ⟨_,.undefined,Conventions.method_iff.mp read,rfl,rfl⟩⟩
  have like : ArrayPublic.receiver (ecmaDispatch r) r (.object o) h h (.ok (o,1)) := by
    rw [← ArrayPublic.run_receiver]
    exact asReceiver (n := 1) (w := false) found rfl rfl rfl (by decide) r
  have live := preserved free space found r .u8 1
  refine .inl ⟨_,_,validConstructor sub,.inl ⟨_,(),⟨rfl,rfl⟩,.inl ⟨_,none,method,
    .inl ⟨_,_,like,.inl ⟨_,_,create_one sub buffers free space ne,?_⟩⟩⟩⟩⟩
  exact .inl ⟨_,_,⟨rfl,_,rfl,ArrayCallbacks.Sparse.zero⟩,.inl
    ⟨_,input,Conventions.method_iff.mp (source_get live),.inl
    ⟨_,input,⟨rfl,rfl⟩,.inl ⟨_,_,convert ne,rfl,rfl⟩⟩⟩⟩

private theorem contexts (sub : Record r h .u8)
    (buffers : BufferConstructors.Record r h false access) (fn : ObjectId) :
    Record r (enter h r fn) .u8 ∧ BufferConstructors.Record r (enter h r fn) false access := by
  have member : ∀ {base k raw n code}, BufferConstructors.Member r h base k raw n code →
      BufferConstructors.Member r (enter h r fn) base k raw n code := by
    rintro _ _ _ _ _ ⟨id,name,prop,label,entry⟩
    exact ⟨id,name,prop,label,Entry.after entry rfl⟩
  exact ⟨⟨sub.constructor,sub.global,sub.forward,sub.backward,sub.ordinary,sub.ctorBytes,sub.protoBytes⟩,
    ⟨Entry.after buffers.constructor rfl,buffers.global,buffers.forward,buffers.backward,
      buffers.tag,buffers.ordinary,member buffers.species,fun eq => member (buffers.isView eq),
      fun row yes => member (buffers.methods row yes)⟩⟩

/-- Both inherited calls build a fresh one-element Uint8Array, converting
257 to byte 1. The source is an ordinary array-like object with an
undefined @@iterator. Neither call assumes construction as a premise. -/
theorem inherited (ins : Abstract r h) (sub : Record r h .u8)
    (buffers : BufferConstructors.Record r h false access) (pass : unshadowed r h = true)
    (free : h.objects t = none) (space : h.objects b = none) (ne : t ≠ b)
    (found : h.objects o = some (source r)) :
    let ctor := r.typedConstructor .u8
    let done := after r h t b
    Runs (ecmaDispatch r) h (staticCall ctor .fromSource (.object ctor) [.object o]) done
      (.ok (.object t)) ∧
    Runs (ecmaDispatch r) h (staticCall ctor .ofItems (.object ctor) [input]) done
      (.ok (.object t)) ∧
    Local done r .u8 t b 1 [1] := by
  obtain ⟨f,_,fromFn⟩ := Static.inherited (caller := r) (opts := {}) (host := {}) (policy := none)
    ins sub pass .fromSource [.object o]
  obtain ⟨g,_,ofFn⟩ := Static.inherited (caller := r) (opts := {}) (host := {}) (policy := none)
    ins sub pass .ofItems [input]
  obtain ⟨s1,b1⟩ := contexts sub buffers f
  obtain ⟨s2,b2⟩ := contexts sub buffers g
  exact ⟨(fromFn _ _).mpr ⟨_,from_one s1 b1 free space ne found,rfl⟩,
    (ofFn _ _).mpr ⟨_,of_one s2 b2 free space ne,rfl⟩,
    ne,(Heap.get_other _ _ _ _ ne).trans (finished_view ..),Heap.get_set ..,rfl⟩

end Concrete
end Ecma262.Runtime.TypedCallbacks
