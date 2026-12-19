import Ecma262.Runtime.Instances

namespace Checks.Instances
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Instances
variable {δ : Dispatch} {h k : Heap} {r : Realm} {o target proto : ObjectId}

theorem boxed_nan (fresh : h.objects o = none) :
    let c := wrapper r.numberProto (.number .nan)
    Runs δ h (toObject r (.number .nan)) (h.set o c) (.ok o) ∧
    Runs δ (h.set o c) (thisNumberValue (.object o)) (h.set o c) (.ok .nan) :=
  ⟨.step (.alloc fresh) .done,.step (.read (Heap.get_set ..)) .done⟩

theorem no_error_brand_by_inheritance (kind : ErrorKind) :
    let forged := ordinaryWithSlots (some (r.errorProto kind)) []
    Runs δ (h.set o forged) (isError (.object o)) (h.set o forged) (.ok false) ∧
    ObjectProto.builtinTag forged false = lit "Object" :=
  ⟨.step (.read (Heap.get_set ..)) .done,rfl⟩

theorem extra_slots (newTarget : ObjectId) (slots : List String)
    (chosen : Runs δ h (getPrototypeFromConstructor r newTarget Realm.objectProto) k (.ok proto))
    (fresh : k.objects o = none) (requested : RequiredSlot) (present : requested.name ∈ slots) :
    let result := k.set o (ordinaryWithSlots (some proto) slots)
    Runs δ h (ordinaryCreateFromConstructor r newTarget Realm.objectProto slots) result (.ok o) ∧
    Runs δ result (requireInternalSlot (.object o) requested) result (.ok ()) := by
  intro result
  exact ⟨constructor_iff.mpr ⟨_,_,chosen,fresh,rfl⟩,
    require_present δ result (Heap.get_set ..) (requested_slot _ _ present _)⟩

def reserved (k : Heap) (o proto : ObjectId) :=
  k.set o (ordinaryWithSlots (some proto) (bufferSlotNames false true))

def populated (k : Heap) (o proto : ObjectId) (n : Nat) :=
  (reserved k o proto).set o
    {ordinaryWithSlots (some proto) ["ArrayBufferMaxByteLength"] with
      buffer := some {data := some (.localBytes (List.replicate n 0)),byteLength := n}}

/-- The second allocation test observes the initial block and the
as-yet undefined maximum. Failing this test leaves that precise heap. -/
theorem second_reservation {n cap : Nat} (size : n < 2^53) (limit : n ≤ cap)
    (chosen : Runs δ h (getPrototypeFromConstructor r target Realm.arrayBufferProto) k (.ok proto))
    (fresh : k.objects o = none)
    (space : δ.host.canAllocate (reserved k o proto) n false = true)
    (exhausted : δ.host.canAllocate (populated k o proto n) cap false = false) :
    Runs δ h (allocateArrayBuffer r target n (some cap)) (populated k o proto n)
      (.error (.fault .rangeError)) := by
  have created : Runs δ h
      (ordinaryCreateFromConstructor r target Realm.arrayBufferProto (bufferSlotNames false true))
      (reserved k o proto) (.ok o) := constructor_iff.mpr ⟨_,_,chosen,fresh,rfl⟩
  have reservedOk : Runs δ (reserved k o proto) (createByteDataBlock n)
      (reserved k o proto) (.ok (.localBytes (List.replicate n 0))) := by
    simp only [createByteDataBlock,ge_iff_le,Nat.not_le.mpr size,ite_false]
    refine .step .canAllocate ?_
    rw [space]
    exact .done
  have fails : Runs δ (populated k o proto n) (reserveBytes cap false)
      (populated k o proto n) (.error (.fault .rangeError)) := by
    refine .step .canAllocate ?_
    rw [exhausted]
    exact .done
  have filled : Runs δ (reserved k o proto)
      (initializeBuffer o {data := some (.localBytes (List.replicate n 0)),byteLength := n}
        (bufferSlotNames false false)) (populated k o proto n) (.ok ()) :=
    .step (.read (Heap.get_set ..)) (.step (.write (Heap.get_set ..)) .done)
  simp only [allocateArrayBuffer,Option.any,decide_eq_false (Nat.not_lt.mpr limit),Bool.false_eq_true,ite_false]
  apply Runs.bind_normal created
  apply Runs.bind_normal reservedOk
  apply Runs.bind_normal filled
  apply Runs.bind_abrupt fails

end Checks.Instances
