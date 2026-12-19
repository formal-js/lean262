import Ecma262.Runtime.DataView

namespace Checks.DataView
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096

theorem methods_complete (op : DataViewMethod) :
    op ∈ DataViewMethod.methods ++ DataViewMethod.getters := by
  cases op with
  | get t | set t => cases t <;> decide
  | _ => decide

theorem no_clamped (t : ViewElement) : t.type ≠ .clamped := by cases t <;> decide

theorem detached_access (o : ObjectId) (v : DataViewSlots) (index : Nat) (t : Buffer.Element) :
    let w := DataViewWitness.mk o v none
    w.byteLength = 0 ∧ w.byteOffset = 0 ∧ checkedViewIndex w index t = .error .typeError :=
  ⟨rfl,rfl,rfl⟩

theorem fixed_past_end (o buf : ObjectId) (start size n : Nat) (h : n < start + size) :
    let w := DataViewWitness.mk o ⟨buf,start,some size⟩ (some n)
    w.outOfBounds = true ∧ w.byteLength = 0 ∧ w.byteOffset = 0 := by
  intro w
  have bad : w.outOfBounds = true := by simp [w,DataViewWitness.outOfBounds,h]
  simp [DataViewWitness.byteLength,DataViewWitness.byteOffset,bad]

theorem tracking_to_end (o buf : ObjectId) (start n : Nat) (h : start ≤ n) :
    let w := DataViewWitness.mk o ⟨buf,start,none⟩ (some n)
    w.outOfBounds = false ∧ w.byteLength = n - start ∧ w.byteOffset = start := by
  intro w
  have ok : w.outOfBounds = false := by simp [w,DataViewWitness.outOfBounds,h]
  simp [DataViewWitness.byteLength,DataViewWitness.byteOffset,ok]
  exact ⟨rfl,rfl⟩

theorem access_within_buffer (o buf : ObjectId) (start n index address : Nat)
    (size : Option Nat) (t : Buffer.Element)
    (ok : checkedViewIndex ⟨o,⟨buf,start,size⟩,some n⟩ index t = .ok address) :
    address = start + index ∧ address + t.size ≤ n := by
  cases size <;>
    simp [checkedViewIndex,DataViewWitness.outOfBounds,getViewByteLength] at ok <;>
    (repeat' split at ok) <;> simp_all <;> omega

theorem without_new (r : Realm) (args : List Value) :
    dataViewConstructor r none args = .raise .typeError := rfl

def view (buf : ObjectId) : Cell :=
  {base := Ordinary.create none,dataView := some ⟨buf,1,some 2⟩}

def backing : Cell :=
  {base := Ordinary.create none,buffer := some {data := some (.localBytes [9,1,2]),byteLength := 3}}

theorem get_uint16_endian (δ : Dispatch) (h : Heap) (r : Realm) (o buf : ObjectId)
    (found : h.objects o = some (view buf)) (data : h.objects buf = some backing)
    (little : Bool) :
    Runs δ h (dataViewMethod r (.get .u16) (.object o) [.undefined,.boolean little]) h
      (.ok (.number (Number.ofInt (if little then 513 else 258)))) := by
  refine .step (.read found) (.step (.read found) ?_)
  refine .step (.read data) (.step .resolve ?_)
  refine .step (.read data) (.step .resolve ?_)
  refine .step (.read data) (.step .resolve (.step .resolve ?_))
  cases little <;> exact .done

theorem number_cannot_write_bigint (δ : Dispatch) (h : Heap) (r : Realm) (o buf : ObjectId)
    (found : h.objects o = some (view buf)) :
    Runs δ h (dataViewMethod r (.set .i64) (.object o) [.undefined,.number .one]) h
      (.error (.fault .typeError)) :=
  .step (.read found) .done

end Checks.DataView
