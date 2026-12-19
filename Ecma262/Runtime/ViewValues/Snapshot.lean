module

public import Ecma262.Runtime.ViewValues.Dispatch

@[expose] public section

namespace Ecma262.Runtime.ViewValues
open ReferenceRecords
open ViewConstructors (cache read_view)
open BufferConstructors (read_slots)
open Memory Sharing DataBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {order : Memory.Order}
  {h z final : Heap} {v : DataViewSlots} {c backing : Cell} {b : BufferSlots}
  {p : Payload} {id : Nat} {recv : Value} {args : List Value} {op : DataViewMethod}

theorem followed_exact {e : Effect α} {x : α} (eq : e h = success x z) (k : α → Effect β) :
    followed e k h = k x z := by
  have same : followed e k h = followed (success x) k z := by
    funext f out
    simp only [followed,eq]
  rw [same,followed_success]

theorem followed_abrupt {e : Effect α} {err : Abrupt}
    (eq : e h = fun f out => f = z ∧ out = .error err) (k : α → Effect β) :
    followed e k h = fun f out => f = z ∧ out = .error err := by
  funext f out
  simp [followed,eq]; grind

theorem slots_eq (live : h.objects o = some c) :
    slots o h = (match c.dataView with
      | some v => success v
      | none => failure .typeError) h := by
  have seen : objectSlot o h = success c h := by
    funext f out; simp [objectSlot,success,live]
  rw [slots,followed_exact seen]
  cases c.dataView <;> rfl

theorem branded_eq (live : h.objects o = some c) (slot : c.dataView = some v)
    (body : ObjectId → DataViewSlots → Effect α) :
    branded (.object o) body h = body o v h := by
  have ok := slots_eq live
  rw [slot] at ok
  exact followed_exact ok _

theorem wrong_object (live : h.objects o = some c) (wrong : c.dataView = none) :
    method δ r op (.object o) args h = failure .typeError h := by
  have bad := slots_eq live
  rw [wrong] at bad
  have fail {α : Type} (body : DataViewSlots → Effect α) :
      followed (slots o) body h = failure .typeError h :=
    followed_abrupt (err := .fault .typeError) (z := h) bad _
  cases op <;> simp only [method,branded,fetch,store,snapshot,fail]
  all_goals exact followed_abrupt (err := .fault .typeError) (z := h) (fail _) _

theorem wrong_primitive (prim : ∀ o, recv ≠ .object o) :
    method δ r op recv args = failure .typeError := by
  cases recv <;> first
    | exact False.elim (prim _ rfl)
    | cases op <;> simp only [method,branded,fetch,store,followed_failure]

theorem snapshot_local (live : h.objects o = some c) (slot : c.dataView = some v)
    (found : h.objects v.buffer = some backing) (data : backing.buffer = some b)
    (plain : b.growable = false) :
    snapshot δ o order h = success ⟨o,v,cache b⟩ h := by
  funext f out; apply propext
  rw [← run_snapshot,run]
  simp only [makeDataViewWithBufferWitnessRecord,Bind.bind,read_view live slot,read_slots found data]
  cases detached : b.detached with
  | true =>
    simp only [ite_true,cache,detached]
    exact ArrayInstances.done_iff
  | false =>
    simp only [Bool.false_eq_true,ite_false,arrayBufferByteLength,Bind.bind,Program.bind_assoc,
      read_slots found data,plain,detached,cache]
    exact ArrayInstances.done_iff

/-- A growable buffer contributes exactly one read to the witness.
Its order is chosen by the operation, including on subsequent faults. -/
theorem snapshot_grow (live : h.objects o = some c) (slot : c.dataView = some v)
    (available : p.Available h v.buffer) (grow : p.lengthBlock = some id) :
    snapshot δ o order h z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = emit h [lengthRead id order bs] ∧
        out = .ok ⟨o,v,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩ := by
  obtain ⟨backing,found,data⟩ := available.2
  rw [← run_snapshot,run]
  simp only [makeDataViewWithBufferWitnessRecord,Bind.bind,read_view live slot,read_slots found data,
    p.shared.2.1,Bool.false_eq_true,ite_false]
  rw [Conventions.question_iff]
  simp only [Payload.growable available grow,pure]
  constructor
  · rintro (⟨_,_,⟨bs,sz,rfl,eq⟩,done⟩|⟨_,⟨bs,sz,rfl,eq⟩,_⟩)
    · cases eq; cases done; exact ⟨_,sz,rfl,rfl⟩
    · contradiction
  · rintro ⟨bs,sz,rfl,rfl⟩; exact .inl ⟨_,_,⟨_,sz,rfl,rfl⟩,.done⟩

end Ecma262.Runtime.ViewValues
