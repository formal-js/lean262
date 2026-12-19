module

public import Ecma262.Runtime.BufferTransfer.Move

@[expose] public section

namespace Ecma262.Runtime.BufferTransfer
open BufferConstructors ReferenceRecords StandardObjects
open TemplateAudit (Exact)
open WeakConstructors (Entry enter)
open Memory (Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h m z : Heap} {o t p fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv len : Value} {args : List Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {n i cap : Nat} {limit : Option Nat}
    {keep : Bool} {xs : Bytes} {err : Abrupt}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- Complete outcome relation after conversion on a live, unkeyed
source. Failure retains the allocation heap and does not detach.
Success uses the post-conversion bytes for the copy. -/
def moved (δ : Dispatch) (r : Realm) (o : ObjectId) (c : Cell) (b : BufferSlots)
    (xs : Bytes) (n : Nat) (limit : Option Nat) : Effect ObjectId := fun h z out =>
  (∃ t, h.objects t = none ∧ Limits δ h t r.arrayBufferProto n limit ∧
    z = finish h o t r.arrayBufferProto c b xs n limit ∧ out = .ok t) ∨
  (∃ e, allocated δ r n limit h z (.error e) ∧ out = .error e)

theorem move_iff (ok : Intrinsic r h) (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (openKey : b.detachKey = none) :
    Runs dispatch h (move r o keep n) z out ↔
    moved dispatch r o c b xs n (capacity keep b) h z out := by
  rw [after_read found slot,ite_eq_right (by simp [openKey,BufferSlots.detached,data]),
    Conventions.question_iff]
  constructor
  · rintro (⟨_,target,allocation,copy⟩ | ⟨e,bad,rfl⟩)
    · obtain ⟨start,proto,getter,free,room,rfl⟩ := local_iff.mp allocation
      obtain ⟨rfl,eq⟩ := (ok.read _ _).mp getter
      cases eq
      have ne : o ≠ target := by rintro rfl; rw [found] at free; contradiction
      exact .inl ⟨target,free,room,(commit_exact found slot data size openKey ne _ _).mp copy⟩
    · exact .inr ⟨_,ok.allocation.mp bad,rfl⟩
  · rintro (⟨target,free,room,rfl,rfl⟩ | ⟨e,bad,rfl⟩)
    · have ne : o ≠ target := by rintro rfl; rw [found] at free; contradiction
      exact .inl ⟨_,target,local_success ok.read.run free room,
        (commit_exact found slot data size openKey ne).run⟩
    · exact .inr ⟨e,ok.allocation.mpr bad,rfl⟩

theorem normal (ok : Intrinsic r h) (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length) :
    Runs dispatch h (move r o keep n) z (.ok t) ↔
      b.detachKey = none ∧ h.objects t = none ∧ Limits dispatch h t r.arrayBufferProto n (capacity keep b) ∧
      z = finish h o t r.arrayBufferProto c b xs n (capacity keep b) := by
  cases present : b.detachKey with
  | some key => simp [after_read found slot,present]
  | none =>
    rw [move_iff ok found slot data size present]
    constructor
    · rintro (⟨_,free,room,done,eq⟩|⟨_,_,eq⟩) <;> cases eq
      exact ⟨rfl,free,room,done⟩
    · rintro ⟨_,free,room,done⟩
      exact .inl ⟨_,free,room,done,rfl⟩

/-- A refusal can happen at only three points. Even when a fresh
identity has already been reserved, an existing object is unaffected. -/
theorem refusal (present : h.objects o = some c)
    (denied : allocated δ r n limit h z (.error err)) :
    err = .fault .rangeError ∧ z.objects o = some c ∧ z.detachments o = h.detachments o ∧
      (z = h ∨ ∃ t, h.objects t = none ∧
        (z = h.set t (blank r.arrayBufferProto false limit) ∨
         z = staged h t r.arrayBufferProto n limit)) := by
  unfold allocated at denied
  split at denied
  · obtain ⟨rfl,eq⟩ := denied
    cases eq
    exact ⟨rfl,present,rfl,.inl rfl⟩
  obtain ⟨t,free,stage⟩ := denied
  have ne : o ≠ t := by rintro rfl; rw [present] at free; contradiction
  dsimp only at stage
  split at stage
  · split at stage
    · obtain ⟨rfl,eq⟩ := stage
      cases eq
      exact ⟨rfl,by simp [staged,Heap.set,ne,present],by simp [staged,Heap.set,ne],
        .inr ⟨t,free,.inr rfl⟩⟩
    · cases stage.2
  · obtain ⟨rfl,eq⟩ := stage
    cases eq
    exact ⟨rfl,(Heap.get_other _ _ _ _ ne).trans present,by simp [Heap.set,ne],
      .inr ⟨t,free,.inl rfl⟩⟩

theorem error (ok : Intrinsic r h) (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length) :
    Runs dispatch h (move r o keep n) z (.error err) ↔
    if b.detachKey.isSome then z = h ∧ err = .fault .typeError
    else allocated dispatch r n (capacity keep b) h z (.error err) := by
  cases present : b.detachKey with
  | some key => simp [after_read found slot,present]
  | none => simp [move_iff ok found slot data size present,moved]

end Ecma262.Runtime.BufferTransfer
