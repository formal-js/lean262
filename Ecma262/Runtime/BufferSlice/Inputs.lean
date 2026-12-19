module

public import Ecma262.Runtime.BufferSlice.Shared

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks ReferenceRecords Sharing
open ArrayMoves (clamped finishAt)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h m k l z : Heap} {o target : ObjectId} {c d : Cell}
  {src dst : BufferSlots} {first last count : Nat} {start stop : Value}
  {isShared : Bool} {out : Outcome Value} {msg : Payload}

def select (δ : Dispatch) (r : Realm) (isShared : Bool) (o : ObjectId) (src : BufferSlots)
    (start stop : Value) (len : Nat) : Effect Value :=
  followed (clamped δ r start len) fun first =>
  followed (finishAt δ r stop len) fun last =>
  followed (create δ r isShared o (last-first)) fun target =>
    after δ isShared o target src first (last-first)

theorem local_begin (found : h.objects o = some c) (slot : c.buffer = some src)
    (kind : src.isShared = false) :
    Runs δ h (sliceArrayBuffer r false (.object o) start stop) z out ↔
      if src.detached then z = h ∧ out = .error (.fault .typeError)
      else select δ r false o src start stop src.byteLength h z out := by
  change run δ _ _ _ _ ↔ _
  rw [complete,effect,inspect found slot kind]
  simp only [Bool.false_eq_true,ite_false,followed_success,select]
  split <;> rfl

theorem shared_begin (live : msg.Available h o) :
    Runs δ h (sliceArrayBuffer r true (.object o) start stop) z out ↔
      ∃ base n, length δ msg h base n ∧
        select δ r true o msg.slots start stop n base z out := by
  obtain ⟨c,found,slot⟩ := live.2
  change run δ _ _ _ _ ↔ _
  rw [complete,effect,inspect found slot msg.shared.1]
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,ite_true,followed,length_eq live,
    Except.ok.injEq,reduceCtorEq,and_false,false_and,exists_false,or_false,select]
  constructor
  · rintro ⟨_,_,⟨_,observed,rfl⟩,rest⟩; exact ⟨_,_,observed,rest⟩
  · rintro ⟨_,_,observed,rest⟩; exact ⟨_,_,⟨_,observed,rfl⟩,rest⟩

theorem selected (beginAt : clamped δ r start len h m (.ok first))
    (endAt : finishAt δ r stop len m k (.ok last))
    (made : create δ r isShared o (last-first) k l (.ok target))
    (rest : after δ isShared o target src first (last-first) l z out) :
    select δ r isShared o src start stop len h z out :=
  .inl ⟨_,_,beginAt,.inl ⟨_,_,endAt,.inl ⟨_,_,made,rest⟩⟩⟩

/-- Exact ordering including non-callable @@species, exceptions in
Get, failed index conversion and abrupt construction. -/
theorem select_error :
    select δ r isShared o src start stop len h z (.error e) ↔
    clamped δ r start len h z (.error e) ∨
      ∃ m first, clamped δ r start len h m (.ok first) ∧
      (finishAt δ r stop len m z (.error e) ∨
        ∃ k last, finishAt δ r stop len m k (.ok last) ∧
        (PromiseAudit.species δ r o (BufferConstructors.ctor isShared r) k z (.error e) ∨
          ∃ before ctor,
            PromiseAudit.species δ r o (BufferConstructors.ctor isShared r) k before (.ok ctor) ∧
            (method δ ctor (.construct [.number (.ofInt (last-first : Nat))] ctor)
              before z (.error e) ∨
            ∃ afterCtor target, method δ ctor
              (.construct [.number (.ofInt (last-first : Nat))] ctor) before afterCtor (.ok target) ∧
              after δ isShared o target src first (last-first) afterCtor z (.error e)))) := by
  simp only [select,create,OperatorsAudit.followed_assoc,followed_error]

theorem requested_bound (beginAt : clamped δ r start len h m (.ok first))
    (endAt : finishAt δ r stop len m k (.ok last)) :
    first + (last-first) ≤ len ∧
      ((last-first : Nat) : Int) = max ((last : Int) - first) 0 := by
  have := ArrayMoves.clamped_le beginAt
  have := ArrayMoves.finish_le endAt
  omega

theorem reject_kind (found : h.objects target = some d) (slot : d.buffer = some dst)
    (wrong : dst.isShared ≠ isShared) :
    after δ isShared o target src first count h = failure .typeError h := by
  rw [after,BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,
    OperatorsAudit.followed_assoc]
  funext z out
  simp only [followed,objectSlot,found,Option.some.injEq,Except.ok.injEq,
    reduceCtorEq,and_false,exists_false,false_and,or_false]
  apply propext
  constructor
  · rintro ⟨mid,cell,⟨_,rfl,rfl,rfl⟩,rest⟩
    simp [slot,wrong,ReferenceRecords.failure] at rest
    obtain ⟨_,⟨rfl,rfl⟩,rfl⟩ := rest
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨_,_,⟨d,rfl,rfl,rfl⟩,?_⟩
    simp [slot,wrong,ReferenceRecords.failure]

theorem reject_local_target (found : h.objects target = some d) (slot : d.buffer = some dst)
    (kind : dst.isShared = false)
    (bad : dst.detached = true ∨ target = o ∨ dst.byteLength < count) :
    after δ false o target src first count h = failure .typeError h := by
  rw [after,inspect found slot kind]
  have invalid : (dst.detached || target == o || dst.byteLength < count) = true := by
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact or_assoc.mpr bad
  simp only [ordinary,Bool.false_eq_true,ite_false,invalid,ite_true]

theorem post_detach (found : h.objects o = some c) (slot : c.buffer = some src)
    (gone : src.detached = true) (atTarget : h.objects target = some d)
    (buffer : d.buffer = some dst) (kind : dst.isShared = false) :
    after δ false o target initial first count h = failure .typeError h := by
  rw [after,inspect atTarget buffer kind]
  simp only [Bool.false_eq_true,ite_false,ordinary]
  split
  · rfl
  · simp only [slots_read found slot,gone,ite_true]

end Ecma262.Runtime.BufferSlice
