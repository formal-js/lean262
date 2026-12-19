module

public import Ecma262.Runtime.PromiseAudit.Intrinsic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open RealmStages

variable {s t : State} {r : Realm}

private theorem wrote (ok : s.write o k v w cfg = some t) :
    t.heap.promiseRecords = s.heap.promiseRecords := by
  unfold State.write at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

private theorem setter (ok : s.setAccessor o k g setterId = some t) :
    t.heap.promiseRecords = s.heap.promiseRecords := by
  unfold State.setAccessor at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

private theorem prefixed (ok : s.prefixed r op n pre raw = some t) :
    t.heap.promiseRecords = s.heap.promiseRecords := by
  simp only [State.prefixed] at ok
  split at ok <;> cases ok
  rfl

private theorem single (ok : check r s step = some t) :
    t.heap.promiseRecords = s.heap.promiseRecords := by
  cases step with
  | allocate e =>
    simp only [check] at ok
    split at ok <;> cases ok
    cases e <;> rfl
  | put => exact wrote ok
  | method => simp only [check] at ok; have hw := wrote ok; exact hw
  | accessor o k name g set =>
    simp only [check,State.accessor,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,first,last⟩ := ok
    cases set with
    | none => exact (setter last).trans (prefixed first)
    | some code =>
      simp only [Option.bind_eq_some_iff] at last
      obtain ⟨b,second,last⟩ := last
      exact (setter last).trans ((prefixed second).trans (prefixed first))

/-- The realm installer neither consumes nor clears the addresses
used for the specification records shared between closure functions. -/
theorem frame (ok : checkAll r s steps = some t) :
    t.heap.promiseRecords = s.heap.promiseRecords := by
  induction steps generalizing s with
  | nil => cases ok; rfl
  | cons step rest ih =>
    rw [checkAll,Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,last⟩ := ok
    exact (ih last).trans (single first)

theorem space (clear : Clear t) (empty : ∀ id, t.heap.promiseRecords id = none) :
    Space t.heap ⟨t.next⟩ ⟨t.next+1⟩ ⟨t.next+2⟩ ⟨t.next+3⟩ ⟨0⟩ ⟨1⟩ := by
  refine ⟨⟨clear _ (by exact Nat.le_refl _),clear _ (Nat.le_add_right _ _),
    clear _ (Nat.le_add_right _ _),clear _ (Nat.le_add_right _ _)⟩,?_,empty _,empty _,by decide⟩
  simp only [ne_eq,ObjectId.mk.injEq]
  omega

end Ecma262.Runtime.PromiseAudit
