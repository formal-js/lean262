module

public import Ecma262.Runtime.BufferResize.Order

@[expose] public section

namespace Ecma262.Runtime.BufferResize
open ReferenceRecords
open BufferConstructors.Resize (fallback)
open BigIntAudit.Width (index)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {o : ObjectId} {r : Realm} {v recv : Value}
  {h m f : Heap} {n cap : Nat} {b : BufferSlots} {c : Cell} {e : Abrupt}

theorem guard_error :
    guard δ o n b h f (.error e) ↔
      (b.detached = true ∧ f = h ∧ e = .fault .typeError) ∨
      (b.detached = false ∧ ∃ cap, b.maxByteLength = some cap ∧
        ((n > cap ∧ f = h ∧ e = .fault .rangeError) ∨
         (n ≤ cap ∧ (hook δ o n h f (.error e) ∨
           ∃ z, hook δ o n h z (.ok false) ∧ Runs δ z (fallback o n) f (.error e))))) := by
  cases attached : b.detached
  · rw [guard,attached,ite_eq_right (by decide),DateAudit.extracted]
    simp only [Bool.false_eq_true,false_and,false_or,true_and]
    apply exists_congr
    intro cap
    apply and_congr_right
    intro _
    split
    · rename_i over
      simp [over,Nat.not_le.mpr over,ReferenceRecords.failure]
    · rename_i fits
      simp only [resize,followed_error,fits,false_and,false_or,Nat.le_of_not_gt fits,true_and]
      apply or_congr_right
      constructor
      · rintro ⟨z,done,called,next⟩
        cases done
        · exact ⟨_,called,next⟩
        · cases next.2
      · rintro ⟨z,called,next⟩
        exact ⟨z,false,called,next⟩
  · simp [guard,attached,ReferenceRecords.failure]

/-- Abrupt paths in observable order. If conversion throws there is no
slot reread. If it detaches the receiver, that wins over the range test.
A throwing host call cannot be followed by allocation. -/
theorem abrupt_iff :
    effect δ r recv v h f (.error e) ↔
      (f = h ∧ e = .fault .typeError ∧ Refused recv h) ∨
      ∃ o, Ready recv h o ∧
        (index δ r v h f (.error e) ∨
        ∃ m n b, index δ r v h m (.ok n) ∧ available m o b ∧
          ((b.detached = true ∧ f = m ∧ e = .fault .typeError) ∨
           (b.detached = false ∧ ∃ cap, b.maxByteLength = some cap ∧
             ((n > cap ∧ f = m ∧ e = .fault .rangeError) ∨
              (n ≤ cap ∧ (hook δ o n m f (.error e) ∨
                ∃ z, hook δ o n m z (.ok false) ∧ Runs δ z (fallback o n) f (.error e))))))) := by
  simp only [effect,followed_error,gate_error,gate_ok,live,reduceCtorEq,and_false,
    exists_false,false_or,Except.ok.injEq,and_assoc,guard_error]
  grind

theorem conversion_abrupt (ready : Ready recv h o) (fails : index δ r v h f (.error e)) :
    effect δ r recv v h f (.error e) :=
  abrupt_iff.mpr (.inr ⟨o,ready,.inl fails⟩)

theorem detached (ready : Ready recv h o) (converted : index δ r v h m (.ok n))
    (present : available m o b) (off : b.detached = true) :
    effect δ r recv v h m (.error (.fault .typeError)) :=
  abrupt_iff.mpr (.inr ⟨o,ready,.inr ⟨m,n,b,converted,present,.inl ⟨off,rfl,rfl⟩⟩⟩)

theorem exceeds (ready : Ready recv h o) (converted : index δ r v h m (.ok n))
    (present : available m o b) (attached : b.detached = false)
    (limit : b.maxByteLength = some cap) (over : n > cap) :
    effect δ r recv v h m (.error (.fault .rangeError)) :=
  abrupt_iff.mpr (.inr ⟨o,ready,.inr ⟨m,n,b,converted,present,
    .inr ⟨attached,cap,limit,.inl ⟨over,rfl,rfl⟩⟩⟩⟩)

end Ecma262.Runtime.BufferResize
