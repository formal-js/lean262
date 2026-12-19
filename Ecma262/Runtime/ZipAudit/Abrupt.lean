module

public import Ecma262.Runtime.ZipAudit.Finish

@[expose] public section

namespace Ecma262.Runtime.ZipAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {δ : Dispatch} {h mid final : Heap} {its : List IteratorRecord}
    {x : α} {e : Abrupt} {work : Program α}

theorem guard_normal :
    Runs δ h (ifAbruptCloseIterators r its work) final (.ok x) ↔
      Runs δ h work final (.ok x) := by
  constructor
  · intro run
    obtain ⟨mid,reply,head,tail⟩ := inspect_iff.mp run
    cases reply with
    | ok => cases tail; exact head
    | error => cases close_normal tail
  · intro run
    exact (guard_iff its work).mpr (.inl ⟨_,run,rfl⟩)

def Failed (δ : Dispatch) (r : Realm) (h : Heap) (work : Program α)
    (reverseOrder : List IteratorRecord) (final : Heap) (e : Abrupt) : Prop :=
  ∃ mid initial replies, Runs δ h work mid (.error initial) ∧
    Cleanup δ r mid (.error initial : Outcome α) reverseOrder replies final (.error e)

theorem guard_error :
    Runs δ h (ifAbruptCloseIterators r its work) final (.error e) ↔
      Failed δ r h work its.reverse final e := by
  rw [guard_iff,or_iff_right]
  · rfl
  · rintro ⟨_,_,eq⟩; contradiction

/-- The two abrupt exits of the outer repeat have different cleanup
obligations. A failed step never closes its own source. A failed
flattening closes the source *after* all previously acquired inputs. -/
theorem acquire_error (outer : IteratorRecord) :
    Runs δ h (acquire r outer its) final (.error e) ↔
      Failed δ r h (outer.takeValue r) its.reverse final e ∨
      ∃ mid item, Runs δ h (outer.takeValue r) mid (.ok (some item)) ∧
        Failed δ r mid (getIteratorFlattenable r item false) (its.reverse ++ [outer]) final e := by
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨mid,item,head,tail⟩|⟨err,run,eq⟩
    · cases item with
      | none => cases tail
      | some item =>
        rcases Conventions.question_iff.mp tail with ⟨_,_,_,last⟩|⟨err,run,eq⟩
        · cases last
        · cases eq
          refine .inr ⟨mid,item,guard_normal.mp head,?_⟩
          simpa only [List.reverse_cons] using guard_error.mp run
    · cases eq; exact .inl (guard_error.mp run)
  · rintro (failed|⟨mid,item,head,failed⟩)
    · exact Runs.bind_abrupt (guard_error.mpr failed)
    · have getIt : Runs δ mid
          (ifAbruptCloseIterators r (outer :: its) (getIteratorFlattenable r item false))
          final (.error e) := guard_error.mpr (by simpa only [List.reverse_cons] using failed)
      apply Runs.bind_normal (guard_normal.mpr head)
      exact Runs.bind_abrupt getIt

/-- A failure on a key descriptor cannot read that key, nor can the
undefined-value branch attempt flattening. These are actual program
equations guarded by the preceding run, with no heap purity assumptions. -/
theorem descriptor_failure (o : ObjectId) (k : Key) (keys selected : List Key)
    (failed : Failed δ r h (invoke o (.own k)) its.reverse final e) :
    Runs δ h (select r o selected its (k :: keys)) final (.error e) := by
  rw [select]
  exact Runs.bind_abrupt (guard_error.mpr failed)

theorem undefined_member {o : ObjectId} {k : Key} {desc : Option Property} {mid' : Heap}
    {keys selected : List Key} {out : Outcome (List Key × List IteratorRecord)}
    (own : Runs δ h (invoke o (.own k)) mid (.ok desc))
    (enumerable : desc.any Property.enumerable = true)
    (value : Runs δ mid (get o k) mid' (.ok .undefined))
    (tail : Runs δ mid' (select r o selected its keys) final out) :
    Runs δ h (select r o selected its (k :: keys)) final out := by
  rw [select]
  apply Runs.bind_normal (guard_normal.mpr own)
  rw [ite_eq_left enumerable]
  apply Runs.bind_normal (guard_normal.mpr value)
  exact tail

end Ecma262.Runtime.ZipAudit
