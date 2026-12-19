module

public import Ecma262.Runtime.WeakContinuity.Extended.Commands
public import Ecma262.Runtime.Recording

@[expose] public section

namespace Ecma262.Runtime.TypedAllocationAudit
open WeakContinuity.Extended
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}
    {o i : ObjectId} {es : List Event}

/-- Includes the allocation of an intrinsic at an explicitly reserved
identity. Updating a previously occupied cell never counts as creation. -/
def created : Event → Option ObjectId
  | .replace id none _ => some id
  | _ => none

variable {s t : State}

theorem present (run : Replay δ s es t) (used : s.objects o ≠ none) :
    t.objects o ≠ none ∧ o ∉ es.filterMap created := by
  induction run with
  | nil => exact ⟨used,List.not_mem_nil⟩
  | @cons s event rest _ ok _ ih =>
    have keep : (applyEvent δ s event).objects o ≠ none := by
      cases event with
      | replace id => by_cases same : o = id <;> simp [applyEvent,same,used]
      | _ => exact used
    obtain ⟨live,absent⟩ := ih keep
    refine ⟨live,fun mem => ?_⟩
    rw [List.filterMap_cons] at mem
    cases event with
    | replace id old cell =>
      cases old with
      | some => exact absent mem
      | none =>
        rcases List.mem_cons.mp mem with rfl|later
        · exact used ok
        · exact absent later
    | _ => exact absent mem

theorem inserted (run : Replay δ s es t) (mem : o ∈ es.filterMap created) :
    s.objects o = none ∧ t.objects o ≠ none := by
  refine ⟨Classical.byContradiction (fun used => (present run used).2 mem),?_⟩
  induction run with
  | nil => cases mem
  | @cons s event rest _ _ more ih =>
    cases event with
    | replace id old =>
      cases old with
      | some => exact ih mem
      | none =>
        rcases List.mem_cons.mp mem with rfl|later
        · exact (present more (by simp [applyEvent])).1
        · exact ih later
    | _ => exact ih mem

theorem new_iff (run : Replay δ s es t) :
    o ∈ es.filterMap created ↔ s.objects o = none ∧ t.objects o ≠ none := by
  refine ⟨inserted run,?_⟩
  rintro ⟨old,now⟩
  induction run with
  | nil => contradiction
  | @cons s event rest _ ok _ ih =>
    cases event with
    | replace id prev =>
      by_cases same : o = id
      · subst id
        change s.objects o = prev at ok
        rw [← ok,old]
        exact List.mem_cons_self
      · have mem := ih (by simp [applyEvent,same,old]) now
        cases prev
        · exact List.mem_cons_of_mem _ mem
        · exact mem
    | _ => exact ih old now

/-- The whole nested run has a single allocation order. This rules
out identity reuse through nested callbacks, including a callback
which exits abruptly, writes arbitrary cells, or starts async work. -/
theorem unique (run : Replay δ s es t) : (es.filterMap created).Nodup := by
  induction run with
  | nil => exact .nil
  | @cons s event rest _ _ more ih =>
    cases event with
    | replace id prev =>
      cases prev
      · exact List.nodup_cons.mpr ⟨(present more (o := id) (by simp [applyEvent])).2,ih⟩
      · exact ih
    | _ => exact ih

theorem retained (run : Runs δ h p f out) (before : h.objects o ≠ none) :
    f.objects o ≠ none := by
  obtain ⟨es,log⟩ := Recording.record @emit run
  exact (present (replay log) before).1

theorem fresh (run : Runs δ h p f out) (after : f.objects o = none) :
    h.objects o = none :=
  Classical.byContradiction fun before => retained run before after

theorem allocation_history (run : Runs δ h p f out) :
    ∃ es, Recording.Runs @emit δ h p f out es ∧ (es.filterMap created).Nodup ∧
      ∀ id, id ∈ es.filterMap created ↔ h.objects id = none ∧ f.objects id ≠ none := by
  obtain ⟨es,log⟩ := Recording.record @emit run
  exact ⟨es,log,unique (replay log),fun _ => new_iff (replay log)⟩

end Ecma262.Runtime.TypedAllocationAudit
