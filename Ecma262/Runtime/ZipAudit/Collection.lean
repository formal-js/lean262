module

public import Ecma262.Runtime.ZipAudit.Abrupt

@[expose] public section

namespace Ecma262.Runtime.ZipAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Acquisition trace for the complete unkeyed input. The acquired
prefix grows in the same order in which the members were obtained. -/
inductive Inputs (δ : Dispatch) (r : Realm) (outer : IteratorRecord) :
    Heap → List IteratorRecord → Heap → Outcome (List IteratorRecord) → Prop where
  | endOfInput (done : Runs δ h (outer.takeValue r) f (.ok none)) : Inputs δ r outer h its f (.ok its)
  | item (take : Runs δ h (outer.takeValue r) a (.ok (some v)))
      (flatten : Runs δ a (getIteratorFlattenable r v false) b (.ok it))
      (tail : Inputs δ r outer b (its ++ [it]) f out) : Inputs δ r outer h its f out
  | inputError (failure : Failed δ r h (outer.takeValue r) its.reverse f e) :
      Inputs δ r outer h its f (.error e)
  | memberError (take : Runs δ h (outer.takeValue r) a (.ok (some v)))
      (failure : Failed δ r a (getIteratorFlattenable r v false) (its.reverse ++ [outer]) f e) :
      Inputs δ r outer h its f (.error e)

variable {δ : Dispatch} {h final : Heap} {r : Realm} {outer : IteratorRecord}
    {its : List IteratorRecord} {out : Outcome (List IteratorRecord)}

/-- No bound on the number of acquisitions. An infinite outer iterable
has no successful finite trace unless it eventually finishes. -/
theorem inputs_iff :
    Runs δ h (Program.repeatFrom its (acquire r outer)) final out ↔
      Inputs δ r outer h its final out := by
  rw [Conventions.repeat_iff]
  constructor
  · intro run
    refine EnvironmentRecords.iterate (Inputs δ r outer) ?_ ?_ ?_ run
    · intro h final state v step
      obtain ⟨mid,next,head,tail⟩ := normal_iff.mp step
      cases next
      · cases tail; exact .endOfInput (guard_normal.mp head)
      · obtain ⟨_,_,_,last⟩ := normal_iff.mp tail
        cases last
    · intro h final state e step
      rcases (acquire_error outer).mp step with input|⟨_,_,take,fail⟩
      · exact .inputError input
      · exact .memberError take fail
    · intro h mid final state next value step rest
      obtain ⟨a,reply,head,tail⟩ := normal_iff.mp step
      cases reply with
      | none => cases tail
      | some v =>
        obtain ⟨_,_,flatten,last⟩ := normal_iff.mp tail
        cases last
        exact .item (guard_normal.mp head) (guard_normal.mp flatten) rest
  · intro run
    induction run with
    | endOfInput done => exact .stop (Runs.bind_normal (guard_normal.mpr done) .done)
    | item take flatten _ ih =>
      refine .more ?_ ih
      apply Runs.bind_normal (guard_normal.mpr take)
      exact Runs.bind_normal (guard_normal.mpr flatten) .done
    | inputError failure => exact .abrupt ((acquire_error outer).mpr (.inl failure))
    | memberError take failure =>
      exact .abrupt ((acquire_error outer).mpr (.inr ⟨_,_,take,failure⟩))

theorem unkeyed_iff (input : Value) :
    Runs δ h (Zip.inputs r input) final out ↔
    (∃ mid outer, Runs δ h (getSyncIterator r input) mid (.ok outer) ∧
      Inputs δ r outer mid [] final out) ∨
    (∃ e, Runs δ h (getSyncIterator r input) final (.error e) ∧ out = .error e) := by
  change Runs δ h (Program.bind (getSyncIterator r input) fun o =>
    Program.repeatFrom [] (acquire r o)) final out ↔ _
  simp only [Conventions.question_iff,inputs_iff]

/-- Classify return completions in reverse execution order. A present
return method yielding a primitive is itself a TypeError. -/
def firstFailure : List Reply → Option Abrupt
  | [] => none
  | .error e :: _ => some e
  | .ok none :: rest | .ok (some (.object _)) :: rest => firstFailure rest
  | .ok (some _) :: _ => some (.fault .typeError)

/-- If each return getter or method completes with a value or throw,
the first such failure wins when cleanup starts with a normal return.
The trace still includes every later getter and method. -/
theorem normal_priority (v : α) (replies : List Reply)
    (ordinary : ∀ e, .error e ∈ replies → Throw e) :
    replies.foldl IteratorRecord.closeDecision (.ok v) =
      match firstFailure replies with
      | some e => .error e
      | none => .ok v := by
  induction replies with
  | nil => rfl
  | cons head rest ih =>
    have more := ih (fun e m => ordinary e (.tail _ m))
    cases head with
    | error e => exact protected_throw (ordinary e (.head _)) rest
    | ok item =>
      cases item with
      | none => exact more
      | some x =>
        cases x <;> first | exact more | exact protected_throw (e := .fault .typeError) (by trivial) rest

/-- First failure priority for the real cleanup program, including the
allocation split when a return method gives a non-object result. -/
theorem actual_priority {v : α} {replies : List Reply} {out : Outcome α}
    (steps : Cleanup δ r h (.ok v) its replies final out)
    (ordinary : ∀ e, .error e ∈ replies → Throw e) :
    Realized δ r h (.ok v) its replies final out
      (match firstFailure replies with
       | some e => .error e
       | none => .ok v) := by
  have priority := steps.realized
  rw [normal_priority v replies ordinary] at priority
  exact priority

end Ecma262.Runtime.ZipAudit
