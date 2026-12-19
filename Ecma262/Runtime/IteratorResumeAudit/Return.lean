module

public import Ecma262.Runtime.IteratorResumeAudit.Status

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorResumeAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {r initial : Realm} {h m f : Heap} {δ : Dispatch} {obj fn id : ObjectId}
  {c : Cell} {sl : HelperSlots} {state : HelperState} {status : HelperStatus}
  {closing : Bool} {recv v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy
open Enumeration (ResultMethods publish)
open ZipAudit (Cleanup Prepared)
open PromiseAudit (Code)
open WeakConstructors (enter)

theorem completed (live : h.objects obj = some c) (present : c.helper = some sl)
    (closed : sl.status = .completed) :
    Runs dispatch h (iteratorHelper r (.object obj) closing) f out ↔
      ∃ id, h.objects id = none ∧ f = publish r h id .undefined true ∧ out = .ok (.object id) := by
  rw [method_at (fun _ _ _ _ _ => rfl) live present,action,closed]
  exact done_iff

theorem executing (live : h.objects obj = some c) (present : c.helper = some sl)
    (busy : sl.status = .executing) :
    Runs dispatch h (iteratorHelper r (.object obj) closing) f out ↔
      f = h ∧ out = .error (.fault .typeError) := by
  rw [method_at (fun _ _ _ _ _ => rfl) live present,action,busy]
  rfl

/-- A recursive call to next or return while executing is rejected
by the borrowed method's realm. No iterator method is looked up and
no helper status is changed by this failing call. -/
theorem recursive (code : Code r h fn (builtin closing))
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (busy : sl.status = .executing) :
    Runs dispatch h (call (.object fn) (.object obj) args) f out ↔
      ∃ err, h.objects err = none ∧
      f = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
      out = .error (.thrown (.object err)) := by
  have inside : (enter h r fn).objects obj = some c := live
  rw [invoke code]
  cases out with
  | ok x =>
    simp only [ArrayPublic.observe,helper_at inside present,action,busy,ReferenceRecords.failure,
      reduceCtorEq,and_false,false_and,exists_false]
  | error err =>
    simp only [ArrayPublic.observe,helper_at inside present,action,busy,ReferenceRecords.failure]
    constructor
    · rintro ⟨_,_,_,⟨rfl,eq⟩,pub,rfl⟩
      cases eq
      obtain ⟨_,free,rfl,rfl⟩ := pub
      exact ⟨_,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

theorem callback_done (code : Code r h fn (builtin closing))
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (closed : sl.status = .completed) :
    Runs dispatch h (call (.object fn) (.object obj) args) f out ↔
      ∃ id, h.objects id = none ∧ f = publish r h id .undefined true ∧ out = .ok (.object id) := by
  have inside : (enter h r fn).objects obj = some c := live
  rw [invoke code]
  cases out with
  | error e =>
    simp only [ArrayPublic.observe,helper_at inside present,action,closed,done_iff,reduceCtorEq,
      and_false,false_and,exists_false]
  | ok x =>
    simp only [ArrayPublic.observe,helper_at inside present,action,closed,done_iff]
    constructor
    · rintro ⟨_,⟨id,free,rfl,eq⟩,rfl⟩
      exact ⟨id,free,rfl,eq⟩
    · rintro ⟨id,free,rfl,eq⟩
      exact ⟨_,⟨id,free,rfl,eq⟩,rfl⟩

/-- Return before first use marks the helper completed *before* the
first return getter runs. Thus even recursive calls observe completion.
Cleanup and the final iterator result use the method's realm. -/
theorem start_return (live : h.objects obj = some c) (present : c.helper = some sl)
    (start : sl.status = .suspendedStart state) :
    Runs dispatch h (iteratorHelper r (.object obj) true) f out ↔
      let closed := set h obj c sl .completed
      (∃ m replies, Cleanup dispatch r closed (.ok ()) state.openIterators.reverse
        replies m (.ok ()) ∧ done r m f out) ∨
      (∃ err replies, Cleanup dispatch r closed (.ok ()) state.openIterators.reverse
        replies f (.error err) ∧ out = .error err) := by
  simp only [method_at (δ := dispatch) (fun _ _ _ _ _ => rfl) live present,action,start,ite_true,assign_at live]
  simp only [followed,clean,←exists_and_right]
  constructor
  · rintro (⟨m,_,_,close,last⟩|⟨_,_,close,eq⟩)
    · exact .inl ⟨_,_,close,last⟩
    · exact .inr ⟨_,_,close,eq⟩
  · rintro (⟨m,_,close,last⟩|⟨_,_,close,eq⟩)
    · exact .inl ⟨_,(),_,close,last⟩
    · exact .inr ⟨_,_,close,eq⟩

private theorem no_fault (trace : Cleanup δ r h p its answers f (.error (.fault err))) : False := by
  induction its generalizing p answers h with
  | nil =>
    cases trace with
    | nil last =>
      rcases p with (_|_|_)|_ <;> simp [Prepared] at last
  | cons _ _ ih =>
    cases trace with
    | cons _ _ tail => exact ih tail

private theorem local_close :
    localOutcome r (clean δ r state (none : Reply)) h f out ↔
      clean δ r state (none : Reply) h f out := by
  cases out with
  | ok x => rfl
  | error err =>
    constructor
    · rintro ⟨mid,raw,⟨_,trace⟩,pub⟩
      cases raw with
      | fault => exact False.elim (no_fault trace)
      | returned | thrown =>
        obtain ⟨rfl,rfl⟩ := pub
        exact ⟨_,trace⟩
    · rintro ⟨replies,trace⟩
      cases err with
      | fault => exact False.elim (no_fault trace)
      | returned | thrown => exact ⟨_,_,⟨_,trace⟩,rfl,rfl⟩

/-- After a yield, return marks the helper executing first, then
closes in reverse order in the saved closure realm. A successful close
produces a fresh result in the method realm after popping the frame.
Failure also completes the helper before propagating the exception. -/
theorem yield_return (live : h.objects obj = some c) (present : c.helper = some sl)
    (start : sl.status = .suspendedYield state) :
    Runs dispatch h (iteratorHelper r (.object obj) true) f out ↔
      ∃ mid replies answer latest,
        Cleanup dispatch sl.realm (running h obj c sl) (.ok (none : Reply))
          state.openIterators.reverse replies mid answer ∧
        mid.objects obj = some latest ∧
        let final := set {mid with contexts := h.contexts} obj latest sl .completed
        match answer with
        | .ok _ => done r final f out
        | .error e => f = final ∧ out = .error e := by
  simp only [method_at (δ := dispatch) (fun _ _ _ _ _ => rfl) live present,action,start,resume_at live]
  simp only [closure,ite_true,local_close]
  constructor
  · rintro ⟨mid,answer,⟨_,trace⟩,last⟩
    rcases answer with e|(_|⟨id,next⟩)
    · obtain ⟨_,found,more⟩ := last
      exact ⟨_,_,_,_,trace,found,more⟩
    · obtain ⟨_,found,more⟩ := last
      exact ⟨_,_,_,_,trace,found,more⟩
    · cases preserves_ok trace
  · rintro ⟨_,_,ans,_,trace,live,endStep⟩
    refine ⟨_,_,⟨_,trace⟩,?_⟩
    rcases ans with _|(_|⟨_,_⟩)
    · exact ⟨_,live,endStep⟩
    · exact ⟨_,live,endStep⟩
    · cases preserves_ok trace


end Ecma262.Runtime.IteratorResumeAudit
