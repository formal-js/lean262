module

public import Ecma262.Runtime.IteratorResumeAudit.Closure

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
open ZipAudit (Prepared Cleanup close_iff)

variable {its : List IteratorRecord} {answers : List ZipAudit.Reply}

/-- At a suspended yield the language input is ReturnCompletion(undefined).
The runtime carries an exhaustion marker in the normal arm of its
internal result. Reinstate the return completion, keeping any failures. -/
def abruptReturn : Outcome α → Outcome Value
  | .ok _ => .error (.returned .undefined)
  | .error e => .error e

private theorem decision (p : Outcome α) (answer : ZipAudit.Reply) :
    IteratorRecord.closeDecision (abruptReturn p) answer =
      abruptReturn (IteratorRecord.closeDecision p answer) := by
  rcases p with (_|_|_)|_ <;> rcases answer with _|(_|(_|_|_|_|_|_|_|_)) <;> rfl

private theorem change_incoming (p : Outcome α) :
    Prepared r h (abruptReturn p) m out ↔
      ∃ q, Prepared r h p m q ∧ out = abruptReturn q := by
  rcases p with (_|_|_)|_
  all_goals simp [Prepared,abruptReturn,and_assoc,←exists_and_right]
  rw [exists_comm]
  simp

/-- Same positions, same lookup and call effects, and exactly the
same intermediate heaps even when a fault must acquire an identity.
This justifies using a normal exhaustion marker during close. -/
theorem completion_iff (p : Outcome α) :
    Cleanup δ r h (abruptReturn p) its answers f out ↔
      ∃ q, Cleanup δ r h p its answers f q ∧ out = abruptReturn q := by
  induction its generalizing h p answers with
  | nil =>
    constructor
    · intro run
      cases run with
      | nil last =>
        obtain ⟨_,prep,eq⟩ := (change_incoming _).mp last
        exact ⟨_,.nil prep,eq⟩
    · rintro ⟨q,run,rfl⟩
      cases run with
      | nil last => exact .nil ((change_incoming p).mpr ⟨_,last,rfl⟩)
  | cons it rest ih =>
    constructor
    · intro run
      cases run with
      | cons start head tail =>
        obtain ⟨q,prepare,rfl⟩ := (change_incoming _).mp start
        rw [decision] at tail
        obtain ⟨_,next,eq⟩ := (ih _).mp tail
        exact ⟨_,.cons prepare head next,eq⟩
    · rintro ⟨q,run,rfl⟩
      cases run with
      | cons start head tail =>
        refine .cons ((change_incoming p).mpr ⟨_,start,rfl⟩) head ?_
        rw [decision]
        exact (ih _).mpr ⟨_,tail,rfl⟩

theorem return_close :
    Runs δ h (iteratorCloseAll r state.openIterators (.error (.returned .undefined))) f out ↔
      ∃ q, Runs δ h (runHelperClosure r state true) f q ∧ out = abruptReturn q := by
  change Runs δ h (iteratorCloseAll r state.openIterators
    (abruptReturn (.ok (none : Reply)))) f out ↔ _
  rw [close_iff]
  simp only [completion_iff]
  change _ ↔ ∃ q, Runs δ h (iteratorCloseAll r state.openIterators (.ok (none : Reply))) f q ∧ _
  simp only [close_iff,←exists_and_right]
  rw [exists_comm]

/-- The flatMap continuation closes the inner before the outer, even
when both records designate the same ECMAScript object. -/
theorem nested {a b : IteratorRecord} {mapper : Value} {index : Number} :
    Runs δ h (runHelperClosure r (.lazy (.flatMap a mapper index (some b))) true) f out ↔
    ∃ first second, Cleanup δ r h (.ok (none : Reply)) [b,a] [first,second] f out := by
  change Runs δ h (iteratorCloseAll r [a,b] (.ok (none : Reply))) f out ↔ _
  rw [close_iff]
  constructor
  · rintro ⟨replies,steps⟩
    have len : replies.length = 2 := steps.length
    rcases replies with _|⟨x,_|⟨y,_|⟨z,tail⟩⟩⟩ <;> try contradiction
    exact ⟨x,y,steps⟩
  · rintro ⟨x,y,steps⟩
    exact ⟨[x,y],steps⟩

theorem no_open (noneOpen : state.openIterators = []) :
    Runs δ h (runHelperClosure r state true) f out ↔ f = h ∧ out = .ok none := by
  change Runs δ h (iteratorCloseAll r state.openIterators (.ok (none : Reply))) f out ↔ _
  rw [noneOpen]
  exact EnvironmentRecords.finish_iff


private theorem prepare_ok {incoming : Outcome α} (prep : Prepared r h incoming m (.ok x)) :
    incoming = .ok x := by
  rcases incoming with (_|_|_)|_ <;> simp [Prepared] at prep <;> exact congrArg _ prep.2.symm

private theorem decision_ok {incoming : Outcome α} {a : ZipAudit.Reply}
    (eq : IteratorRecord.closeDecision incoming a = .ok x) : incoming = .ok x := by
  rcases incoming with (_|_|_)|_ <;> rcases a with _|(_|(_|_|_|_|_|_|_|_)) <;>
    first | exact eq | contradiction

theorem preserves_ok {incoming : Outcome α}
    (trace : Cleanup δ r h incoming its answers f (.ok x)) : incoming = .ok x := by
  induction its generalizing h incoming answers with
  | nil =>
    cases trace with
    | nil last => exact prepare_ok last
  | cons it rest ih =>
    cases trace with
    | cons start head tail =>
      have eq := decision_ok (ih tail)
      cases eq
      exact prepare_ok start

theorem clean_ok (closed : clean δ r state a h f (.ok b)) : a = b := by
  obtain ⟨_,trace⟩ := closed
  exact Except.ok.inj (preserves_ok trace)


end Ecma262.Runtime.IteratorResumeAudit
