module

public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.MathMethods
public import Ecma262.Runtime.Errors
public import Ecma262.SumProof.Accumulator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SumProof

open Conventions

/-- The exact effectful operations of IteratorStepValue as used by
Math.sumPrecise. The returned record is immaterial on exit and unchanged
on the successful path that consumes a value. -/
def readNext (r : Realm) (it : IteratorRecord) : Program (Option Value) := do
  let .object obj ← call it.nextMethod (.object it.iterator) [] | .raise .typeError
  if ← iteratorComplete r obj then return none
  return some (← iteratorValue obj)

private theorem expand {p : Program α} {k : Outcome α → Program β} {f : α → Program β}
    (good : ∀ a, k (.ok a) = f a)
    (bad : ∀ e, k (.error e) = .fail e) :
    Program.bind p.capture k = Program.bind p f := by
  have eq : k = continueWith f := by
    funext a
    cases a with
    | ok x => exact good x
    | error e => exact bad e
  rw [eq,expand_question]

theorem take_value (r : Realm) (it : IteratorRecord) :
    it.takeValue r = readNext r it := by
  simp only [IteratorRecord.takeValue,IteratorRecord.stepValue,IteratorRecord.step,
    IteratorRecord.next,readNext,Option.toList_none,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]
  apply expand
  · intro v
    cases v <;> try rfl
    rename_i obj
    have bind_pure {α β : Type} (a : α) (k : α → Program β) : Program.bind (pure a) k = k a := rfl
    simp only [bind_pure,Program.bind_assoc]
    apply expand
    · intro done
      cases done
      · simp only [bind_pure,Program.bind_assoc]
        exact expand (fun _ => rfl) (fun _ => rfl)
      · rfl
    · intro e; rfl
  · intro e; rfl

/-- IteratorClose steps before testing the pending throw completion.
Looking up return can run arbitrary getters and the call can itself throw. -/
def cleanup (r : Realm) (it : IteratorRecord) : Program (Option Value) := do
  let recv := Value.object it.iterator
  let some f ← getMethod r recv (key "return") | return none
  return some (← call (.object f) recv)

variable {δ : Dispatch} {h h' : Heap}

theorem captured_iff (p : Program α) (out : Outcome (Outcome α)) :
    Runs δ h p.capture h' out ↔ ∃ result, out = .ok result ∧ Runs δ h p h' result := by
  constructor
  · intro run
    induction p generalizing h with
    | endWith x => cases run; exact ⟨_,rfl,.done⟩
    | step cmd next ih =>
      cases run with
      | step effect rest =>
        obtain ⟨_,rfl,tail⟩ := ih _ _ rest
        exact ⟨_,rfl,.step effect tail⟩
    | saveGenerator g ctx task next _ ih =>
      cases run with
      | saveGenerator fresh rest =>
        obtain ⟨_,rfl,tail⟩ := ih _ _ rest
        exact ⟨_,rfl,.saveGenerator fresh tail⟩
    | startAsync ctx cap task next _ ih =>
      cases run with
      | startAsync start rest =>
        obtain ⟨_,rfl,tail⟩ := ih _ _ rest
        exact ⟨_,rfl,.startAsync start tail⟩
    | loop state body next _ ih =>
      cases run with
      | loop steps rest =>
        obtain ⟨_,rfl,tail⟩ := ih _ _ rest
        exact ⟨_,rfl,.loop steps tail⟩
  · rintro ⟨_,rfl,run⟩
    exact run.capture

/-- All cleanup effects happen. Regardless of the return value or
exception during lookup or invocation, the original throw is propagated. -/
theorem close_iff (r : Realm) (it : IteratorRecord) (v : Value) (out : Outcome α) :
    Runs δ h (it.close r (.error (.thrown v))) h' out ↔
      out = .error (.thrown v) ∧ ∃ result, Runs δ h (cleanup r it) h' result := by
  change Runs δ h (Program.bind (cleanup r it).capture (fun _ => .fail (.thrown v))) h' out ↔ _
  constructor
  · intro run
    obtain ⟨mid,answer,action,tail⟩ := steps_iff.mp run
    obtain ⟨result,rfl,actual⟩ := (captured_iff _ _).mp action
    cases tail
    exact ⟨rfl,_,actual⟩
  · rintro ⟨rfl,result,action⟩
    exact action.capture.bind_normal .done

/-- The error has the normal native error slots and realm prototype, and
the freshly allocated cell is in the heap used to look up return. -/
theorem allocation (r : Realm) (it : IteratorRecord) (err : Fault) :
    closeWithError (α := α) r it err =
      Program.bind (alloc (errorCell (r.errorProto (.native err))))
        (fun obj => it.close r (.error (.thrown (.object obj)))) := rfl

private def AllocationPost (h : Heap) : {α : Type} → Command α → Heap → Outcome α → Prop
  | _,.newObject cell,h',out =>
    ∃ obj, h.objects obj = none ∧ h' = h.set obj cell ∧ out = .ok obj
  | _,_,_,_ => True

private theorem allocation_post {op : Command α} (cmd : Executes δ h op h' out) :
    AllocationPost h op h' out := by
  cases cmd <;> first | exact True.intro | exact ⟨_,by assumption,rfl,rfl⟩

theorem close_error_iff (r : Realm) (it : IteratorRecord) (err : Fault) (out : Outcome α) :
    Runs δ h (closeWithError r it err) h' out ↔
      ∃ obj, h.objects obj = none ∧ out = .error (.thrown (.object obj)) ∧
        ∃ answer, Runs δ (h.set obj (errorCell (r.errorProto (.native err))))
          (cleanup r it) h' answer := by
  rw [allocation]
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      have post := allocation_post cmd
      simp only [AllocationPost] at post
      obtain ⟨obj,fresh,rfl,rfl⟩ := post
      exact ⟨_,fresh,(close_iff _ _ _ _).mp rest⟩
  · rintro ⟨obj,fresh,eq,answer⟩
    exact .step (.alloc fresh) ((close_iff _ _ _ _).mpr ⟨eq,answer⟩)

end Ecma262.Runtime.SumProof
