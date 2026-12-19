import Ecma262.Runtime.Generator
import Ecma262.Runtime.Control

namespace Checks.Generator
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h : Heap} {g : ObjectId} {ctx : ExecutionContext}
    {base : Cell} (r : Realm) (v : Value)

def cell (base : Cell) (state : GeneratorState) : Cell :=
  {base with generatorSlots := some {asynchronous := false,state}}

theorem rejects_reentry (found : h.objects g = some (cell base .executing))
    (method : GeneratorMethod) :
    Runs δ h (generatorMethod r method (.object g) v) h (.error (.fault .typeError)) := by
  cases method <;> exact .step (.read found) .done

theorem throw_before_start (found : h.objects g = some (cell base .suspendedStart)) :
    Runs δ h (generatorMethod r .throwValue (.object g) v)
      ((h.set g (cell base .completed)).storeFrame g none) (.error (.thrown v)) := by
  exact .step (.read found) (.step (.read found) (.step .resolve
    (.step (.write found) (.step .discardGenerator .done))))

theorem no_revival (found : h.objects g = some (cell base .completed)) :
    Runs δ h (generatorMethod r .throwValue (.object g) v) h (.error (.thrown v)) :=
  .step (.read found) .done

theorem save_does_not_run (body : Statement) (stack : h.contexts = ctx :: rest)
    (fresh : h.generators g = none) :
    let active := {ctx with generator := some g}
    Runs δ h (generatorStart g body)
      ({h with contexts := active :: rest}.storeFrame g (some ⟨active,fun _ => body⟩)) (.ok ()) := by
  intro active
  refine .step .contexts ?_
  simp only [Program.bind, stack]
  exact .step .replaceContexts (.saveGenerator fresh .done)

/-- Resuming by return bypasses catch. The finally clause can itself yield,
in which case the original return must survive a second suspension. -/
def protectedBody (first second : ObjectId) : Statement :=
  tryStatement r
    (do let _ ← Program.issue (.yieldValue (.object first)); return .normal none)
    (some (fun _ => .done (.returnValue .null)))
    (some (do let _ ← Program.issue (.yieldValue (.object second)); return .normal none))

theorem return_through_finally (first second : ObjectId) :
    ∃ k₁ k₂, Suspends δ h (protectedBody r first second) h (.yielding (.object first)) k₁ ∧
      Suspends δ h (k₁ (.error (.returned v))) h (.yielding (.object second)) k₂ ∧
      (∀ x, k₂ (.ok x) = .done (.returnValue v)) ∧
      (∀ e, k₂ (.error (.thrown e)) = .done (.throw e)) := by
  refine ⟨_,_,.yielded,.yielded,?_,?_⟩ <;> intro <;> rfl

theorem catch_then_finally (first second : ObjectId) :
    ∃ k₁ k₂, Suspends δ h (protectedBody r first second) h (.yielding (.object first)) k₁ ∧
      Suspends δ h (k₁ (.error (.thrown v))) h (.yielding (.object second)) k₂ ∧
      (∀ x, k₂ (.ok x) = .done (.returnValue .null)) := by
  refine ⟨_,_,.yielded,.yielded,?_⟩
  intro
  rfl

theorem resume_and_yield (result : ObjectId)
    (found : h.objects g = some (cell base .suspendedYield))
    (k : Outcome Value → Program Completion)
    (saved : h.generators g = some ⟨ctx,fun _ => .step (.yieldValue (.object result)) k⟩) :
    let executing := h.set g (cell base .executing)
    let paused := (executing.beginGenerator g ctx).pauseGenerator g h.contexts ⟨ctx,k⟩ (.yielding (.object result))
    Runs δ h (generatorResume r (.object g) v)
      (paused.set g (cell base .suspendedYield)) (.ok (.object result)) := by
  intro executing paused
  refine .step (.read found) (.step (.read found) (.step .resolve (.step (.write found) ?_)))
  refine .step (.generatorPause saved .yielded rfl) ?_
  have live := h.get_set g (cell base .executing)
  exact .step (.read live) (.step .resolve (.step (.write live) .done))

end Checks.Generator
