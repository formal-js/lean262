module

public import Ecma262.Runtime.ArgumentAudit.Iterator

@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open ReferenceRecords

/-- The draft's repeat loop appends in encounter order. An abrupt
IteratorStepValue exits directly, with no IteratorClose or further
next calls, even after an arbitrary number of elements. -/
inductive Collect (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    List Value → Heap → Heap → Outcome (List Value) → Prop
  | done (last : stepValue δ r it h final (.ok none)) :
      Collect δ r it values h final (.ok values)
  | error (failed : stepValue δ r it h final (.error err)) :
      Collect δ r it values h final (.error err)
  | yield (first : stepValue δ r it h mid (.ok (some value)))
      (rest : Collect δ r it (values ++ [value]) mid final out) :
      Collect δ r it values h final out

def gather (it : IteratorRecord) (r : Realm) (rev : List Value) :
    Program (List Value ⊕ List Value) := do
  match ← it.takeValue r with
  | none => return .inr rev.reverse
  | some x => return .inl (x :: rev)

variable {δ : Dispatch} {r : Realm} {h final : Heap} {it : IteratorRecord}

theorem gather_run (rev : List Value) :
    run δ (gather it r rev) = followed (stepValue δ r it) fun
      | none => success (.inr rev.reverse)
      | some x => success (.inl (x :: rev)) := by
  simp only [gather,Bind.bind,pure,run_bind,run_take]
  congr 1; funext elem
  cases elem <;> exact run_done _

theorem repeat_iff :
    Repeats δ h rev (gather it r) final out ↔ Collect δ r it rev.reverse h final out := by
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun h rev final out =>
      Collect δ r it rev.reverse h final out) ?_ ?_ ?_ steps
    · intro before after prior values step
      change run δ _ _ _ _ at step
      rw [gather_run,followed_ok] at step
      obtain ⟨_,_|v,first,rfl,eq⟩ := step
      · cases eq; exact .done first
      · cases eq
    · intro before after prior err step
      change run δ _ _ _ _ at step
      rw [gather_run,followed_error] at step
      rcases step with failed|⟨_,_|_,_,_,bad⟩
      · exact .error failed
      · contradiction
      · contradiction
    · intro before mid after prior next result step ih
      change run δ _ _ _ _ at step
      rw [gather_run,followed_ok] at step
      obtain ⟨_,_|v,first,rfl,eq⟩ := step
      · cases eq
      · cases eq; rw [List.reverse_cons] at ih
        exact .yield first ih
  · intro collected
    suffices all : ∀ {vals before after result}, Collect δ r it vals before after result →
        Repeats δ before vals.reverse (gather it r) after result by
      simpa using all collected
    intro vals before after result proof
    induction proof with
    | done step =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [gather_run,followed_ok]
      exact ⟨_,_,step,rfl,by simp⟩
    | error step =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [gather_run,followed_error]
      exact .inl step
    | yield step _ ih =>
      rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at ih
      refine Repeats.more ?_ ih
      change run δ _ _ _ _
      rw [gather_run,followed_ok]
      exact ⟨_,_,step,rfl,rfl⟩

theorem run_list (it : IteratorRecord) :
    run δ (it.toList r) = Collect δ r it [] := by
  funext h final out
  apply propext
  change Runs δ h (Program.repeatFrom [] (gather it r)) final out ↔ _
  exact Conventions.repeat_iff.trans repeat_iff

theorem followed_assoc (p : Effect α) (k : α → Effect β) (f : β → Effect γ) :
    followed (followed p k) f = followed p (fun x => followed (k x) f) := ReferenceRecords.followed_followed p k f

theorem followed_done (p : Effect α) : followed p success = p := by
  funext h final out
  apply propext
  constructor
  · rintro (⟨_,_,run,rfl,rfl⟩|⟨_,run,rfl⟩) <;> exact run
  · intro proof
    cases out with
    | ok x => exact .inl ⟨_,_,proof,rfl,rfl⟩
    | error err => exact .inr ⟨_,proof,rfl⟩

/-- Collecting to a separate list and appending it has exactly the same
normal and abrupt executions as appending to an existing prefix. -/
theorem collect_append (left right : List Value) :
    followed (Collect δ r it right) (fun values => success (left ++ values)) =
      Collect δ r it (left ++ right) := by
  funext h final out
  apply propext
  constructor
  · intro proof
    suffices aux : ∀ {h final values result}, Collect δ r it values h final result →
        Collect δ r it (left ++ values) h final
          (match result with | .ok vs => .ok (left ++ vs) | .error e => .error e) by
      rcases proof with ⟨_,_,first,rfl,rfl⟩|⟨_,first,rfl⟩ <;> exact aux first
    intro h final values result run
    induction run with
    | done step => exact .done step
    | error step => exact .error step
    | yield step _ ih => rw [← List.append_assoc] at ih; exact .yield step ih
  · intro run
    generalize eq : left ++ right = values at run
    induction run generalizing right with
    | done step => exact .inl ⟨_,_,.done step,rfl,congrArg Except.ok eq.symm⟩
    | error step => exact .inr ⟨_,.error step,rfl⟩
    | @yield _ _ v _ _ _ step _ ih =>
      subst_vars
      rcases ih (right := right ++ [v]) (by rw [List.append_assoc]) with
        ⟨_,_,next,rfl,rfl⟩|⟨_,next,rfl⟩
      · exact .inl ⟨_,_,.yield step next,rfl,rfl⟩
      · exact .inr ⟨_,.yield step next,rfl⟩

end Ecma262.Runtime.ArgumentAudit
