module

public import Ecma262.Runtime.ComparisonAudit.Membership

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open ReferenceRecords

/-- A finite prototype search. Exotic [[GetPrototypeOf]] methods may
change the heap, revisit a previous identity, or complete abruptly. -/
inductive Chain (δ : Dispatch) (target : ObjectId) :
    ObjectId → Effect Bool where
  | abrupt (step : method δ o .getProto h f (.error err)) :
      Chain δ target o h f (.error err)
  | miss (step : method δ o .getProto h f (.ok none)) :
      Chain δ target o h f (.ok false)
  | hit (step : method δ o .getProto h f (.ok (some target))) :
      Chain δ target o h f (.ok true)
  | through (step : method δ o .getProto h m (.ok (some p))) (different : p ≠ target)
      (rest : Chain δ target p m f out) : Chain δ target o h f out

variable {δ : Dispatch} {h f : Heap} {o target : ObjectId} {out : Outcome Bool}

private def step (target o : ObjectId) : Program (ObjectId ⊕ Bool) := do
  match ← invoke o .getProto with
  | none => return .inr false
  | some p => return if p = target then .inr true else .inl p

private def check (target : ObjectId) : Option ObjectId → ObjectId ⊕ Bool
  | none => .inr false
  | some p => if p = target then .inr true else .inl p

private theorem advanced {result} :
    Runs δ h (step target o) f (.ok result) ↔
      ∃ p, method δ o .getProto h f (.ok p) ∧ result = check target p := by
  change run δ _ _ _ _ ↔ _
  have actions : run δ (step target o) =
      followed (method δ o .getProto) (fun p => success (check target p)) := by
    simp only [step,Bind.bind,run_bind,run_invoke]
    congr 1
    funext p
    cases p <;> exact run_done _
  rw [actions,followed_ok]
  simp [success]; grind

private theorem failed {err} :
    Runs δ h (step target o) f (.error err) ↔
      method δ o .getProto h f (.error err) := by
  change run δ _ _ _ _ ↔ _
  simp only [step,Bind.bind,run_bind,run_invoke,followed_error]
  apply or_iff_left_of_imp
  rintro ⟨m,p,_,bad⟩
  cases p <;> simp [pure,run_done,success] at bad

theorem run_chain (o target : ObjectId) :
    run δ (prototypeContains o target) = Chain δ target o := by
  funext h f out
  apply propext
  change Runs δ h (Program.repeatFrom o (step target)) f out ↔ _
  rw [Conventions.repeat_iff]
  constructor
  · intro it
    refine EnvironmentRecords.iterate (fun h o f out => Chain δ target o h f out) ?_
      (fun thrown => .abrupt (failed.mp thrown)) ?_ it
    · intro h f o b done
      obtain ⟨_|p,read,eq⟩ := advanced.mp done
      · cases eq; exact .miss read
      · by_cases e : p = target
        · subst p; simp [check] at eq; subst b; exact .hit read
        · simp [check,e] at eq
    · intro h m f o p out more rest
      obtain ⟨_|q,read,eq⟩ := advanced.mp more
      · cases eq
      · by_cases e : q = target
        · simp [check,e] at eq
        · simp [check,e] at eq; subst p; exact .through read e rest
  · intro chain
    induction chain with
    | abrupt read => exact .abrupt (failed.mpr read)
    | miss read => exact .stop (advanced.mpr ⟨_,read,rfl⟩)
    | hit read => exact .stop (advanced.mpr ⟨_,read,by simp [check]⟩)
    | through read different _ ih =>
      exact .more (advanced.mpr ⟨_,read,by simp [check,different]⟩) ih

end Ecma262.Runtime.ComparisonAudit
