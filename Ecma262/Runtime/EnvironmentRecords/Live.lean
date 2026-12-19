module

public import Ecma262.Runtime.EnvironmentRecords.Resolution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

abbrev Request := EnvId × JSString × Bool

/-- A direct binding or object property ends a read. Following an
indirection re-reads the target module's environment from the current
heap and forces strict mode. A missing target environment and a TDZ
are distinct branches of the algorithm, both raising ReferenceError. -/
inductive Read (δ : Dispatch) : Heap → Request → Heap → Outcome Value → Prop
  | direct (found : h.envs i = some e) (target : bindingTarget n e = .localPart d wrap)
      (initialized : d.bindings n = some ⟨kind,some v⟩) :
      Read δ h (i,n,s) h (.ok v)
  | uninitialized (found : h.envs i = some e) (target : bindingTarget n e = .localPart d wrap)
      (waiting : d.bindings n = some ⟨kind,none⟩) :
      Read δ h (i,n,s) h (.error (.fault .referenceError))
  | property (found : h.envs i = some e) (target : bindingTarget n e = .property o)
      (get : Runs δ h (objectGetBinding o n s) after out) : Read δ h (i,n,s) after out
  | absent (found : h.envs i = some e) (target : bindingTarget n e = .indirect link)
      (empty : h.moduleEnv link.targetModule = none) :
      Read δ h (i,n,s) h (.error (.fault .referenceError))
  | indirect (found : h.envs i = some e) (target : bindingTarget n e = .indirect link)
      (live : h.moduleEnv link.targetModule = some j)
      (next : Read δ h (j,link.targetName,true) after out) :
      Read δ h (i,n,s) after out

private def fetch : Request → Program (Request ⊕ Value) := fun (i,n,s) => do
  match bindingTarget n (← readEnv i) with
  | .property o => return .inr (← objectGetBinding o n s)
  | .localPart d _ =>
    let b ← required (d.bindings n)
    let some value := b.value | .raise .referenceError
    return .inr value
  | .indirect link =>
    let some target ← Program.issue (.moduleEnv link.targetModule) | .raise .referenceError
    return .inl (target,link.targetName,true)

variable {δ : Dispatch} {h after : Heap} {req : Request} {out : Outcome Value}

private def ResultOf (δ : Dispatch) (h : Heap) (req : Request) (mid : Heap) :
    Outcome (Request ⊕ Value) → Prop
  | .ok (.inr v) => Read δ h req mid (.ok v)
  | .error e => Read δ h req mid (.error e)
  | .ok (.inl next) => ∀ after out, Read δ mid next after out → Read δ h req after out

private theorem examine {result : Outcome (Request ⊕ Value)}
    (run : Runs δ h (fetch req) after result) : ResultOf δ h req after result := by
  obtain ⟨i,n,s⟩ := req
  simp only [fetch,bind,read_iff] at run
  obtain ⟨e,found,rest⟩ := run
  cases target : bindingTarget n e with
  | property o =>
    rw [target] at rest
    rcases Conventions.question_iff.mp rest with ⟨mid,v,check,tail⟩|⟨_,check,rfl⟩
    · cases tail; exact Read.property found target check
    · exact Read.property found target check
  | localPart d wrap =>
    rw [target] at rest
    obtain ⟨⟨k,value⟩,slot,tail⟩ := required_iff.mp rest
    cases value with
    | none => cases tail; exact Read.uninitialized found target slot
    | some v => cases tail; exact Read.direct found target slot
  | indirect link =>
    rw [target] at rest
    cases rest with
    | step cmd tail =>
      obtain ⟨same,rfl⟩ := evidence cmd
      rename_i mid
      subst mid
      cases live : h.moduleEnv link.targetModule with
      | none =>
        rw [live] at tail
        cases tail
        exact Read.absent found target live
      | some j =>
        rw [live] at tail
        cases tail
        exact fun _ _ next => Read.indirect found target live next

/-- No finite depth assumption or snapshot of the imported value.
Both direct and indirect record reads are characterized by the same
relation, preserving property-access effects and exceptions. -/
theorem read_value_iff :
    Runs δ h (getBindingValue i n s) after out ↔ Read δ h (i,n,s) after out := by
  change Runs δ h (Program.repeatFrom (i,n,s) fetch) after out ↔ _
  rw [Conventions.repeat_iff]
  constructor
  · exact iterate (Read δ) (fun run => examine run) (fun run => examine run)
      (fun run next => examine run _ _ next)
  · intro proof
    generalize (i,n,s) = req at proof ⊢
    induction proof with
    | direct found target initialized =>
      apply Repeats.stop
      simp only [fetch,bind,read_at found,target,initialized]
      exact .step .resolve .done
    | uninitialized found target waiting =>
      apply Repeats.abrupt
      simp only [fetch,bind,read_at found,target,waiting]
      exact .step .resolve .done
    | property found target get =>
      rename_i result _
      cases result with
      | ok v =>
        apply Repeats.stop
        simp only [fetch,bind,read_at found,target]
        exact get.bind_normal .done
      | error err =>
        apply Repeats.abrupt
        simp only [fetch,bind,read_at found,target]
        exact get.bind_abrupt
    | absent found target empty =>
      apply Repeats.abrupt
      simp only [fetch,bind,read_at found,target]
      refine .step .moduleEnv ?_
      simp only [empty]
      exact .done
    | indirect found target live _ ih =>
      refine .more ?_ ih
      simp only [fetch,bind,read_at found,target]
      refine .step .moduleEnv ?_
      simp only [live]
      exact .done

theorem import_target {m : ModuleEnv} (link : m.imports name = some dest) :
    bindingTarget name (.module m) = .indirect dest := by simp [bindingTarget,link]

theorem read_import {m : ModuleEnv} (record : h.envs i = some (.module m))
    (imported : m.imports name = some link)
    (available : h.moduleEnv link.targetModule = some j) :
    Runs δ h (getBindingValue i name true) after out ↔
      Runs δ h (getBindingValue j link.targetName true) after out := by
  rw [read_value_iff,read_value_iff]
  have target := import_target imported
  refine ⟨?_,Read.indirect record target available⟩
  intro proof
  cases proof <;> grind

end Ecma262.Runtime.EnvironmentRecords
