module

public import Ecma262.Runtime.BindingDomain

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- A specification reference to a record is its stable identity. Updating
that record affects no other record, including children sharing its outer. -/
def store (h : Heap) (id : EnvId) (e : Environment) : Heap :=
  {h with envs := fun i => if i = id then some e else h.envs i, envsBounded := h.envsBounded.update id e}

@[simp] theorem at_store {id : EnvId} : (store h id e).envs id = some e := by simp [store]

theorem elsewhere {id : EnvId} (other : j ≠ id) : (store h id e).envs j = h.envs j := by
  simp [store,other]

theorem replace (h : Heap) (id : EnvId) (e e' : Environment) :
    store (store h id e) id e' = store h id e' := by
  unfold store
  congr 1
  funext i
  by_cases same : i = id <;> simp [same]

/-- Inversions for the shared store operations. In particular an
unavailable record is not an unresolvable name and a missing asserted
slot cannot be turned into a JavaScript exception. -/
def Evidence (h after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .readEnv id, out => ∃ e, h.envs id = some e ∧ after = h ∧ out = .ok e
  | _, .writeEnv id e, out => (∃ x, h.envs id = some x) ∧ after = store h id e ∧ out = .ok ()
  | _, .newEnv e, out => ∃ id, h.envs id = none ∧ after = store h id e ∧ out = .ok id
  | _, .newGlobalEnv id g, out => h.envs id = none ∧ after = store h id (.global g) ∧ out = .ok ()
  | _, .read fn, out => ∃ cell, h.objects fn = some cell ∧ after = h ∧ out = .ok cell
  | _, .moduleEnv m, out => after = h ∧ out = .ok (h.moduleEnv m)
  | _, .contexts, out => after = h ∧ out = .ok h.contexts
  | _, .resolve value, out => ∃ x, value = some x ∧ after = h ∧ out = .ok x
  | _, _, _ => True

variable {δ : Dispatch} {h after : Heap} {id : EnvId} {e : Environment}

theorem evidence {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd after out) :
    Evidence h after cmd out := by
  cases step <;> try exact True.intro
  case readEnv ok => exact ⟨_,ok,rfl,rfl⟩
  case writeEnv ok => exact ⟨⟨_,ok⟩,rfl,rfl⟩
  case newEnv ok => exact ⟨_,ok,rfl,rfl⟩
  case newGlobalEnv ok => exact ⟨ok,rfl,rfl⟩
  case read ok => exact ⟨_,ok,rfl,rfl⟩
  case contexts => exact ⟨rfl,rfl⟩
  case moduleEnv => exact ⟨rfl,rfl⟩
  case resolve => exact ⟨_,rfl,rfl,rfl⟩

theorem issued {cmd : Command α} {out : Outcome α}
    (run : Runs δ h (Program.issue cmd) after out) : Evidence h after cmd out := by
  cases run with
  | step cmd tail => cases tail; exact evidence cmd

theorem fresh_iff :
    Runs δ h (newEnv e) after out ↔
      ∃ i, h.envs i = none ∧ after = store h i e ∧ out = .ok i := by
  refine ⟨fun r => issued r,?_⟩
  rintro ⟨i,free,rfl,rfl⟩
  exact .step (.newEnv free) .done

theorem write_iff (present : h.envs id = some old) :
    Runs δ h (writeEnv id e) after out ↔ after = store h id e ∧ out = .ok () := by
  refine ⟨fun r => (issued r).2,?_⟩
  rintro ⟨rfl,rfl⟩
  exact .step (.writeEnv present) .done

theorem read_iff {k : Environment → Program α} {out : Outcome α} :
    Runs δ h (Program.bind (readEnv id) k) after out ↔
      ∃ e, h.envs id = some e ∧ Runs δ h (k e) after out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨e,present,rfl,rfl⟩ := evidence cmd
      exact ⟨e,present,rest⟩
  · rintro ⟨e,present,rest⟩
    exact .step (.readEnv present) rest

theorem read_at {k : Environment → Program α} {out : Outcome α} (present : h.envs id = some e) :
    Runs δ h (Program.bind (readEnv id) k) after out ↔ Runs δ h (k e) after out := by
  simp [read_iff,present]

theorem context_iff {k : ExecutionContext → Program α} {out : Outcome α} :
    Runs δ h (Program.bind currentContext k) after out ↔
      ∃ ctx, h.contexts.head? = some ctx ∧ Runs δ h (k ctx) after out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := evidence cmd
      cases rest with
      | step readCtx tail =>
        obtain ⟨ctx,found,rfl,rfl⟩ := evidence readCtx
        exact ⟨ctx,found,tail⟩
  · rintro ⟨ctx,found,rest⟩
    refine .step .contexts ?_
    change Runs δ h (Program.bind (required h.contexts.head?) k) _ _
    rw [found]
    exact .step .resolve rest

theorem required_iff {slot : Option α} {k : α → Program β} {out : Outcome β} :
    Runs δ h (Program.bind (required slot) k) after out ↔
      ∃ x, slot = some x ∧ Runs δ h (k x) after out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨x,found,rfl,rfl⟩ := evidence cmd
      exact ⟨x,found,rest⟩
  · rintro ⟨x,rfl,rest⟩
    exact .step .resolve rest

theorem no_required {out : Outcome α} : ¬ Runs δ h (required none) after out := Runs.not_required

theorem finish_iff {x out : Outcome α} :
    Runs δ h (.endWith x) after out ↔ after = h ∧ out = x := Runs.endWith_iff

theorem iterate {σ β : Type} {s : σ} {body : σ → Program (σ ⊕ β)} {result : Outcome β}
    (motive : Heap → σ → Heap → Outcome β → Prop)
    (stop : ∀ {x y state v}, Runs δ x (body state) y (.ok (.inr v)) →
      motive x state y (.ok v))
    (abrupt : ∀ {x y state e}, Runs δ x (body state) y (.error e) →
      motive x state y (.error e))
    (more : ∀ {x y z state next value}, Runs δ x (body state) y (.ok (.inl next)) →
      motive y next z value → motive x state z value)
    (steps : Repeats δ h s body after result) : motive h s after result := Repeats.iterate motive stop abrupt more steps

end Ecma262.Runtime.EnvironmentRecords
