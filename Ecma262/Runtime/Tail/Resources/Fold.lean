module

public import Ecma262.Runtime.Tail.Resources.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- A streaming representation of consecutive tail entries. The suspended
stack before the first entry is unchanged. Of the subsequent entries only
one full activation and at most one released identity are ever retained. -/
structure Frames where
  top : ExecutionContext
  saved : Option Identity

namespace Frames

def enter (f : Frames) (next : ExecutionContext) : Frames :=
  ⟨next,if f.top.origin.isSome then some (identity f.top) else f.saved⟩

def below (f : Frames) (rest : ContextStack) : ContextStack :=
  match f.saved with
  | none => rest
  | some prior => prior.logical :: rest

def stack (f : Frames) (rest : ContextStack) := f.top :: f.below rest

def state (f : Frames) (rest : ContextStack) : State :=
  ⟨f.top,getActiveScriptOrModule (f.below rest)⟩

theorem bound (f : Frames) (rest : ContextStack) :
    (f.stack rest).length ≤ rest.length + 2 := by
  cases eq : f.saved <;> simp [stack,below,eq]

theorem next_state (f : Frames) (next : ExecutionContext) (rest : ContextStack) :
    (f.enter next).state rest = (f.state rest).replace next := by
  cases e : f.top.origin <;>
    simp [enter,state,below,identity,Identity.logical,State.replace,e,
      getActiveScriptOrModule]

theorem fold_state (f : Frames) (calls rest : ContextStack) :
    (calls.foldl enter f).state rest = calls.foldl State.replace (f.state rest) := by
  induction calls generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,next_state]

theorem queries (f : Frames) (rest : ContextStack) :
    (f.stack rest).head? = some (f.state rest).running ∧
      getActiveScriptOrModule (f.stack rest) = (f.state rest).active := by
  exact compact f.top (f.below rest) []

def batch (c : ExecutionContext) (calls : ContextStack) := calls.foldl enter ⟨c,none⟩

theorem aligned (c : ExecutionContext) (calls rest : ContextStack) :
    Agreement (logical c rest calls) ((batch c calls).stack rest) := by
  obtain ⟨head,origin⟩ := compact c rest calls
  obtain ⟨short,active⟩ := (batch c calls).queries rest
  rw [batch,fold_state] at short active
  exact ⟨head.trans short.symm,origin.trans active.symm⟩

/-- The alternative uses only the existing runtime context operation.
The nearest retained source, when present, is installed as the released
caller identity on which the callee's ScriptOrModule queries depend. -/
def run (f : Frames) (p : Program α) : Program α :=
  match f.saved with
  | none => withContext f.top p
  | some prior => withContext prior.logical (withContext f.top p)

variable {δ : Dispatch} {h z : Heap} {p : Program α} {out : Outcome α}

theorem run_iff (f : Frames) :
    Runs δ h (f.run p) z out ↔
      ∃ m, Runs δ {h with contexts := f.stack h.contexts} p m out ∧
        z = {m with contexts := h.contexts} := by
  unfold run stack below
  cases f.saved with
  | none => exact GlobalAudit.restored
  | some prior =>
    simp only [GlobalAudit.restored]
    constructor
    · rintro ⟨_,⟨m,body,rfl⟩,rfl⟩
      exact ⟨m,body,rfl⟩
    · rintro ⟨m,body,rfl⟩
      exact ⟨_,⟨m,body,rfl⟩,rfl⟩

end Frames

variable {δ : Dispatch} {h z : Heap} {p : Program α} {out : Outcome α}

private theorem enter_chain (c : ExecutionContext) (calls : ContextStack) :
    Runs δ h (withContext c (chain p calls)) z out ↔
      ∃ m, Runs δ {h with contexts := logical c h.contexts calls} p m out ∧
        z = {m with contexts := h.contexts} := by
  rw [GlobalAudit.restored]
  cases calls with
  | nil => rfl
  | cons x xs =>
    simp only [chain_iff (h := {h with contexts := c :: h.contexts}) (c := c)
      (stack := h.contexts) rfl]
    constructor
    · rintro ⟨_,⟨m,body,rfl⟩,rfl⟩
      exact ⟨m,body,rfl⟩
    · rintro ⟨m,body,rfl⟩
      exact ⟨_,⟨m,body,rfl⟩,rfl⟩

/-- Equivalence of two concrete programs for every finite result, with
the original stack restored on either path. No build-up of the logical
stack is required by Frames.batch. -/
theorem Stable.batch (stable : Stable p) (c : ExecutionContext) (calls : ContextStack) :
    Runs δ h (withContext c (chain p calls)) z out ↔
      Runs δ h ((Frames.batch c calls).run p) z out := by
  rw [enter_chain,Frames.run_iff]
  have agree := Frames.aligned c calls h.contexts
  constructor
  · rintro ⟨m,body,rfl⟩
    exact ⟨_,(stable (h := {h with contexts := logical c h.contexts calls}) agree body).2,rfl⟩
  · rintro ⟨m,body,rfl⟩
    exact ⟨_,(stable (h := {h with contexts := (Frames.batch c calls).stack h.contexts})
      agree.symm body).2,rfl⟩

/-- A nonempty sequence first releases its caller, then enters the
bounded representation. This also preserves any abrupt preparation. -/
theorem Stable.fuse (stable : Stable p) (c : ExecutionContext) (calls : ContextStack) :
    Runs δ h (chain p (c :: calls)) z out ↔
      Runs δ h (do prepareForTailCall; (Frames.batch c calls).run p) z out := by
  simp only [chain,Bind.bind,Conventions.question_iff,stable.batch]

end Ecma262.Runtime.Tail.Resources
