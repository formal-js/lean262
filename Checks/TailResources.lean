import Ecma262.Runtime.Tail.Resources.Fold

namespace Checks.TailResources
open Ecma262 Runtime Runtime.Tail.Resources Runtime.EnvironmentRecords

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def caller (r : Realm) : ExecutionContext :=
  {realm := r, lexical := some ⟨9⟩, origin := some (.script 37), function := some ⟨13⟩}

def callee (r : Realm) : ExecutionContext :=
  {realm := r, lexical := some ⟨0⟩, function := some ⟨7⟩,
   privateEnv := some (.scope (.scope (.scope .root [⟨1,lit "#x"⟩]) [⟨2,lit "#x"⟩]) [])}

def calls (r : Realm) : ContextStack :=
  [{realm := r, function := some ⟨4⟩}, {realm := r, function := some ⟨5⟩}, callee r]

def arrow := FunctionEnv.create ⟨7⟩ true ⟨1⟩ none
def derived := FunctionEnv.create ⟨6⟩ false ⟨2⟩ (some ⟨8⟩)
def initialized (v : Value) := {derived with thisBinding := ThisBinding.initialized v}

def setup (h : Heap) (r : Realm) :=
  store (store {h with contexts := [caller r]} ⟨0⟩ (.function arrow)) ⟨1⟩ (.function derived)

def short (h : Heap) (r : Realm) :=
  {setup h r with contexts := [callee r,(identity (caller r)).logical]}

theorem shortened (r : Realm) :
    compressed (logical (caller r) [] (calls r)) =
      [callee r,(identity (caller r)).logical] := rfl

def checkBindings (v : Value) : Program (Value × Value × Reference) := do
  let target ← getNewTarget
  let owner ← getThisEnvironment
  bindThisValue owner.1 v
  let got ← resolveThisBinding
  let ref ← makePrivateReference got (lit "#x")
  return (target,got,ref)

theorem movable (v : Value) : Stable (checkBindings v) := by
  unfold checkBindings
  apply Stable.bind Stable.newTarget
  intro target
  apply Stable.bind Stable.thisEnvironment
  intro owner
  apply Stable.bind (Stable.bindThis _ v)
  intro _
  apply Stable.bind Stable.resolveThis
  intro got
  apply Stable.bind (Stable.privateReference _ _)
  intro ref
  exact Stable.done _

theorem whereThis (h : Heap) (r : Realm) : CurrentThis (short h r) ⟨1⟩ (.function derived) :=
  ⟨callee r,⟨0⟩,rfl,rfl,
    .skip (e := .function arrow) (j := ⟨1⟩) rfl rfl rfl (.here rfl rfl)⟩

/-- The lexical arrow skips its own environment. Before the derived
constructor has bound this, the actual tail chain throws ReferenceError. -/
example (δ : Dispatch) (h : Heap) (r : Realm) :
    Runs δ (setup h r) (chain resolveThisBinding (calls r))
      {setup h r with contexts := releaseTop (setup h r).contexts}
      (.error (.fault .referenceError)) := by
  apply (Stable.resolveThis.chain_iff (c := caller r) (rest := []) rfl).mpr
  exact ⟨short h r,resolve_this_iff.mpr ⟨_,_,whereThis h r,.done⟩,rfl⟩

/-- The new target and this come from the same outer environment. The
closest class's name shadows another name with the same spelling. The
binding write survives restoration of the released caller. -/
theorem binding_effects (δ : Dispatch) (h : Heap) (r : Realm) (v : Value) :
    Runs δ (setup h r) (chain (checkBindings v) (calls r))
      (store {setup h r with contexts := releaseTop (setup h r).contexts}
        ⟨1⟩ (.function (initialized v)))
      (.ok (.object ⟨8⟩,v,⟨.property v (.inr ⟨2,lit "#x"⟩) none,true⟩)) := by
  apply ((movable v).chain_iff (c := caller r) (rest := []) rfl).mpr
  let m := store (short h r) ⟨1⟩ (.function (initialized v))
  refine ⟨m,?_,rfl⟩
  have updated : CurrentThis m ⟨1⟩ (.function (initialized v)) :=
    ⟨callee r,⟨0⟩,rfl,rfl,
      .skip (e := .function arrow) (j := ⟨1⟩) rfl rfl rfl (.here rfl rfl)⟩
  unfold checkBindings
  refine Runs.bind_normal (new_target_iff.mpr ⟨_,_,whereThis h r,rfl,rfl⟩) ?_
  refine Runs.bind_normal (EnvironmentRecords.this_iff.mpr ⟨_,_,rfl,rfl,whereThis h r⟩) ?_
  refine Runs.bind_normal (bind_this_iff (f := derived) rfl |>.mpr (.inl ⟨rfl,rfl,rfl⟩)) ?_
  refine Runs.bind_normal (resolve_this_iff.mpr ⟨_,_,updated,.done⟩) ?_
  refine Runs.bind_normal (private_reference_iff.mpr
    ⟨callee r,_,⟨2,lit "#x"⟩,rfl,rfl,.outer (by simp) (.here (.head rfl)),rfl,rfl⟩) ?_
  exact .done

/-- Without the origin-bearing predecessor, the job would be queued with
no ScriptOrModule. The compact run records the real script identity. -/
example (δ : Dispatch) (h : Heap) (r : Realm) (job : PromiseJob) :
    Runs δ (setup h r) (chain (.issue (.enqueuePromise job none)) (calls r))
      {setup h r with
       contexts := releaseTop (setup h r).contexts,
       promiseJobs := h.promiseJobs ++ [⟨job,none,some (.script 37)⟩]} (.ok ()) := by
  apply ((Stable.post job none).chain_iff (c := caller r) (rest := []) rfl).mpr
  exact ⟨_,.step .enqueuePromise .done,rfl⟩

/-- The bounded interpreter needs only the final activation in this
example. No intermediate frame changes the inherited ScriptOrModule. -/
example (δ : Dispatch) (h : Heap) (r : Realm) (v : Value) :
    Runs δ (setup h r) (do prepareForTailCall; withContext (callee r) (checkBindings v))
      (store {setup h r with contexts := releaseTop (setup h r).contexts}
        ⟨1⟩ (.function (initialized v)))
      (.ok (.object ⟨8⟩,v,⟨.property v (.inr ⟨2,lit "#x"⟩) none,true⟩)) :=
  ((movable v).fuse {realm := r, function := some ⟨4⟩}
    [{realm := r, function := some ⟨5⟩}, callee r]).mp (binding_effects δ h r v)

/-- A nearer module hides the script of an older activation even if both
the intervening built-in and the ultimate callee have no source. -/
example (δ : Dispatch) (h : Heap) (r : Realm) (job : PromiseJob) :
    Runs δ h (withContext (caller r) (chain (.issue (.enqueuePromise job none))
      [{realm := r, origin := some (.module ⟨42⟩)}, {realm := r}, callee r]))
      {h with promiseJobs := h.promiseJobs ++ [⟨job,none,some (.module ⟨42⟩)⟩]} (.ok ()) := by
  apply ((Stable.post job none).batch _ _).mpr
  apply (Frames.run_iff _).mpr
  exact ⟨_,.step .enqueuePromise .done,rfl⟩

end Checks.TailResources
