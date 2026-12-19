module

public import Ecma262.Runtime.PromiseAudit.States.Observation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f : Heap} {r caller : Realm} {o fn yes no : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {side : Bool}

private def replaced : {α : Type} → Command α → Effect α
  | _, .replaceContexts stack => fun h f out => f = {h with contexts := stack} ∧ out = .ok ()
  | _, _ => fun _ _ _ => True

private theorem stack {cmd : Command α} (step : Executes δ h cmd f out) :
    replaced cmd h f out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

private theorem inner {p : Program α} {out : Outcome α} {ctx : ExecutionContext}
    (ran : Runs δ h (withContext ctx p) f out) :
    ∃ last, Runs δ {h with contexts := ctx :: h.contexts} p last out ∧
      f = {last with contexts := h.contexts} := by
  cases ran with
  | step cmd tail =>
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
    cases tail with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := stack cmd
      change Runs δ _ (Program.bind p.capture (fun result =>
        Program.bind (Program.issue (.replaceContexts _))
          (fun _ => .endWith result))) f out at tail
      obtain ⟨last,_,captured,rest⟩ := Conventions.steps_iff.mp tail
      obtain ⟨_,rfl,body⟩ := JobCallback.uncapture captured
      cases rest with
      | step cmd done =>
        obtain ⟨rfl,rfl⟩ := stack cmd
        cases done
        exact ⟨_,body,rfl⟩

theorem active_normal {p : Program α} {v : α} :
    Runs δ h (active r fn p) f (.ok v) ↔
      ∃ last, Runs δ (entered r fn h) p last (.ok v) ∧ f = {last with contexts := h.contexts} := by
  constructor
  · intro ran
    obtain ⟨last,body,rfl⟩ := inner ran
    unfold exposeThrow at body
    obtain ⟨_,_,captured,rest⟩ := Conventions.steps_iff.mp body
    obtain ⟨answer,rfl,actual⟩ := JobCallback.uncapture captured
    cases answer
    · obtain ⟨_,_,_,bad⟩ := SourceSuccess.bind_ok rest
      cases bad
    · cases rest
      exact ⟨_,actual,rfl⟩
  · rintro ⟨_,run,rfl⟩
    exact withContext_restores _ _ _ _ _ _ (run.expose_normal r)

/-- Capability relative to the particular pair supplied to a caller.
The forwarding job will allocate a different pair for the same promise. -/
structure Pair (r : Realm) (h : Heap) (id : RecordId) (yes no : ObjectId) : Prop where
  resolve : Code r h yes (.promiseClosure (.resolve id false))
  reject : Code r h no (.promiseClosure (.resolve id true))

def Available (h : Heap) (id : RecordId) (o : ObjectId) : Prop :=
  h.promiseRecords id = some (.once (some o))

def Spent (h : Heap) (id : RecordId) : Prop := h.promiseRecords id = some (.once none)

theorem unavailable (spent : Spent h id) : ¬ Available h id o := by
  intro valid
  cases spent.symm.trans valid

/-- An attempted second call is inert even at full builtin dispatch,
with arbitrary arguments, receiving object, host and caller realm. -/
theorem spent_iff (code : Code r h fn (.promiseClosure (.resolve id side)))
    (spent : Spent h id) (recv : Value) (args : List Value) {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      f = h ∧ out = .ok .undefined := by
  rw [code.call_iff,(closures _ _ _ _ _ _ _).1]
  constructor
  · intro ran
    obtain ⟨last,body,rfl⟩ := inner ran
    unfold exposeThrow at body
    obtain ⟨_,_,captured,rest⟩ := Conventions.steps_iff.mp body
    obtain ⟨answer,rfl,actual⟩ := JobCallback.uncapture captured
    obtain ⟨rfl,rfl⟩ := (repeat_resolution (h := entered r fn h) spent _ _).mp actual
    cases rest
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact active_normal.mpr ⟨_,(repeat_resolution (h := entered r fn f) spent _ _).mpr
      ⟨rfl,rfl⟩,rfl⟩

theorem attempt (code : Code r h fn (.promiseClosure (.resolve id side)))
    (valid : Available h id o) (recv v : Value) (rest : List Value)
    (settle : Runs (ecmaDispatch caller opts host policy)
      (store (entered r fn h) id (.once none))
      (if side then rejectPromise r o v else resolvePromiseValue r o v) f (.ok ())) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv (v::rest))
      {f with contexts := h.contexts} (.ok .undefined) := by
  rw [code.call_iff,(closures _ _ _ _ _ _ _).1,active_normal]
  refine ⟨f,(first_resolution (h := entered r fn h) valid _ _).mpr ?_,rfl⟩
  exact .inl ⟨f,(),by cases side <;> exact settle,rfl,rfl⟩

theorem original {executor : ObjectId} {pid : RecordId}
    (created : Generated r h executor o yes no pid id) :
    Pair r h id yes no ∧ Available h id o ∧ h.objects o = some (initial r.promiseProto) :=
  ⟨⟨created.resolveCode.code,created.rejectCode.code⟩,created.promiseOrEmpty,created.pending⟩

theorem same_code (stable : ∀ obj c, h.objects obj = some c → f.objects obj = some c)
    (pair : Pair r h id yes no) : Pair r f id yes no := by
  obtain ⟨_,y,fl,rr,call⟩ := pair.resolve.live
  obtain ⟨_,n,fl',rr',call'⟩ := pair.reject.live
  exact ⟨⟨_,stable _ _ y,fl,rr,call⟩,⟨_,stable _ _ n,fl',rr',call'⟩⟩

/-- Thenability is a property of an observable read, including its heap
effects. A throwing lookup is not a successful thenability witness. -/
def Thenable (δ : Dispatch) (o : ObjectId) (h f : Heap) (fn : ObjectId) :=
  Runs δ h (get o (key "then")) f (.ok (.object fn)) ∧ Has f Cell.callable fn

theorem thenable_iff :
    (∃ fn, Thenable δ o h f fn) ↔
      ∃ v, Runs δ h (get o (key "then")) f (.ok v) ∧ Runs δ f (isCallable v) f (.ok true) := by
  constructor
  · rintro ⟨_,read,callable⟩
    refine ⟨_,read,?_⟩
    change run _ _ _ _ _
    rw [run_callable]
    exact positive.mpr ⟨rfl,_,rfl,callable⟩
  · rintro ⟨v,read,test⟩
    change run _ _ _ _ _ at test
    rw [run_callable] at test
    obtain ⟨_,fn,rfl,ok⟩ := positive.mp test
    exact ⟨_,read,ok⟩

end Ecma262.Runtime.PromiseAudit.States
