module

public import Ecma262.Runtime.ArrayFromAsync.One

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync.One
open PromiseAudit PromiseAudit.States
open AsyncFunctionAudit (handler take taken answer continuation reaction settlement)
open StandardConstructors.Generic (single)
open StandardConstructors.Array (Contents fresh length_set)
open ArrayLiteralAudit (extended)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {ctx : ExecutionContext} {input dest : ObjectId} {k j n : Nat}

def written (h : Heap) (r : Realm) (dest : ObjectId) (v : Value) :=
  (h.set dest (single r 1 v)).set dest (extended (single r 1 v) 1)

/-- Fulfillment resumes at Define, then performs the length Set.
The returned completion is passed to resolve, which must still test
whether the destination is thenable. -/
theorem returned (live : h.objects dest = some (ArrayInstances.initial r 1)) (v : Value) :
    Runs (ecmaDispatch caller opts) h (returnTo r dest input (.ok v))
      (written h r dest v) (.ok (.returnValue (.object dest))) ∧
    Contents r.arrayProto 1 [v] (extended (single r 1 v) 1) := by
  have state := fresh (n := 1) r r.arrayProto (by decide)
  obtain ⟨s,render⟩ := Number.ToString.total (Number.ofInt (0 : Nat)) decimal
  have idx := (DestructuringAudit.Fresh.array_index render).mpr ⟨rfl,by decide⟩
  have keyEq := ArrayInstances.index_unique idx
    (show Ordinary.arrayIndex (key "0") = some 0 from by decide +kernel)
  have put : Runs (ecmaDispatch caller opts) h (createDataPropertyOrThrow dest (key "0") v)
      (h.set dest (single r 1 v)) (.ok ()) := by
    unfold single
    rw [←keyEq]
    exact (state.ready.definition (TemplateAudit.ecma _ _ _ _) live render v).run
  have done : Contents r.arrayProto 1 [v] (single r 1 v) :=
    (StandardConstructors.Generic.makeSingle (caller := caller) (opts := opts)
      (host := {}) (policy := none) (n := 1) r h dest v (by decide)).2
  obtain ⟨length,last⟩ := length_set (TemplateAudit.ecma caller opts {} none)
    (Heap.get_set h dest (single r 1 v)) done 0 (by decide)
  refine ⟨task_ok ?_,last⟩
  rw [direct_copy]
  apply Runs.bind_normal put
  exact Runs.bind_normal length .done

def claimed (h : Heap) (r : Realm) (k n : Nat) (reject : Bool) :=
  take (entered r (handler (k+5) reject) h) n

/-- Actual host callback and reaction dispatch. Completion of the result
promise with an object is conditional on the observable resolve action,
which can queue another job or reject. -/
theorem Waiting.fulfill (waiting : Waiting r h input k j n false ctx)
    (v : Value) (owner : Realm) {f : Heap}
    (send : Runs (ecmaDispatch caller opts) (written (claimed h r k n false) r ⟨k+4⟩ v)
      (asyncSettlement (capAt k) (.returnValue (.object ⟨k+4⟩))) f (.ok ignored)) :
    Runs (ecmaDispatch caller opts) h (runPromiseJob owner (.reaction (continuation (k+5) false) v))
      {f with contexts := h.contexts} (.ok none) := by
  let start := claimed h r k n false
  let active := {start with contexts := ctx :: start.contexts}
  have again : AsyncRun (ecmaDispatch caller opts) start ctx (capAt k)
      (returnTo r ⟨k+4⟩ input (answer false v)) f :=
    .finish (returned (h := active) waiting.unwritten v).1 send
  have callStep : Runs (ecmaDispatch caller opts) h
      (call (.object (handler (k+5) false)) .undefined [v])
      {f with contexts := h.contexts} (.ok .undefined) :=
    (reaction waiting.code waiting.ordinary v).mpr ⟨_,_,waiting.paused,again,rfl,rfl⟩
  have hostStep : Runs (ecmaDispatch caller opts) h
      (hostCallJobCallback owner.browser ⟨handler (k+5) false,none⟩ .undefined [v])
      {f with contexts := h.contexts} (.ok .undefined) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr callStep
  exact Runs.bind_normal hostStep.capture .done

/-- Rejection consumes the original resolving pair and leaves the
allocated destination untouched. The original suspension is removed. -/
theorem Waiting.reject (waiting : Waiting r h input k j n true ctx) (v : Value) (owner : Realm) :
    ∃ last, Runs (ecmaDispatch caller opts) h
      (runPromiseJob owner (.reaction (continuation (k+5) true) v)) last (.ok none) ∧
      last.suspensions n = none ∧ hasState last ⟨k+1⟩ (.rejected v) ∧
      Spent last ⟨j+1⟩ ∧ last.promiseJobs = h.promiseJobs ∧ last.contexts = h.contexts ∧
      last.objects ⟨k+4⟩ = some (ArrayInstances.initial r 1) := by
  let fn := handler (k+5) true
  let start := claimed h r k n true
  let final := delivered r start ⟨k+1⟩ ⟨j+1⟩ true v
  let last := {final with contexts := h.contexts}
  have pair : Pair r start ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩ :=
    same_code (h := h) (fun _ _ x => x) waiting.pair
  obtain ⟨sent,state,spent,_,jobs⟩ := settlement (caller := caller) (opts := opts)
    (cap := capAt k) pair waiting.pending waiting.valid (.thrown v) (by intro bad; contradiction)
  have again : AsyncRun (ecmaDispatch caller opts) start ctx (capAt k)
      (returnTo r ⟨k+4⟩ input (answer true v)) final := .finish .done sent
  have callStep : Runs (ecmaDispatch caller opts) h (call (.object fn) .undefined [v])
      last (.ok .undefined) :=
    (reaction waiting.code waiting.ordinary v).mpr ⟨_,_,waiting.paused,again,rfl,rfl⟩
  have hostStep : Runs (ecmaDispatch caller opts) h
      (hostCallJobCallback owner.browser ⟨fn,none⟩ .undefined [v]) last (.ok .undefined) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr callStep
  obtain ⟨c,flag,found,slot⟩ := state
  refine ⟨last,Runs.bind_normal hostStep.capture .done,(taken (entered r fn h) n).1,
    ⟨c,flag,found,slot⟩,spent,jobs,rfl,?_⟩
  have ne : (⟨k+4⟩ : ObjectId) ≠ ⟨k+1⟩ := by intro eq; cases eq
  exact ((delivered_at r start ⟨k+1⟩ ⟨j+1⟩ true v).2.2.1 _ ne).trans waiting.unwritten

end Ecma262.Runtime.ArrayFromAsync.One
