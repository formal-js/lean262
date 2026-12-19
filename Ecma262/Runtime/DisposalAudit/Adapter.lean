module

public import Ecma262.Runtime.DisposalAudit.Failures

@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open StandardObjects AsyncFunctionAudit PromiseAudit PromiseAudit.States
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn recv adapter : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {cap : PromiseCapability} {v : Value} {id : RecordId}

theorem preferred
    (found : Runs δ h (getMethod r (.object recv) (.sym r.asyncDisposeSymbol)) mid (.ok (some fn))) :
    Runs δ h (getDisposeMethod r (.object recv) (disposableKind r true)) mid (.ok (some fn)) := by
  apply Runs.bind_normal found
  exact .done

theorem abrupt_lookup
    (raised : Runs δ h (getMethod r (.object recv) (.sym r.asyncDisposeSymbol)) mid (.error e)) :
    Runs δ h (getDisposeMethod r (.object recv) (disposableKind r true)) mid (.error e) := by
  apply Runs.bind_abrupt raised

def adapted (h : Heap) (r : Realm) (adapter fn : ObjectId) :=
  initialized h r adapter (.disposeSyncAdapter fn) r.functionProto 0 JSString.empty JSString.empty

/-- After a missing async method the fallback lookup obtains a
synchronous method. The captured closure is built with real metadata
through the runtime's own DefineOwnProperty operations. -/
theorem fallback
    (absent : Runs (ecmaDispatch caller opts host policy) h
      (getMethod r (.object recv) (.sym r.asyncDisposeSymbol)) mid (.ok none))
    (present : Runs (ecmaDispatch caller opts host policy) mid
      (getMethod r (.object recv) (.sym r.disposeSymbol)) final (.ok (some fn)))
    (fresh : final.objects adapter = none) :
    let after := adapted final r adapter fn
    Runs (ecmaDispatch caller opts host policy) h
      (disposableResource r (.object recv) (disposableKind r true) none)
      after (.ok (some (StackConstructors.Async.resource (some recv) adapter))) ∧
    WeakConstructors.Entry r after adapter (.disposeSyncAdapter fn) JSString.empty 0 false := by
  intro after
  let op := Builtin.disposeSyncAdapter fn
  let c := builtinCell r op (some r.functionProto)
  let len := {c with base := c.base.put lengthKey (metadata (.number (.ofInt 0)))}
  let named := {len with initialName := some JSString.empty}
  let stored := builtFunction r op r.functionProto 0 JSString.empty JSString.empty
  let one := final.set adapter c
  let two := one.set adapter len
  let three := two.set adapter named
  have a : one.objects adapter = some c := Heap.get_set ..
  have b : two.objects adapter = some len := Heap.get_set ..
  have z : three.objects adapter = some named := Heap.get_set ..
  have live : after.objects adapter = some stored := Heap.get_set ..
  have made : Runs (ecmaDispatch caller opts host policy) final (wrapDisposeMethod r fn)
      after (.ok adapter) := by
    refine .step (.alloc fresh) ?_
    refine .step (.invoke a (body := saveChange adapter c (true,len.base))
      rfl (.step (.write a) .done)) ?_
    refine .step (.read b) (.step (.write b) ?_)
    exact .step (.invoke z (body := saveChange adapter named (true,stored.base))
      rfl (.step (.write z) .done)) .done
  refine ⟨?_,⟨_,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have got : Runs (ecmaDispatch caller opts host policy) h
      (getDisposeMethod r (.object recv) (disposableKind r true)) after (.ok (some adapter)) := by
    apply Runs.bind_normal absent
    apply Runs.bind_normal present
    exact Runs.bind_normal made .done
  apply Runs.bind_normal got
  exact .done

/-- The adapter sends undefined on every normal return, including a
thenable or a promise. A thrown exception is sent down the reject path.
Neither case waits for the synchronous method's return value. -/
theorem adapter_call {reject : Bool} {this : Value}
    (entry : WeakConstructors.Entry r h adapter (.disposeSyncAdapter fn) JSString.empty 0 false)
    (made : Runs (ecmaDispatch caller opts) (enter h r adapter)
      (newIntrinsicCapability r) mid (.ok cap))
    (called : Runs (ecmaDispatch caller opts) mid (call (.object fn) this) final (answer reject v))
    (pair : Pair r final id cap.resolve cap.reject)
    (live : final.objects cap.promise = some (initial r.promiseProto))
    (valid : Available final id cap.promise) (args : List Value) :
    let value := if reject then v else Value.undefined
    let after := delivered r final cap.promise id reject value
    Runs (ecmaDispatch caller opts) h (call (.object adapter) this args)
      {after with contexts := h.contexts} (.ok (.object cap.promise)) ∧
    hasState after cap.promise (outcome reject value) ∧ Spent after id ∧
    after.promiseJobs = final.promiseJobs := by
  intro value after
  have side : Exit (if reject then .throw v else .returnValue .undefined) reject value := by
    cases reject <;> constructor
  have direct : Direct reject value := by
    intro off o
    simp [value,off]
  obtain ⟨settled,state,spent,_,jobs⟩ :=
    settlement (caller := caller) (opts := opts) (cap := cap) pair live valid side direct
  rw [side.selected] at settled
  have sent := (AsyncFunctionAudit.call_iff (cap := cap) pair reject value).mpr settled
  refine ⟨?_,state,spent,jobs⟩
  apply entry.call_iff.mpr
  have inside : Runs (ecmaDispatch caller opts) (enter h r adapter)
      (disposeSyncAdapter r newIntrinsicCapability fn this) after (.ok (.object cap.promise)) := by
    apply Runs.bind_normal made
    apply Runs.bind_normal called.capture
    cases reject <;> apply Runs.bind_normal sent <;> exact .done
  exact withContext_restores _ _ _ _ _ _ (inside.expose_normal r)

end Ecma262.Runtime.DisposalAudit
