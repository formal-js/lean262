module

public import Ecma262.Runtime.DisposalAudit.Undefined

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open PromiseAudit PromiseAudit.States AsyncFunctionAudit HostLayer RealmStages
open StackConstructors (mark title)
open StackConstructors.Async (normal)
open WeakConstructors (enter active)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {r caller : Realm} {h : Heap} {o fn resolution : ObjectId}
  {opts : ScriptSyntax.Options} {i k j n : Nat} {c : Cell} {s : DisposableSlots}
  {cap : PromiseCapability} {ctx : ExecutionContext} {id : RecordId}

def markerJob (r : Realm) (k : Nat) : ScheduledPromiseJob :=
  ⟨.reaction (continuation k false) .undefined,some r,none⟩

private theorem execute
    (code : Code r h ⟨k⟩ (.promiseClosure (.resume i false)))
    (ordinary : h.generatorAwaits i = none)
    (saved : h.suspensions i = some ⟨ctx,cap,afterAwait r (fun _ => .done normal)⟩)
    (pair : Pair r h id cap.resolve cap.reject)
    (live : h.objects cap.promise = some (initial r.promiseProto))
    (valid : Available h id cap.promise)
    (idle : h.contexts = []) (queued : h.promiseJobs = [markerJob r k])
    (owner : ScriptOrModule → Realm) :
    ∃ last, RunPromiseJob (ecmaDispatch caller opts) owner r h (markerJob r k) last ∧
      hasState last cap.promise (.fulfilled .undefined) ∧ Spent last id ∧
      last.suspensions i = none ∧ last.promiseJobs = [] := by
  let frame : ExecutionContext := {realm := r}
  let start := {h with contexts := [frame],promiseJobs := []}
  let taken := AsyncFunctionAudit.take (entered r ⟨k⟩ start) i
  let settled := delivered r taken cap.promise id false .undefined
  let after := {settled with contexts := [frame]}
  have ex : Extends h taken := ⟨fun _ _ x => x,fun _ _ x => x⟩
  have resolver : Pair r taken id cap.resolve cap.reject :=
    ⟨ex.thenCode pair.resolve,ex.thenCode pair.reject⟩
  obtain ⟨ran,state,spent,_,_⟩ := settlement (caller := caller) (opts := opts)
    (cap := cap) resolver live valid (.returned .undefined) (by intro _ _ bad; cases bad)
  have resumeCall : Runs (ecmaDispatch caller opts) start
      (call (.object ⟨k⟩) .undefined [.undefined]) after (.ok .undefined) := by
    have keep : Extends h start := ⟨fun _ _ x => x,fun _ _ x => x⟩
    apply (reaction (keep.thenCode code) ordinary .undefined).mpr
    exact ⟨_,settled,saved,.finish .done ran,rfl,rfl⟩
  have callback : Runs (ecmaDispatch caller opts) start
      (hostCallJobCallback r.browser ⟨⟨k⟩,none⟩ .undefined [.undefined]) after (.ok .undefined) := by
    cases r.browser
    · exact resumeCall
    · exact JobCallback.browser_call.mpr ⟨_,_,_,.done,resumeCall,.done⟩
  have body : Runs (ecmaDispatch caller opts) start (runPromiseJob r (markerJob r k).job)
      after (.ok none) := Runs.bind_normal callback.capture .done
  have prep : PreparedForJob owner (markerJob r k) [frame] :=
    fun _ => ⟨by simp,rfl,fun _ bad => by contradiction⟩
  exact ⟨_,.run idle queued prep body,state,spent,(AsyncFunctionAudit.taken _ _).1,rfl⟩

private theorem preserveSlot {x : ObjectId} {d : Cell}
    (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (live : h.objects x = some d) (absent : d.asyncDisposable = none) :
    (mark h true o c s).objects x = some d := by
  have ne : x ≠ o := by
    rintro rfl
    rw [found,Option.some.injEq] at live
    subst d
    cases absent.symm.trans brand
  exact (Heap.get_other _ _ _ _ ne).trans live

private theorem survives (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (promise : Installed r h i) : Installed r (mark h true o c s) i :=
  ⟨preserveSlot found brand promise.ctor rfl,preserveSlot found brand promise.proto rfl,
    fun _ _ _ _ mem => preserveSlot found brand (promise.methods _ _ _ _ mem) rfl⟩

private theorem remains {op : Builtin}
    (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (code : Code r h fn op) : Code r (mark h true o c s) fn op := by
  obtain ⟨_,live,builtin,owner,callable⟩ := code.live
  have ne : fn ≠ o := by
    rintro rfl
    rw [found,Option.some.injEq] at live
    rw [←live,plain] at builtin
    contradiction
  exact ⟨_,(Heap.get_other _ _ _ _ ne).trans live,builtin,owner,callable⟩

/-- A complete public async dispose call and the next host job, starting
from idle with a nonempty list of nullish resources. The promise returned
by the call is pending, the stack is already disposed and precisely one
fulfillment reaction is queued. Running the oldest job consumes the saved
frame and fulfills that same promise. Neither setup nor settlement is
assumed. Fresh ids and the two installed intrinsic families suffice. -/
theorem marker_disposal
    (entry : WeakConstructors.Entry r h fn (.disposable true .dispose) (title true .dispose) 0 false)
    (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (brand : c.stackSlots true = some s) (pending : s.disposed = false)
    (items : s.resources = List.replicate (n+1) marker)
    (promise : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (fresh : h.suspensions h.nextSuspension = none)
    (ordinary : h.generatorAwaits h.nextSuspension = none)
    (idle : h.contexts = []) (quiet : h.promiseJobs = [])
    (args : List Value) (owner : ScriptOrModule → Realm) :
    let δ := ecmaDispatch caller opts
    let job := markerJob r (k+8)
    let cap := capAt k
    ∃ after last,
      Runs δ h (call (.object fn) (.object o) args) after (.ok (.object cap.promise)) ∧
      StackConstructors.History.state true o after = some true ∧
      hasState after cap.promise (.pending [] []) ∧ after.promiseJobs = [job] ∧
      RunPromiseJob δ owner r after job last ∧ hasState last cap.promise (.fulfilled .undefined) ∧
      Spent last ⟨j+1⟩ ∧ last.suspensions h.nextSuspension = none ∧ last.promiseJobs = [] := by
  intro δ job cap
  let frame := WeakConstructors.active r fn
  let entered := enter h r fn
  let made := States.finish r entered k j
  let inside := {made with contexts := frame :: made.contexts}
  let closed := mark inside true o c s
  have kept : Extends h entered := ⟨fun _ _ x => x,fun _ _ x => x⟩
  obtain ⟨created,ex,live,pair,valid,space,free',_⟩ :=
    factory (caller := caller) (opts := opts) (h := entered) (k := k) (j := j)
      (kept.installed promise) clear free
  have still : Extends made inside := ⟨fun _ _ x => x,fun _ _ x => x⟩
  have same := ((kept.trans ex).trans still)
  have obj : inside.objects o = some c := same.1 _ _ found
  have next : Installed r closed i := survives obj brand (same.installed promise)
  have room : Clear ⟨closed,k+4⟩ := Clear.preserves (s := ⟨inside,k+4⟩) space _ _ _ obj
  obtain ⟨captured,ready,ext,top,saved,_,gen,jobs,code⟩ :=
    prepare_undefined (caller := caller) (opts := opts) (k := k+4) (j := j+2) next room free'
  have available : captured.suspensions closed.nextSuspension = none := by
    rw [saved]
    exact fresh
  let after := StackConstructors.Async.save captured h.contexts h.nextSuspension frame cap
    (afterAwait r (fun _ => .done normal))
  have preserved : Extends closed after :=
    ext.trans ⟨fun _ _ x => x,fun _ _ x => x⟩
  obtain ⟨called,retained,_,_⟩ :=
    public_await (mid := made) (ctx := frame) (waiting := frame) (cap := cap)
      entry created rfl obj brand pending items ready top available args
  have pendingPromise : after.objects cap.promise = some (initial r.promiseProto) :=
    preserved.1 _ _ (preserveSlot obj brand live rfl)
  have stillPair : Pair r after ⟨j+1⟩ cap.resolve cap.reject :=
    ⟨preserved.thenCode (remains obj plain (still.thenCode pair.resolve)),
     preserved.thenCode (remains obj plain (still.thenCode pair.reject))⟩
  have queue : after.promiseJobs = [job] := by
    change captured.promiseJobs = _
    rw [jobs]
    change h.promiseJobs ++ [⟨_,some r,getActiveScriptOrModule h.contexts⟩] = _
    rw [quiet,idle]
    rfl
  have dispatch : Code r after ⟨k+8⟩ (.promiseClosure (.resume h.nextSuspension false)) :=
    preserve code rfl
  have noGen : after.generatorAwaits h.nextSuspension = none := by
    change captured.generatorAwaits h.nextSuspension = none
    rw [gen]
    exact ordinary
  obtain ⟨last,run,state,spent,removed,empty⟩ :=
    execute (caller := caller) (opts := opts) (cap := cap) dispatch noGen retained stillPair
      pendingPromise (preserved.2 _ _ valid) idle queue owner
  refine ⟨after,last,called,?_,⟨_,false,pendingPromise,rfl⟩,queue,run,state,spent,removed,empty⟩
  have marked : after.objects o = some (c.withStack true {s with disposed := true}) :=
    preserved.1 _ _ (Heap.get_set ..)
  simp only [StackConstructors.History.state,StackConstructors.History.slots,marked]
  rfl

end Ecma262.Runtime.DisposalAudit
