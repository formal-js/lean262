module

public import Ecma262.Runtime.IteratorConstructors.Dispose
public import Ecma262.Runtime.AsyncFromSyncAudit.Jobs

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open PromiseAudit.States HostLayer
open PromiseAudit (entered)
open AsyncFromSyncAudit (Cap bare registered posted)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {o fn err wrapper yes : ObjectId} {m : Method} {recv : Value} {args : List Value}
  {i j k : Nat} {cap : PromiseCapability} {id : RecordId} {s : PromiseState}
local notation "dispatch" => ecmaDispatch initial opts

theorem Linked.async_call (link : Linked r h m fn) (code : m.code = .async .dispose)
    (live : PromiseAudit.Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (args : List Value)
    (body : Runs dispatch (finish r (entered r fn h) k j) (AsyncFn.disposeWith r recv (capAt k))
      final (.ok (.object (capAt k).promise))) :
    Runs dispatch h (call (.object fn) recv args)
      {final with contexts := h.contexts} (.ok (.object (capAt k).promise)) := by
  have frame : Extends h (entered r fn h) := ⟨fun _ _ a => a,fun _ _ a => a⟩
  obtain ⟨made,_⟩ := factory (caller := initial) (opts := opts)
    (k := k) (j := j) (frame.installed live) clear free
  apply link.normal_iff.mpr
  refine ⟨final,?_,rfl⟩
  rw [code]
  exact Runs.bind_normal (k := AsyncFn.disposeWith r recv) made body

theorem Linked.async_absent (link : Linked r h m fn) (code : m.code = .async .dispose)
    (live : PromiseAudit.Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (args : List Value) (receiver : h.objects o = some bare) :
    ∃ f, Runs dispatch h (call (.object fn) (.object o) args) f (.ok (.object ⟨k+1⟩)) ∧
      f.objects ⟨k+1⟩ = some (plain r (.fulfilled .undefined)) ∧
      f.promiseJobs = h.promiseJobs ∧ f.contexts = h.contexts := by
  obtain ⟨ext,ready,_,_,jobs⟩ := AsyncFromSyncAudit.prepare live clear free fn
  have absent := AsyncFromSyncAudit.absent (caller := initial) (opts := opts) r
    (ext.1 _ _ receiver) (key "return")
  have settle := send (caller := initial) (opts := opts) (v := .undefined)
    ready.pair.resolve ready.pending ready.openPair (by intro _ _ eq;contradiction)
  have frame := delivered_at r (finish r (entered r fn h) k j) ⟨k+1⟩ ⟨j+1⟩ false .undefined
  have body : Runs dispatch (finish r (entered r fn h) k j)
      (AsyncFn.disposeWith r (.object o) (capAt k))
      (delivered r (finish r (entered r fn h) k j) ⟨k+1⟩ ⟨j+1⟩ false .undefined)
      (.ok (.object (capAt k).promise)) := by
    unfold AsyncFn.disposeWith
    apply Runs.bind_normal absent.capture
    exact Runs.bind_normal settle .done
  exact ⟨_,link.async_call code live clear free args body,frame.1,frame.2.2.2.2.1.trans jobs,rfl⟩

/-- On a nullish receiver the synchronous operation throws. The async
operation constructs a real capability first and returns its rejection. -/
theorem Linked.async_nullish (link : Linked r h m fn) (code : m.code = .async .dispose)
    (live : PromiseAudit.Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (args : List Value) (bad : recv = .null ∨ recv = .undefined) :
    ∃ f, Runs dispatch h (call (.object fn) recv args) f (.ok (.object ⟨k+1⟩)) ∧
      f.objects ⟨k+1⟩ = some (plain r (.rejected (.object ⟨k+4⟩))) ∧
      f.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.contexts = h.contexts := by
  obtain ⟨_,ready,room,_⟩ := AsyncFromSyncAudit.prepare live clear free fn
  obtain ⟨make,reject,made,done⟩ := ready.typeError (caller := initial) (opts := opts)
    (room ⟨k+4⟩ (Nat.le_refl _))
  refine ⟨_,link.async_call code live clear free args (final :=
    AsyncFromSyncAudit.typeRejection r (finish r (entered r fn h) k j) (capAt k) ⟨j+1⟩ ⟨k+4⟩) ?_,
    done,made,rfl⟩
  have lookup : Runs dispatch (finish r (entered r fn h) k j) (getMethod r recv (key "return"))
      (finish r (entered r fn h) k j) (.error (.fault .typeError)) := by
    rcases bad with rfl|rfl <;> exact .done
  unfold AsyncFn.disposeWith
  apply Runs.bind_normal lookup.capture
  exact Runs.bind_normal make (Runs.bind_normal reject .done)

theorem Linked.sync_nullish (link : Linked r h m fn) (code : m.code = .eager .dispose)
    (args : List Value) (bad : recv = .null ∨ recv = .undefined) (fresh : h.objects err = none) :
    Runs dispatch h (call (.object fn) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply link.call_iff.mpr
  rw [code]
  have inner : Runs dispatch (entered r fn h) (IteratorFn.dispose r recv)
      (entered r fn h) (.error (.fault .typeError)) := by
    rcases bad with rfl|rfl <;> exact .done
  exact withContext_restores _ h ((entered r fn h).set err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _ (inner.expose_fault r fresh)

theorem Linked.sync_absent (link : Linked r h m fn) (code : m.code = .eager .dispose)
    (args : List Value) (receiver : h.objects o = some bare) :
    Runs dispatch h (call (.object fn) (.object o) args) h (.ok .undefined) := by
  apply link.normal_iff.mpr
  refine ⟨entered r fn h,?_,rfl⟩
  rw [code]
  change Runs _ _ (IteratorFn.dispose r _) _ _
  unfold IteratorFn.dispose
  exact Runs.bind_normal (AsyncFromSyncAudit.absent (h := entered r fn h) r receiver _) .done

/-- Fulfillment has an explicit callback, rejection uses the implicit
thrower. Reuse the registration state for the unguarded pair. -/
theorem register_discard (cell : h.objects wrapper = some (plain r s))
    (handler : PromiseAudit.Code r h yes (.promiseClosure (.thunk .undefined false)))
    (cap : PromiseCapability) :
    Runs dispatch h (AsyncFn.attach r cap wrapper yes .undefined)
      (registered r h s cap wrapper yes yes false) (.ok (.object cap.promise)) := by
  have rejected : Runs dispatch h (promiseHandler r.browser .undefined) h (.ok none) := .done
  have action : Rejections.schedule dispatch r (Rejections.handleStart h wrapper ⟨s,false⟩)
      (posted r h s cap wrapper yes yes false) s (some cap) (some ⟨yes,none⟩) none := by
    cases s with
    | pending => rfl
    | fulfilled => exact enqueue handler _ _ _
    | rejected => exact .step .enqueuePromise .done
  unfold AsyncFn.attach
  refine Runs.bind_normal (a := .object cap.promise)
    (h' := registered r h s cap wrapper yes yes false) ?_ .done
  exact Rejections.then_iff.mpr ⟨rfl,_,_,_,_,_,_,callback handler,rejected,cell,rfl,_,action,rfl,rfl⟩

theorem schedule_discard (live : PromiseAudit.Installed r h i)
    (cell : h.objects wrapper = some (plain r s)) (fresh : h.objects yes = none)
    (cap : PromiseCapability) :
    let prepared := PromiseAudit.close h r yes (.thunk .undefined false) 1
    Runs dispatch h (do
      let wrapped ← (promiseResolve r r.promiseConstructor (.object wrapper)).capture
      ifAbruptRejectPromise r cap wrapped fun obj => do
        let unwrap ← createPromiseClosure r (.thunk .undefined false) 1
        AsyncFn.attach r cap obj unwrap .undefined)
      (registered r prepared s cap wrapper yes yes false) (.ok (.object cap.promise)) := by
  intro prepared
  have adoption := AsyncFromSyncAudit.intrinsic (caller := initial) (opts := opts) live cell
  have added : Extends h prepared := Extends.closure fresh _ _ _
  have handler : PromiseAudit.Code r prepared yes (.promiseClosure (.thunk .undefined false)) :=
    (PromiseAudit.closure_entry (PromiseAudit.closed ..)).code
  apply Runs.bind_normal adoption.capture
  apply Runs.bind_normal (PromiseAudit.create_closure (caller := initial) (opts := opts)
    r (.thunk .undefined false) 1 fresh)
  exact register_discard (added.1 _ _ cell) handler cap

theorem discard_job (handler : PromiseAudit.Code r h fn (.promiseClosure (.thunk .undefined false)))
    (value : Value) (ready : Cap r h cap id) :
    let last := delivered r h cap.promise id false .undefined
    Runs dispatch h (runPromiseJob r (AsyncFromSyncAudit.reaction cap false fn value))
      last (.ok (some .undefined)) ∧
    last.objects cap.promise = some (plain r (.fulfilled .undefined)) ∧ Spent last id ∧
    last.promiseJobs = h.promiseJobs := by
  intro last
  have job : Runs dispatch h (hostCallJobCallback r.browser ⟨fn,none⟩ .undefined [value])
      h (.ok .undefined) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr (discard handler _ _)
  have settle := send (caller := initial) (opts := opts) (v := .undefined)
    ready.pair.resolve ready.pending ready.openPair (by intro _ _ eq; contradiction)
  obtain ⟨cell,spent,_,_,jobs,_⟩ := delivered_at r h cap.promise id false .undefined
  exact ⟨Runs.bind_normal job.capture (Runs.bind_normal settle .done),cell,spent,jobs⟩

end Ecma262.Runtime.IteratorConstructors
