module

public import Ecma262.Runtime.HostLayer.Rejections.Registration
public import Ecma262.Runtime.Interfaces
public import Ecma262.Runtime.ModuleEval

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Rejections

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {h f : Heap} {obj : ObjectId} {c : Cell} {r : Realm}
    {v reason : Value} {i : Nat} {slots : PromiseSlots} {flag : Bool}

/-- Await does not suspend until registration, including the handle
notification and job enqueue in the rejected case, has finished. -/
def Prepared (δ : Dispatch) (r : Realm) (h f : Heap) (v : Value) (i : Nat)
    (obj : ObjectId) (after : Heap) (slots : PromiseSlots) : Prop :=
  ∃ resolved first yes second no left a b c,
    Runs δ h (promiseResolve r r.promiseConstructor v) resolved (.ok obj) ∧
    i = resolved.nextSuspension ∧
    Runs δ {resolved with nextSuspension := resolved.nextSuspension + 1}
      (createPromiseClosure r (.resume i false) 1) first (.ok yes) ∧
    Runs δ first (createPromiseClosure r (.resume i true) 1) second (.ok no) ∧
    Runs δ second (promiseHandler r.browser (.object yes)) left (.ok a) ∧
    Runs δ left (promiseHandler r.browser (.object no)) after (.ok b) ∧
    after.objects obj = some c ∧ c.promise = some slots ∧
    Installed δ r obj after f c slots none a b .undefined

theorem prepared_iff :
    Runs δ h (Interfaces.prepareAwait r v) f (.ok i) ↔
      ∃ obj after slots, Prepared δ r h f v i obj after slots := by
  constructor
  · intro run
    unfold Interfaces.prepareAwait at run
    obtain ⟨resolved,obj,resolve,more⟩ := SourceSuccess.bind_ok run
    obtain ⟨_,index,reserved,more⟩ := SourceSuccess.bind_ok more
    obtain ⟨rfl,eq⟩ := witnessed (issue_iff.mp reserved)
    cases eq
    obtain ⟨first,yes,mkYes,more⟩ := SourceSuccess.bind_ok more
    obtain ⟨second,no,mkNo,more⟩ := SourceSuccess.bind_ok more
    obtain ⟨_,_,registered,done⟩ := SourceSuccess.bind_ok more
    cases done
    obtain ⟨_,left,a,after,b,c,s,onYes,onNo,found,current,installed⟩ := then_iff.mp registered
    exact ⟨obj,after,s,resolved,first,yes,second,no,left,a,b,c,resolve,rfl,mkYes,mkNo,
      onYes,onNo,found,current,installed⟩
  · rintro ⟨obj,after,s,resolved,first,yes,second,no,left,a,b,c,resolve,rfl,mkYes,mkNo,
      onYes,onNo,found,current,installed⟩
    have registered : Runs δ second (performPromiseThen r obj (.object yes) (.object no)) f
        (.ok .undefined) :=
      registration_iff.mpr ⟨left,a,after,b,c,s,onYes,onNo,found,current,installed⟩
    unfold Interfaces.prepareAwait
    exact Runs.bind_normal resolve (Runs.bind_normal (.step .reserveSuspension .done)
      (Runs.bind_normal mkYes (Runs.bind_normal mkNo (Runs.bind_normal registered .done))))

/-- No assumption of purity is made about PromiseResolve or the host
callbacks. Their effects are in the prefix before the final observation. -/
theorem await_events {after : Heap} (path : Prepared δ r h f v i obj after slots)
    (k : Value → Program α) :
    h.rejectionEvents <+: after.rejectionEvents ∧
    f.rejectionEvents = after.rejectionEvents ++ handledEvents obj slots ∧
    Suspends δ h (Program.bind (await r v) k) f (.awaitAt i)
      (fun answer => Program.bind (.endWith answer) k) := by
  have ready := prepared_iff.mpr ⟨obj,after,slots,path⟩
  obtain ⟨resolved,_,_,_,_,_,_,_,_,resolve,_,mkYes,mkNo,onYes,onNo,_,_,installed⟩ := path
  have prior : resolved.rejectionEvents <+: after.rejectionEvents :=
    (history mkYes).trans ((history mkNo).trans ((history onYes).trans (history onNo)))
  exact ⟨(history resolve).trans prior,(installed_events installed).1,Interfaces.await_then ready k⟩

def moduleRejection (h : Heap) (obj : ObjectId) (c : Cell) (reason : Value) (flag : Bool) :=
  (notify h obj flag .handle).set obj (settled c (.rejected reason) true)

theorem module_events (h : Heap) (obj : ObjectId) (c : Cell) (reason : Value) (flag : Bool) :
    let finish := moduleRejection h obj c reason flag
    finish.rejectionEvents = h.rejectionEvents ++ emitted obj flag .handle ∧
      finish.promiseJobs = h.promiseJobs ∧
      finish.objects obj = some (settled c (.rejected reason) true) := by
  intro finish
  refine ⟨notify_events _ _ _ _,?_,by simp [finish,moduleRejection,Heap.set]⟩
  cases flag <;> rfl

/-- EvaluateModuleSync is the third direct caller of the tracker. The
synthetic Evaluate method may itself have effects. A pending result or
a non-promise cannot witness the settled-promise assertion. -/
def SyncResult (h f : Heap) (obj : ObjectId) (c : Cell) (out : Outcome Unit) : Prop :=
  match c.promise with
  | some ⟨.fulfilled _,_⟩ => f = h ∧ out = .ok ()
  | some ⟨.rejected value,handled⟩ =>
    f = moduleRejection h obj c value handled ∧ out = .error (.thrown value)
  | _ => False

theorem sync_iff {synthetic : ModuleEval.Synthetic} {m : ModuleId} {rec₀ : ModuleRecord}
    {out : Outcome Unit} (live : h.modules m = some rec₀) (acyclic : rec₀.cyclic = false) :
    Runs δ h (evaluateModuleSync synthetic m) f out ↔
      (∃ mid promise cell, Runs δ h (synthetic m) mid (.ok promise) ∧
        mid.objects promise = some cell ∧ SyncResult mid f promise cell out) ∨
      (∃ err, Runs δ h (synthetic m) f (.error err) ∧ out = .error err) := by
  have start {k : ModuleRecord → Program Unit} :
      Runs δ h (Program.bind (readModule m) k) f out ↔ Runs δ h (k rec₀) f out := by
    constructor
    · intro run
      cases run with
      | step cmd tail =>
        obtain ⟨_,found,rfl,rfl⟩ := Fields.storage cmd
        rw [live] at found
        cases found
        exact tail
    · exact fun tail => .step (.readModule live) tail
  simp only [evaluateModuleSync,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    start,acyclic,Bool.false_eq_true,ite_false]
  rw [Conventions.question_iff]
  apply or_congr_left
  apply exists_congr; intro mid
  apply exists_congr; intro promise
  rw [read_then,← exists_and_left]
  apply exists_congr; intro cell
  apply and_congr_right; intro _
  apply and_congr_right; intro seen
  unfold SyncResult
  cases slot : cell.promise with
  | none => exact iff_false_intro EnvironmentRecords.no_required
  | some s =>
    rcases s with ⟨_ | value | reason,handled⟩
    · exact iff_false_intro EnvironmentRecords.no_required
    · exact EnvironmentRecords.finish_iff
    · constructor
      · intro run
        cases handled
        · cases run with
          | step cmd tail =>
            obtain ⟨rfl,rfl⟩ := witnessed cmd
            cases tail with
            | step write done =>
              obtain ⟨_,rfl,rfl⟩ := witnessed write
              cases done
              exact ⟨rfl,rfl⟩
        · cases run with
          | step write done =>
            obtain ⟨_,rfl,rfl⟩ := witnessed write
            cases done
            exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        cases handled
        · exact .step .trackRejection (.step (.write seen) .done)
        · exact .step (.write seen) .done

open WeakProcessing

/-- The diagnostic journal is not a kept-alive list. Validity of
hypothetical futures is a host parameter, so the collector statement
below requires the host not to root a promise through this journal. -/
def observed (w : World) (agent : Nat) (obj : ObjectId) : World :=
  fun i => if i = agent then event (w i) obj .handle else w i

theorem handle_collect {w w' : World} {agent : Nat} {valid : ValidFuture}
    (observer : ∀ xs future, valid (observed w agent obj) xs future → valid w xs future)
    (gc : Collect valid w w') :
    Collect valid (observed w agent obj) (observed w' agent obj) := by
  cases gc with
  | clear xs jobs allowed dead ok =>
    have commute : observed (fun i => clearHeap (w i) xs (jobs i)) agent obj =
        fun i => clearHeap (observed w agent obj i) xs (jobs i) := by
      funext i
      unfold observed
      split <;> rfl
    rw [commute]
    refine .clear xs jobs allowed (fun yes => dead ?_) ?_
    · rcases yes with ⟨a,v,mem,kept⟩ | ⟨future,possible,seen⟩
      · have same : (observed w agent obj a).keptAlive = (w a).keptAlive := by
          unfold observed
          split <;> rfl
        exact .inl ⟨a,v,mem,same ▸ kept⟩
      · exact .inr ⟨future,observer xs future possible,seen⟩
    · intro i
      unfold observed
      split <;> exact ok i

end Ecma262.Runtime.HostLayer.Rejections
