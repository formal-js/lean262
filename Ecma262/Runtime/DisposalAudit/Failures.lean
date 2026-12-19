module

public import Ecma262.Runtime.DisposalAudit.Timing
public import Ecma262.Runtime.AsyncFunctionAuditSettlement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open StackConstructors StackConstructors.Async
open RegExpInstances (OrdinaryMethods)
open ExpressionCoverage.StaticSeries.Resources
open AsyncFunctionAudit PromiseAudit PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Starting with a rejection, visit a prefix of older registrations in
disposal order. An absent method records a pending await. Every callback
in this prefix throws before returning, so each new error suppresses the
previous one without a suspension in between. The callback may modify
the heap. Only the allocation made *after* it returns has to be fresh. -/
inductive Failures (δ : Dispatch) (r : Realm) :
    List DisposableResource → Bool → Value → Heap → Bool → Value → Heap → Prop where
  | nil : Failures δ r [] flag err h flag err h
  | skip (tail : Failures δ r xs true prior h flag err final) :
      Failures δ r (marker :: xs) needs prior h flag err final
  | failed (callRun : Runs δ h (call (.object fn) ((value.map Value.object).getD .undefined))
        mid (.error (.thrown v)))
      (free : mid.objects error = none)
      (tail : Failures δ r xs needs (.object error) (combined r mid error v prior) flag err final) :
      Failures δ r (resource value fn :: xs) needs prior h flag err final

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {i j : Nat}
  {prior err v : Value} {xs rest : List DisposableResource} {needs flag : Bool}
  {ctx waiting : ExecutionContext} {cap : PromiseCapability} {opts : ScriptSyntax.Options}
  {fn : ObjectId} {value : Option ObjectId} {id : RecordId}

private theorem suppress (ordinary : OrdinaryMethods δ) (fresh : h.objects error = none)
    (r : Realm) (v prior : Value) :
    Runs δ h (disposalError r (.throw prior) v) (combined r h error v prior)
      (.ok (.throw (.object error))) := by
  change ReferenceRecords.run δ _ _ _ _
  rw [Disposal.run_replace]
  exact (combine ordinary fresh r v prior).1

/-- A single chain of immediate throws can prefix either another suspension
or a terminal return. It never skips the first unaffected registration. -/
theorem Failures.prefix (ordinary : OrdinaryMethods δ)
    (trace : Failures δ r xs needs prior h flag err mid)
    (run : Runs δ mid (finishTask r (cursor r rest (flag,true,.throw err))) final out) :
    Runs δ h (finishTask r (cursor r (xs ++ rest) (needs,true,.throw prior))) final out := by
  induction trace with
  | nil => exact run
  | skip tail ih =>
    rw [List.cons_append,skip_marker]
    exact ih run
  | failed called fresh tail ih =>
    rw [List.cons_append,next,task_bind]
    apply Runs.bind_normal called.capture.capture
    change Runs δ _ (finishTask r ((disposalError r (.throw _) _).bind _)) _ _
    rw [task_bind]
    apply Runs.bind_normal (suppress ordinary fresh r _ _).capture
    exact ih run

theorem Failures.wait (ordinary : OrdinaryMethods δ)
    (trace : Failures δ r xs needs prior h flag err mid)
    (pause : Suspends δ mid (finishTask r (cursor r rest (flag,true,.throw err))) final point k) :
    Suspends δ h (finishTask r (cursor r (xs ++ rest) (needs,true,.throw prior))) final point k := by
  induction trace with
  | nil => exact pause
  | skip tail ih =>
    rw [List.cons_append,skip_marker]
    exact ih pause
  | failed called fresh tail ih =>
    rw [List.cons_append,next,task_bind]
    apply SimpleAudit.before called.capture.capture
    change Suspends δ _ (finishTask r ((disposalError r (.throw _) _).bind _)) _ _ _
    rw [task_bind]
    apply SimpleAudit.before (suppress ordinary fresh r _ _).capture
    exact ih pause

theorem Failures.finish (ordinary : OrdinaryMethods δ)
    (trace : Failures δ r xs needs prior h flag err mid) :
    Runs δ h (finishTask r (cursor r xs (needs,true,.throw prior))) mid (.ok (.throw err)) := by
  rw [←List.append_nil xs]
  apply trace.prefix ordinary
  cases flag <;> exact .done


def continuing (r : Realm) (xs : List DisposableResource) (needs : Bool) (c : Completion) :=
  fun answer => finishTask r (resume r xs (needs,true,c) answer)

def claimed (r : Realm) (h : Heap) (fn : ObjectId) (i : Nat) (ctx : ExecutionContext) :=
  let entry := AsyncFunctionAudit.take (entered r fn h) i
  {entry with contexts := ctx :: entry.contexts}

def returningToReaction (r : Realm) (h : Heap) (fn : ObjectId) (last : Heap) :=
  {last with contexts := (entered r fn h).contexts}

/-- The actual rejection reaction invokes the parked disposer. When the
remaining calls throw synchronously, the original stack promise is
rejected with the outermost suppressed error. There is no extra await
even if the remaining registrations include nullish values. The initial
promise shape here states that no observer has subscribed during the
callbacks. Aliases to live objects need not be preserved across user code. -/
theorem reject_after_failures
    (code : Code r h fn (.promiseClosure (.resume i true)))
    (ordinary : h.generatorAwaits i = none)
    (saved : h.suspensions i = some ⟨ctx,cap,continuing r xs false normal⟩)
    (trace : Failures (ecmaDispatch caller opts) r xs false prior
      (claimed r h fn i ctx) flag err mid)
    (pair : Pair r (returningToReaction r h fn mid) id cap.resolve cap.reject)
    (live : mid.objects cap.promise = some (initial r.promiseProto))
    (valid : Available (returningToReaction r h fn mid) id cap.promise) :
    let final := delivered r (returningToReaction r h fn mid) cap.promise id true err
    Runs (ecmaDispatch caller opts) h (call (.object fn) .undefined [prior])
      {final with contexts := h.contexts} (.ok .undefined) ∧
    hasState final cap.promise (.rejected err) ∧ Spent final id ∧
    final.promiseJobs = mid.promiseJobs := by
  intro final
  obtain ⟨settled,state,spent,_,jobs⟩ :=
    settlement (caller := caller) (opts := opts) (cap := cap) pair live valid
      (.thrown err) (by intro bad; cases bad)
  refine ⟨?_,state,spent,jobs⟩
  apply (reaction code ordinary prior).mpr
  refine ⟨_,final,saved,.finish ?_ settled,rfl,rfl⟩
  exact trace.finish (RegExpInstances.ecma _ _ _ _)

/-- After a rejection a *normal* return from an older method still
performs Await. The next saved frame keeps the very same promise and
the accumulated throw, and resumes with the remaining older resources. -/
theorem reject_then_wait {older : ObjectId} {after : Heap} {host : Host}
    {policy : Option Sort.Policy}
    (code : Code r h fn (.promiseClosure (.resume i true)))
    (ordinary : h.generatorAwaits i = none)
    (saved : h.suspensions i =
      some ⟨ctx,cap,continuing r (xs ++ resource value older :: rest) false normal⟩)
    (trace : Failures (ecmaDispatch caller opts host policy) r xs false prior
      (claimed r h fn i ctx) flag err mid)
    (called : Runs (ecmaDispatch caller opts host policy) mid
      (call (.object older) ((value.map Value.object).getD .undefined)) after (.ok v))
    (ready : Runs (ecmaDispatch caller opts host policy) after
      (Interfaces.prepareAwait r v) final (.ok j))
    (top : final.contexts = waiting :: (entered r fn h).contexts)
    (free : final.suspensions j = none) :
    let k := continuing r rest flag (.throw err)
    let result := Async.save final h.contexts j waiting cap k
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) .undefined [prior])
      result (.ok .undefined) ∧
    result.suspensions j = some ⟨waiting,cap,k⟩ ∧ result.objects = final.objects := by
  intro k result
  refine ⟨?_,ite_eq_left rfl,rfl⟩
  apply (reaction code ordinary prior).mpr
  refine ⟨_,Async.save final (entered r fn h).contexts j waiting cap k,saved,
    .wait ?_ top free,rfl,rfl⟩
  exact trace.wait (rest := resource value older :: rest) (RegExpInstances.ecma _ _ _ _)
    (suspend_next called ready)

end Ecma262.Runtime.DisposalAudit
