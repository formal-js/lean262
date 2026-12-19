module

public import Ecma262.Runtime.PromiseIteration.Trace

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open ArgumentAudit (expectObject run_object_required sync run_sync inspect run_inspect)
open AsyncFromSyncAudit (check run_check decline)
open PromiseAudit (capability run_capability capability_iff Has positive)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {ctor resolve : ObjectId}
    {kind : Combinator} {cap : PromiseCapability} {items recv : Value}

/-- GetPromiseResolve is a single ordinary Get followed by a callability
check on that Get's result, in the heap left by the Get. -/
def getResolve (δ : Dispatch) (ctor : ObjectId) : Effect ObjectId :=
  followed (method δ ctor (.get (key "resolve") (.object ctor))) fun fn =>
  followed (slot Cell.callable fn) fun ok =>
    if ok then expectObject fn else ReferenceRecords.failure .typeError

theorem run_resolve : run δ (getPromiseResolve ctor) = getResolve δ ctor := by
  simp only [getPromiseResolve,getResolve,Runtime.get,Bind.bind,run_bind,run_invoke,run_callable]
  apply congrArg (followed _)
  funext v
  apply congrArg (followed _)
  funext ok
  cases ok
  · exact run_raise _
  · exact run_object_required _

theorem resolve_ok : getResolve δ ctor h f (.ok resolve) ↔
    method δ ctor (.get (key "resolve") (.object ctor)) h f (.ok (.object resolve)) ∧
    Has f Cell.callable resolve := by
  constructor
  · intro act
    obtain ⟨_,_,get,rest⟩ := followed_ok.mp act
    obtain ⟨_,ok,test,after⟩ := followed_ok.mp rest
    cases ok
    · cases after.2
    obtain ⟨rfl,o,rfl,yes⟩ := positive.mp test
    obtain ⟨rfl,eq⟩ := after
    cases eq; exact ⟨get,yes⟩
  · rintro ⟨get,yes⟩
    exact .inl ⟨_,_,get,.inl ⟨_,true,positive.mpr ⟨rfl,_,rfl,yes⟩,rfl,rfl⟩⟩

theorem resolve_error : getResolve δ ctor h f (.error e) ↔
    method δ ctor (.get (key "resolve") (.object ctor)) h f (.error e) ∨
    ∃ fn, method δ ctor (.get (key "resolve") (.object ctor)) h f (.ok fn) ∧
      slot Cell.callable fn f f (.ok false) ∧ e = .fault .typeError := by
  rw [getResolve,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,fn,get,rest⟩
    rcases followed_error.mp rest with bad|⟨_,ok,test,after⟩
    · cases fn <;> simp [slot,success,followed_error,objectSlot] at bad
    cases ok
    · obtain ⟨rfl,eq⟩ := after
      cases eq
      have same : ∀ {x : Value} {h f : Heap}, slot Cell.callable x h f (.ok false) → f = h := by
        intro x h f act
        cases x <;> first | exact act.1 | skip
        obtain ⟨_,_,⟨_,_,rfl,_⟩,rfl,_⟩ := followed_ok.mp act; rfl
      cases same test
      exact ⟨fn,get,test,rfl⟩
    · obtain ⟨_,_,rfl,_⟩ := positive.mp test; cases after.2
  · rintro ⟨fn,get,test,rfl⟩
    exact ⟨_,_,get,.inl ⟨_,false,test,rfl,rfl⟩⟩

def begin (δ : Dispatch) (r : Realm) (kind : Combinator) (ctor : ObjectId)
    (items : Value) (cap : PromiseCapability) : Effect Value :=
  inspect (getResolve δ ctor) fun methodResult =>
  check δ r cap methodResult fun resolve =>
  inspect (sync δ r items) fun obtained =>
  check δ r cap obtained fun it =>
  followed (perform δ r kind it ctor cap resolve) (finish δ r cap)

/-- Only capability construction is outside the rejection boundary.
The object demand is redundant after successful capability construction,
as shown by separate_iff. -/
def combined (δ : Dispatch) (r : Realm) (kind : Combinator) (recv items : Value) : Effect Value :=
  followed (capability δ r recv) fun cap =>
  followed (expectObject recv) fun ctor => begin δ r kind ctor items cap

theorem run_combined (arrays : TemplateAudit.Arrays δ) :
    run δ (promiseCombine r kind recv items) = combined δ r kind recv items := by
  simp only [promiseCombine,combined,begin,Bind.bind]
  rw [run_bind,run_capability]
  apply congrArg (followed _)
  funext cap
  rw [run_bind,run_object_required]
  apply congrArg (followed _)
  funext ctor
  simp only [run_inspect,run_check,run_resolve,run_sync]
  cases kind <;> simp only [perform,performPromiseAll,performPromiseAllSettled,performPromiseAny,
    run_bind,run_counted arrays,run_race,run_finish]

theorem separate_iff : combined δ r kind recv items h f out ↔
    (∃ e, capability δ r recv h f (.error e) ∧ out = .error e) ∨
    ∃ m ctor cap, recv = .object ctor ∧ capability δ r recv h m (.ok cap) ∧
      begin δ r kind ctor items cap m f out := by
  constructor
  · rintro (⟨_,_,made,after⟩|bad)
    · have raw := made
      rw [← run_capability] at raw
      obtain ⟨ctor,_,_,_,rfl,_⟩ := capability_iff.mp raw
      rw [expectObject,followed_success] at after
      exact .inr ⟨_,ctor,_,rfl,made,after⟩
    · exact .inl bad
  · rintro (bad|⟨_,ctor,_,rfl,made,after⟩)
    · exact .inr bad
    · exact .inl ⟨_,_,made,.inl ⟨_,ctor,⟨rfl,rfl⟩,after⟩⟩

/-- The first two failures reject immediately. The third path has
already cached the resolve function and opened a fresh iterator. Its
perform result decides whether a close is required. -/
theorem begin_iff : begin δ r kind ctor items cap h f out ↔
    (∃ m e, getResolve δ ctor h m (.error e) ∧ decline δ r cap e m f out) ∨
    ∃ m resolve, getResolve δ ctor h m (.ok resolve) ∧
      ((∃ a e, sync δ r items m a (.error e) ∧ decline δ r cap e a f out) ∨
       ∃ a it b reply, sync δ r items m a (.ok it) ∧ it.done = false ∧
         perform δ r kind it ctor cap resolve a b (.ok reply) ∧ finish δ r cap reply b f out) := by
  constructor
  · rintro ⟨_,e|fn,get,more⟩
    · exact .inl ⟨_,_,get,more⟩
    refine .inr ⟨_,_,get,?_⟩
    obtain ⟨_,e|it,acquire,tail⟩ := more
    · exact .inl ⟨_,_,acquire,tail⟩
    rcases tail with ⟨_,_,body,finishStep⟩|⟨_,bad,_⟩
    · exact .inr ⟨_,_,_,_,acquire,sync_open acquire,body,finishStep⟩
    obtain ⟨_,eq⟩ := captured bad
    cases eq
  · rintro (⟨_,_,get,bad⟩|⟨_,_,get,(⟨_,_,acquire,bad⟩|⟨_,_,_,_,acquire,_,body,last⟩)⟩)
    · exact ⟨_,_,get,bad⟩
    · exact ⟨_,_,get,_,_,acquire,bad⟩
    · exact ⟨_,_,get,_,_,acquire,.inl ⟨_,_,body,last⟩⟩

end Ecma262.Runtime.PromiseIteration
