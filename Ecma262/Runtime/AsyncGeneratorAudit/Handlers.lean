module

public import Ecma262.Runtime.AsyncGeneratorAudit.Subscription
public import Ecma262.Runtime.PromiseHandlers.Methods

@[expose] public section

namespace Ecma262.Runtime.AsyncGeneratorAudit
open ReferenceRecords
open AsyncGenerator (Phase)
open ArgumentAudit (followed_assoc)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {g id : ObjectId}
  {c : Cell} {s : GeneratorSlots} {op : GeneratorMethod} {v : Value}
  {cap : PromiseCapability} {q : List GeneratorRequest} {req : GeneratorRequest}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy


open PromiseAudit (Code)
open PromiseAudit.States (finish factory vacant capAt Spent)
open RealmStages (Clear)
variable {i k j : Nat} {fn p : ObjectId} {reason recv : Value} {side : Bool}

/-- The two closures installed by AwaitReturn are real builtin calls.
The invocation pushes its own context, pops the pending head, completes
it and drains again, then restores the caller's context on either outcome. -/
theorem invoke (code : Code r h fn (.generatorAwaitReturn g side)) (atG : At h g c s)
    (state : s.state = .drainingQueue) (head : s.queue = req :: q) (args : List Value) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn
        (followed (proceed dispatch r g c s q req.capability (response side (argument args 0)))
          (fun _ => success .undefined)) h f out := by
  have body : builtinCall r fn (.generatorAwaitReturn g side) recv args opts =
      generatorAwaitReturnReaction r g side (argument args 0) := rfl
  rw [PromiseHandlers.invoke_code code (congrArg (run dispatch) body)]
  have here : At (WeakConstructors.enter h r fn) g c s := ⟨atG.live,atG.slots⟩
  have eq : run dispatch (generatorAwaitReturnReaction r g side (argument args 0))
      (WeakConstructors.enter h r fn) =
      followed (proceed dispatch r g c s q req.capability (response side (argument args 0)))
        (fun _ => success .undefined) (WeakConstructors.enter h r fn) := by
    funext last report
    exact propext (reaction here state head)
  cases out <;> simp only [ArrayPublic.observe] <;> exact by rw [←eq]

def raising (r : Realm) (fn : ObjectId) : Cell :=
  {base := (Ordinary.create (some r.promiseProto)).put (key "constructor")
     ⟨.accessor (some fn) none,false,true⟩, promise := some ⟨.pending [] [],false⟩}

/-- A pending promise can synchronously throw in PromiseResolve through
a getter for its own constructor. Use an actual throwing closure. -/
theorem getter_throws (live : h.objects p = some (raising r fn))
    (code : Code r h fn (.promiseClosure (.thunk reason true))) :
    PromiseAudit.promise dispatch r r.promiseConstructor (.object p) h h
      (.error (.thrown reason)) := by
  have getter : Runs dispatch h (get p (key "constructor")) h (.error (.thrown reason)) := by
    let k := key "constructor"
    refine .step (.invoke live (body := ordinaryGet p k (.object p)) rfl ?_) .done
    refine .step (.invoke live (body := .done ((raising r fn).base.own k)) rfl .done) ?_
    have throw : Runs dispatch h (call (.object fn) (.object p) []) h (.error (.thrown reason)) :=
      (PromiseHandlers.restore_call code).mpr ⟨rfl,rfl⟩
    exact throw
  unfold PromiseAudit.promise
  refine .inl ⟨h,true,PromiseAudit.positive.mpr ⟨rfl,p,rfl,_,live,rfl⟩,?_⟩
  simp only [ite_true,ArgumentAudit.expectObject,followed_success]
  exact .inr ⟨_,Conventions.method_iff.mp getter,rfl⟩


/-- End-to-end synchronous return failure. An initially empty drain is
reentered with return(value), the constructor getter throws and the new
promise is actually rejected with that value. No job is enqueued. -/
theorem reentry_return (atG : At h g c s) (async : s.asynchronous = true)
    (brand : s.brand = none) (state : s.state = .drainingQueue) (emptyQ : s.queue = [])
    (promises : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (live : h.objects p = some (raising r fn))
    (code : Code r h fn (.promiseClosure (.thunk reason true))) (disjoint : fn ≠ g) :
    let after := reentered r h g c s .returnValue (.object p) k j
    let cap := capAt k
    let d := ecmaDispatch initial opts
    Runs d h (asyncGeneratorMethod r .returnValue (.object g) (.object p))
      after (.ok (.object cap.promise)) ∧
    ∃ last, Runs d after (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.objects cap.promise = some (PromiseAudit.States.plain r (.rejected reason)) ∧
      Spent last ⟨j+1⟩ ∧ last.rejectionEvents = after.rejectionEvents ++ [(cap.promise,false)] ∧
      last.promiseJobs = h.promiseJobs ∧ ∃ lastCell, At last g lastCell {s with state := .completed} := by
  apply reentry_rejects atG async brand state emptyQ promises clear free .returnValue (.object p) reason
  refine .inr ⟨rfl,?_⟩
  obtain ⟨_,ext,_⟩ := factory (caller := initial) (opts := opts) promises clear free
  have apart : p ≠ g := by
    rintro rfl
    have same := Option.some.inj (atG.live.symm.trans live)
    subst c
    cases atG.slots
  apply getter_throws (fn := fn)
  · exact (Heap.get_other _ _ _ _ apart).trans (ext.1 _ _ live)
  · obtain ⟨_,there,typ⟩ := (ext.thenCode code).live
    exact ⟨_,(Heap.get_other _ _ _ _ disjoint).trans there,typ⟩

end Ecma262.Runtime.AsyncGeneratorAudit
