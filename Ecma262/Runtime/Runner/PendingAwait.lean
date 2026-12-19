module

public import Ecma262.Runtime.AsyncFunctionAuditSuspension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.PendingAwait

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def Job (h : Heap) (i : Nat) : Prop :=
  ∃ job reaction arg handler realm,
    h.promiseJobs.getLast? = some job ∧ job.job = .reaction reaction arg ∧
    reaction.handler = some handler ∧
    PromiseAudit.Code realm h handler.callback (.promiseClosure (.resume i reaction.reject))

/-- Await has queued a reaction but there is no saved continuation
at the reserved index in this heap. -/
def Pending (last : Heap) (index : Nat) : Prop :=
  last.nextSuspension = index + 1 ∧ last.suspensions index = none ∧
      last.generatorAwaits index = none ∧ Job last index

/-- The queued handler is a real callable built-in. At precisely the
observed heap it cannot produce a normal response, even if called
directly with the queued argument. This does not run a job mid-call. -/
theorem pending_callback {h : Heap} {i : Nat} (atWait : Pending h i)
    (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy) :
    ∃ job reaction arg handler,
      h.promiseJobs.getLast? = some job ∧ job.job = .reaction reaction arg ∧
      reaction.handler = some handler ∧ ∀ final result,
      ¬ Runs (ecmaDispatch caller opts host policy) h
        (call (.object handler.callback) .undefined [arg]) final (.ok result) := by
  obtain ⟨_,free,ordinary,job,react,arg,handler,_,last,item,handlerEq,code⟩ := atWait
  refine ⟨job,react,arg,handler,last,item,handlerEq,?_⟩
  intro final result run
  obtain ⟨_,_,saved,_⟩ := (AsyncFunctionAudit.reaction code ordinary arg).mp run
  rw [free] at saved
  contradiction

private def checkJob (h : Heap) (index : Nat) : Option (PLift (Job h index)) := do
  match tail : h.promiseJobs.getLast? with
  | none => none
  | some job =>
    match task : job.job with
    | .reaction reaction arg =>
      match cb : reaction.handler with
      | none => none
      | some handler =>
        match found : h.objects handler.callback with
        | none => none
        | some fn =>
          match flavor : fn.flavor with
          | .builtin (.promiseClosure (.resume i reject)) =>
            match owner : fn.realm with
            | none => none
            | some r =>
              if same : i = index ∧ reject = reaction.reject ∧ fn.callable = true then
                some ⟨⟨job,reaction,arg,handler,r,tail,task,cb,⟨fn,found,by
                  rw [flavor,same.1,same.2.1],owner,same.2.2⟩⟩⟩
              else none
          | _ => none
    | _ => none

def inspect (last : Heap) (index : Nat) : Except String (PLift (Pending last index)) := do
  if fresh : last.nextSuspension = index + 1 then
    match free : last.suspensions index with
    | none =>
      match gen : last.generatorAwaits index, checkJob last index with
      | none, some job => return ⟨⟨fresh,free,gen,job.down⟩⟩
      | _, _ => throw "missing reaction job or unexpected generator continuation"
    | some _ => throw "await continuation already installed"
  else throw "unreserved suspension"

end Ecma262.Runtime.Runner.PendingAwait
