module

public import Ecma262.Runtime.AsyncFunctionAuditReturn

@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open PromiseAudit PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {h f : Heap} {o : ObjectId} {cap : PromiseCapability}
    {opts : ScriptSyntax.Options} {ctx : ExecutionContext} {id : RecordId}
    {v : Value} {i k j n : Nat} {reject : Bool}

/-- Reaction job for a suspended `return await`. Host callback dispatch,
removal of the old suspension, restoration of the captured context and
the resolving pair's consumption all occur in this execution. -/
theorem Waiting.job (info : Waiting r h cap id k n reject ctx) (direct : Direct reject v)
    (jobRealm : Realm) :
    ∃ last, Runs (ecmaDispatch caller opts) h
      (runPromiseJob jobRealm (.reaction (continuation k reject) v)) last (.ok none) ∧
      last.suspensions n = none ∧ hasState last cap.promise (outcome reject v) ∧
      Spent last id ∧ last.promiseJobs = h.promiseJobs ∧ last.contexts = h.contexts := by
  let δ := ecmaDispatch caller opts
  let fn := handler k reject
  let start := take (entered r fn h) n
  let final := delivered r start cap.promise id reject v
  let last := {final with contexts := h.contexts}
  obtain ⟨result,side,done⟩ := responded r reject v
  have pair : Pair r start id cap.resolve cap.reject := same_code (h := h) (fun _ _ x => x) info.pair
  obtain ⟨send,state,spent,_,jobs⟩ :=
    settlement (caller := caller) (opts := opts) (cap := cap) pair info.pending info.valid side direct
  have again : AsyncRun δ start ctx cap (response r (answer reject v)) final := by
    rw [done]
    exact .finish .done send
  have callStep : Runs δ h (call (.object fn) .undefined [v]) last (.ok .undefined) :=
    (reaction info.code info.ordinary v).mpr ⟨_,final,info.paused,again,rfl,rfl⟩
  have hostStep : Runs δ h (hostCallJobCallback jobRealm.browser ⟨fn,none⟩ .undefined [v])
      last (.ok .undefined) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr callStep
  obtain ⟨c,flag,found,slot⟩ := state
  refine ⟨last,Runs.bind_normal hostStep.capture .done,?_,⟨c,flag,found,slot⟩,spent,jobs,rfl⟩
  have removed : start.suspensions n = none := (taken ..).1
  cases reject <;> exact removed

theorem Waiting.prepare (info : Waiting r h cap id k n reject ctx)
    (stack : ContextStack) (jobs : List ScheduledPromiseJob) :
    Waiting r {h with contexts := stack,promiseJobs := jobs} cap id k n reject ctx :=
  ⟨info.paused,info.ordinary,preserve info.code rfl,info.pending,
    same_code (h := h) (fun _ _ x => x) info.pair,info.valid⟩

/-- Once this job is oldest and the host has prepared a stack with the
correct origin, execution preserves all later jobs. No fairness or
eventual scheduling assumption is used. -/
theorem Waiting.oldest (info : Waiting r h cap id k n reject ctx)
    (direct : Direct reject v) (owner : ScriptOrModule → Realm)
    {origin : Option ScriptOrModule} {stack : ContextStack} {rest : List ScheduledPromiseJob}
    (idle : h.contexts = [])
    (first : h.promiseJobs = ⟨.reaction (continuation k reject) v,some r,origin⟩ :: rest)
    (ready : PreparedForJob owner ⟨.reaction (continuation k reject) v,some r,origin⟩ stack) :
    ∃ f, RunPromiseJob (ecmaDispatch caller opts) owner r h
      ⟨.reaction (continuation k reject) v,some r,origin⟩ f ∧
      f.suspensions n = none ∧ hasState f cap.promise (outcome reject v) ∧
      Spent f id ∧ f.promiseJobs = rest ∧ f.contexts = [] := by
  obtain ⟨last,ran,removed,⟨c,flag,found,slot⟩,spent,same,_⟩ :=
    (info.prepare stack rest).job (caller := caller) (opts := opts) direct
      ((stack.head?.map ExecutionContext.realm).getD r)
  exact ⟨_,.run idle first ready ran,removed,⟨c,flag,found,slot⟩,spent,same,rfl⟩

/-- Absence of an own prototype is an initial shape assertion. Ordinary
property definition can add that name immediately, without conferring
constructibility or altering the async function's executable code. -/
theorem Creation.add_prototype {target fn : ObjectId} {source : JSString} {p b : Grammar.Node}
    {host : Host} {policy : Option Sort.Policy}
    (built : Creation (ecmaDispatch caller opts host policy) r h target source p b fn f)
    (value : Value) :
    let δ := ecmaDispatch caller opts host policy
    ∃ last s before after,
      f.objects fn = some before ∧ before.flavor = .function s ∧ s.asynchronous = true ∧
      before.base.own (key "prototype") = none ∧
      Runs δ f (createDataProperty fn (key "prototype") value) last (.ok true) ∧
      last.objects fn = some after ∧ after.flavor = .function s ∧
      Runs δ last (invoke fn (.own (key "prototype"))) last
        (.ok (some ⟨.data value true,true,true⟩)) ∧
      Runs δ last (isConstructor (.object fn)) last (.ok false) := by
  intro δ
  obtain ⟨_,parent,frame,start,site,_,_,_,_,rfl⟩ := built
  let ctx := {frame with templateRoot := site}
  let t := syntaxOf source p b
  let initialHeap := initialized r start ctx parent t fn
  let c := generated r start ctx parent t
  let d := {c with base := c.base.put (key "prototype") ⟨.data value true,true,true⟩}
  let last := initialHeap.set fn d
  have found : initialHeap.objects fn = some c := Heap.get_set ..
  have written : last.objects fn = some d := Heap.get_set ..
  refine ⟨last,FunctionDefinitionAudit.slots start ctx t false r.globalEnv none,c,d,found,rfl,rfl,rfl,
    ?_,written,rfl,?_,?_⟩
  · exact .step (.invoke found rfl (.step (.write found) .done)) .done
  · exact .step (.invoke written rfl .done) .done
  · exact .step (.read written) .done

end Ecma262.Runtime.AsyncFunctionAudit
