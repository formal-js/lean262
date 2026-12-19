module

public import Ecma262.Runtime.ArrayFromAsync.Resume

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync.One
open PromiseAudit.States
open AsyncFunctionAudit (continuation)

variable {r caller : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {ctx : ExecutionContext} {input : ObjectId} {k j n : Nat}

theorem Waiting.prepare (info : Waiting r h input k j n side ctx)
    (stack : ContextStack) (jobs : List ScheduledPromiseJob) :
    Waiting r {h with contexts := stack,promiseJobs := jobs} input k j n side ctx :=
  ⟨info.paused,info.ordinary,preserve info.code rfl,info.pending,
    same_code (h := h) (fun _ _ x => x) info.pair,info.valid,info.unwritten⟩

/-- Delivery through the real FIFO job rule, including the host stack
requirements. Later jobs remain in order. -/
theorem Waiting.oldest (waiting : Waiting r h input k j n true ctx)
    (owner : ScriptOrModule → Realm) {origin : Option ScriptOrModule}
    {stack : ContextStack} {rest : List ScheduledPromiseJob}
    (idle : h.contexts = [])
    (first : h.promiseJobs = ⟨.reaction (continuation (k+5) true) v,some r,origin⟩ :: rest)
    (ready : PreparedForJob owner ⟨.reaction (continuation (k+5) true) v,some r,origin⟩ stack) :
    ∃ f, RunPromiseJob (ecmaDispatch caller opts) owner r h
      ⟨.reaction (continuation (k+5) true) v,some r,origin⟩ f ∧
      f.suspensions n = none ∧ hasState f ⟨k+1⟩ (.rejected v) ∧ Spent f ⟨j+1⟩ ∧
      f.promiseJobs = rest ∧ f.contexts = [] ∧ f.objects ⟨k+4⟩ = some (ArrayInstances.initial r 1) := by
  obtain ⟨_,ran,removed,⟨c,flag,found,slot⟩,spent,same,_,empty⟩ :=
    (waiting.prepare stack rest).reject (caller := caller) (opts := opts) v
      ((stack.head?.map ExecutionContext.realm).getD r)
  exact ⟨_,.run idle first ready ran,removed,⟨c,flag,found,slot⟩,spent,same,rfl,empty⟩

end Ecma262.Runtime.ArrayFromAsync.One
