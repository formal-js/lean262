module

public import Ecma262.Runtime.AsyncFromSyncAudit.Trace
public import Ecma262.Runtime.AsyncFromSyncAudit.Boundary

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {h : Heap} {r caller : Realm} {obj src identity : ObjectId} {opts : ScriptSyntax.Options}
    {j k : Nat} {v : Value} {reject : Bool}

/-- Consume the precise scheduled reaction posted by the public method.
For the supplied source descriptor, cleanup looks for return on the
iterator and its prototype, and finds none. In both branches the fresh
outer capability is settled once, and the queue is empty again. -/
theorem Launch.complete (p : Launch r h k j obj identity src reject v)
    (owner : ScriptOrModule → Realm) :
    let request := job r k reject v
    ∃ f, RunPromiseJob (ecmaDispatch caller opts) owner r h request f ∧
      f.objects ⟨k+1⟩ = some (plain r (if reject then .rejected v else .fulfilled (.object ⟨k+6⟩))) ∧
      (reject = false → f.objects ⟨k+6⟩ = some (hasDone r v false)) ∧
      Spent f ⟨j+1⟩ ∧ f.promiseJobs = [] ∧ f.contexts = [] := by
  intro request
  let ctx : ExecutionContext := {realm := r}
  have prepared : PreparedForJob owner request [ctx] := by
    intro _
    exact ⟨by simp,rfl,fun _ bad => by contradiction⟩
  cases reject
  · have proto : NoThen r (working r h) := ⟨bare,p.parent,rfl,rfl,rfl,rfl⟩
    obtain ⟨run,result,settled,spent,quiet⟩ :=
      fulfillment (caller := caller) (opts := opts) p.yes v p.pending proto p.space
    exact ⟨_,.run p.idle p.queue prepared run,settled,fun _ => result,spent,quiet,rfl⟩
  · let mid := entered r ⟨k+5⟩ (working r h)
    have tried := cleanup_missing (h := mid) (r := r) (obj := obj) (src := src)
      (caller := caller) (opts := opts) p.result p.parent identity
    have cap : Cap r mid (capAt k) ⟨j+1⟩ :=
      p.pending.keep (show Extends (working r h) mid from ⟨fun _ _ x => x,fun _ _ x => x⟩)
    obtain ⟨run,settled,spent,quiet⟩ := rejection p.no v tried cap
    exact ⟨_,.run p.idle p.queue prepared run,settled,by intro h;contradiction,spent,quiet,rfl⟩

end Ecma262.Runtime.AsyncFromSyncAudit
