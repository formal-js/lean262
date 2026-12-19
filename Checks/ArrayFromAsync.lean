import Ecma262.Runtime.ArrayFromAsync

namespace Ecma262.Runtime.ArrayFromAsync.Checks
open StandardConstructors.Generic (inserted)
open PromiseAudit (Installed)
open PromiseAudit.States (hasState Spent vacant plain)
open AsyncFunctionAudit (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {i k j : Nat} {input o : ObjectId} {reason : Value}

theorem bad_mapper (array : ArrayFrom.Installed r h) (promises : Installed r h i)
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j) (items : Value) :
    ∃ f, Runs (ecmaDispatch caller opts) h
      (ArrayFrom.publicCall r (lit "fromAsync") (.object r.arrayConstructor) [items,.null])
        f (.ok (.object ⟨k+1⟩)) ∧
      hasState f ⟨k+1⟩ (.rejected (.object ⟨k+4⟩)) ∧ Spent f ⟨j+1⟩ ∧
      f.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)] ∧
      f.promiseJobs = h.promiseJobs ∧ f.contexts = h.contexts :=
  null_rejects array promises clear free _ rfl

/-- No assumed execution of the method, Await preparation, enqueue or
settlement. The job is the one posted during the public call. -/
theorem rejected_input (array : ArrayFrom.Installed r h) (promises : Installed r h i)
    (source : h.objects input = some (inserted (.object o)))
    (rejected : h.objects o = some (plain r (.rejected reason)))
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (fresh : h.suspensions h.nextSuspension = none)
    (ordinary : h.generatorAwaits h.nextSuspension = none)
    (idle : h.contexts = []) (empty : h.promiseJobs = []) (owner : ScriptOrModule → Realm) :
    ∃ m f, Runs (ecmaDispatch caller opts) h
      (ArrayFrom.publicCall r (lit "fromAsync") .undefined [.object input]) m (.ok (.object ⟨k+1⟩)) ∧
      hasState m ⟨k+1⟩ (.pending [] []) ∧ m.rejectionEvents = h.rejectionEvents ++ [(o,true)] ∧
      RunPromiseJob (ecmaDispatch caller opts) owner r m
        ⟨.reaction (continuation (k+5) true) reason,some r,none⟩ f ∧
      hasState f ⟨k+1⟩ (.rejected reason) ∧ Spent f ⟨j+1⟩ ∧
      f.suspensions h.nextSuspension = none ∧ f.contexts = [] ∧ f.promiseJobs = [] ∧
      f.objects ⟨k+4⟩ = some (ArrayInstances.initial r 1) := by
  obtain ⟨fn,link⟩ := array.methods .fromAsync
  obtain ⟨m,ran,waiting,posted,stack,_,tracked⟩ := One.suspend
    (caller := caller) (opts := opts) (v := reason) (reject := true)
    array link promises source rejected clear free fresh ordinary
  rw [idle,empty] at posted
  have ready : PreparedForJob owner ⟨.reaction (continuation (k+5) true) reason,some r,none⟩
      [{realm := r}] := by
    intro _
    exact ⟨by simp,rfl,fun _ e => by contradiction⟩
  obtain ⟨f,job,removed,state,spent,jobs,contexts,unwritten⟩ := waiting.oldest
    (caller := caller) (opts := opts) (rest := []) owner (stack.trans idle) posted ready
  exact ⟨m,f,ran,⟨_,false,waiting.pending,rfl⟩,tracked,job,state,spent,removed,contexts,jobs,unwritten⟩

example (r : Realm) (dest input : ObjectId) (reason : Value) :
    One.returnTo r dest input (.error (.thrown reason)) = .done (.throw reason) := rfl

end Ecma262.Runtime.ArrayFromAsync.Checks
