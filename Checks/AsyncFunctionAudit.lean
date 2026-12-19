import Ecma262.Runtime.AsyncFunctionAudit
import Checks.RealmLayout

namespace Checks.AsyncFunctionAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseAudit Ecma262.Runtime.PromiseAudit.States
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmLayout (empty)
open Ecma262.Runtime.AsyncFunctionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private def info (s : State) := (s.heap.contexts,s.heap.promiseJobs,s.heap.suspensions,s.heap.generatorAwaits)

private theorem idle_at {s t : State} {r : Realm} (ok : checkAll r s steps = some t) : info t = info s := by
  have step {s t : State} {op : Step} (yes : check r s op = some t) : info t = info s := by
    cases op with
    | allocate entry =>
      simp only [check] at yes
      split at yes <;> cases yes
      cases entry <;> rfl
    | put | method =>
      simp only [check,State.write] at yes
      split at yes <;> try contradiction
      split at yes <;> cases yes
      rfl
    | accessor o k name g setter =>
      simp only [check,State.accessor,Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
      obtain ⟨a,first,last⟩ := yes
      have start : info a = info s := by
        simp only [State.prefixed] at first
        split at first <;> cases first
        rfl
      have after {q u : State} {obj get : ObjectId} {key : Key} {set : Option ObjectId} (pass : q.setAccessor obj key get set = some u) :
          info u = info q := by
        unfold State.setAccessor at pass
        split at pass <;> try contradiction
        split at pass <;> cases pass
        rfl
      cases setter with
      | none => exact (after last).trans start
      | some code =>
        simp only [Option.bind_eq_some_iff] at last
        obtain ⟨b,second,last⟩ := last
        rw [after last]
        simp only [State.prefixed] at second
        split at second <;> cases second
        exact start
  induction steps generalizing s with
  | nil => cases ok; rfl
  | cons op rest ih =>
    rw [checkAll,Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,last⟩ := ok
    exact (ih last).trans (step first)

variable {r caller : Realm} {h : Heap} {o : ObjectId} {k i j : Nat} {reject : Bool}

/-- Run the returned promise through an actual suspension and oldest-job
execution. This starts at the async body boundary after parameter binding.
The expression returns an awaited promise whose input state is settled. -/
theorem roundtrip (live : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (cell : h.objects o = some (plain r (terminal reject)))
    (idle : h.contexts = []) (quiet : h.promiseJobs = [])
    (fresh : h.suspensions h.nextSuspension = none)
    (other : h.generatorAwaits h.nextSuspension = none)
    (owner : ScriptOrModule → Realm) :
    let δ := ecmaDispatch caller
    let frame : ExecutionContext := {realm := r}
    ∃ mid job last, Runs δ h (withContext frame (evaluate r (.done ()) (returnAwait r o)))
        mid (.ok (.object ⟨k+1⟩)) ∧
      hasState mid ⟨k+1⟩ (.pending [] []) ∧ mid.promiseJobs = [job] ∧
      RunPromiseJob δ owner r mid job last ∧
      hasState last ⟨k+1⟩ (terminal reject) ∧ last.promiseJobs = [] ∧
      last.suspensions h.nextSuspension = none ∧ Spent last ⟨j+1⟩ := by
  intro δ frame
  let start := {h with contexts := frame :: h.contexts}
  have live' : Installed r start i := ⟨live.ctor,live.proto,live.methods⟩
  obtain ⟨mid,run,waiting,queued,_,_⟩ :=
    suspend (caller := caller) (opts := {}) (h := start) (k := k) (j := j)
      (v := .undefined) (reject := reject) live' cell clear free rfl fresh other
  let job : ScheduledPromiseJob := ⟨.reaction (continuation (k+4) reject) .undefined,some r,none⟩
  have queue : mid.promiseJobs = [job] := by
    rw [queued,show start.promiseJobs = [] from quiet]
    change [] ++ [ScheduledPromiseJob.mk _ _ (getActiveScriptOrModule (frame :: frame :: h.contexts))] = _
    rw [idle]
    rfl
  have prep : PreparedForJob owner job [{realm := r}] :=
    fun _ => ⟨by simp,rfl,fun _ bad => by contradiction⟩
  obtain ⟨last,ran,removed,closed,spent,jobs,_⟩ :=
    (waiting.prepare h.contexts mid.promiseJobs).oldest (caller := caller) (opts := {})
      (v := .undefined) (rest := []) (origin := none)
      (by intro _ _ bad; contradiction) owner idle queue prep
  exact ⟨_,job,last,withContext_restores _ _ _ _ _ _ run,⟨_,false,waiting.pending,rfl⟩,
    queue,ran,closed,jobs,removed,spent⟩

/-- No assumed heap cells. Install Promise on the empty heap, create the
operand with a real capability, and settle it via the corresponding
resolving function. Both outcomes use the same async expression. -/
theorem both (p : Policies) (base : Nat) (caller : Realm) (reject : Bool)
    (owner : ScriptOrModule → Realm) :
    let r := realm p base
    let δ := ecmaDispatch caller
    ∃ (t : State) (made ready mid last : Heap) (job : ScheduledPromiseJob),
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Runs δ t.heap (newIntrinsicCapability r) made (.ok (capAt t.next)) ∧
      Runs δ made (call (.object (if reject then ⟨t.next+3⟩ else ⟨t.next+2⟩))
        .undefined [.undefined]) ready (.ok .undefined) ∧
      Runs δ ready (withContext {realm := r} (evaluate r (.done ()) (returnAwait r ⟨t.next+1⟩)))
        mid (.ok (.object ⟨t.next+5⟩)) ∧
      hasState mid ⟨t.next+5⟩ (.pending [] []) ∧ mid.promiseJobs = [job] ∧
      RunPromiseJob δ owner r mid job last ∧
      hasState last ⟨t.next+5⟩ (terminal reject) ∧ last.promiseJobs = [] ∧
      last.suspensions ready.nextSuspension = none ∧ Spent last ⟨3⟩ := by
  intro r δ
  have fresh : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,ran,live⟩ := install_layout p base (Nat.le_refl _) rfl rfl fresh
  have clear := checkAll_clear _ _ _ _ fresh pass
  have free : vacant t.heap 0 := by intro id _; rw [frame pass]; rfl
  have idle : t.heap.contexts = [] := congrArg Prod.fst (idle_at pass)
  have quiet : t.heap.promiseJobs = [] := congrArg (fun x => x.2.1) (idle_at pass)
  have untouched : t.heap.suspensions = empty.suspensions :=
    congrArg (fun x => x.2.2.1) (idle_at pass)
  have plainWait : t.heap.generatorAwaits = empty.generatorAwaits :=
    congrArg (fun x => x.2.2.2) (idle_at pass)
  obtain ⟨made,ex,pending,pair,valid,tail,next,_⟩ :=
    factory (caller := caller) (opts := {}) live clear free
  obtain ⟨call,installed,cell,_,_,_,_,_,tail',next'⟩ :=
    settle (caller := caller) (opts := {}) (ex.installed live) pending pair valid reject tail next
  let ready := ended r (finish r t.heap t.next 0) ⟨t.next+1⟩ ⟨1⟩ reject
  have idle' : ready.contexts = [] := by cases reject <;> exact idle
  have quiet' : ready.promiseJobs = [] := by cases reject <;> exact quiet
  have unused : ready.suspensions = empty.suspensions := by cases reject <;> exact untouched
  have ordinary : ready.generatorAwaits = empty.generatorAwaits := by cases reject <;> exact plainWait
  obtain ⟨mid,job,last,steps⟩ :=
    roundtrip (caller := caller) installed tail' next' cell idle' quiet'
      (congrFun unused _) (congrFun ordinary _) owner
  exact ⟨t,_,_,mid,last,job,ran,made,call,steps⟩

end Checks.AsyncFunctionAudit
