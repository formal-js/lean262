import Ecma262.Runtime.PromiseAudit.States
import Checks.RealmLayout

namespace Checks.PromiseStates
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseAudit Ecma262.Runtime.PromiseAudit.States
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmLayout (empty)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private def info (s : State) := (s.heap.contexts,s.heap.promiseJobs)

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

theorem prepare (p : Policies) (base : Nat) (caller : Realm) :
    let r := realm p base
    ∃ (t : State) (f : Heap), Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Two (ecmaDispatch caller) r t.heap f (base+129) t.next 0 ∧
      t.heap.contexts = [] ∧ t.heap.promiseJobs = [] := by
  intro r
  have fresh : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,ran,live⟩ := install_layout p base (Nat.le_refl _) rfl rfl fresh
  have clear := checkAll_clear _ _ _ _ fresh pass
  have free : vacant t.heap 0 := by intro id _; rw [frame pass]; rfl
  obtain ⟨f,both⟩ := two (caller := caller) (opts := {}) live clear free
  have idle := idle_at pass
  exact ⟨t,f,ran,both,congrArg Prod.fst idle,congrArg Prod.snd idle⟩

/-- Run both capabilities and the actual oldest job, starting at the
fresh installation checkpoint. No override or supplied callback body. -/
theorem adoption (p : Policies) (base : Nat) (caller : Realm) (owner : ScriptOrModule → Realm) :
    let r := realm p base
    let δ := ecmaDispatch caller
    ∃ (t : State) (f mid last : Heap) (job : ScheduledPromiseJob),
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Two δ r t.heap f (base+129) t.next 0 ∧
      States.Unresolved f ⟨1⟩ (.pending [] []) ∧
      Handoff δ r ⟨1⟩ ⟨t.next+1⟩ ⟨t.next+5⟩ ⟨t.next+2⟩ ⟨⟨base+129+11⟩,none⟩ f mid ∧
      States.Resolved mid ⟨1⟩ (.pending [] []) ∧ hasState mid ⟨t.next+1⟩ (.pending [] []) ∧
      RunPromiseJob δ owner r mid job last ∧ last.promiseJobs = [] ∧
      Forwarded r last ⟨t.next+1⟩ ⟨t.next+5⟩ ⟨1⟩ (t.next+8) 4 := by
  obtain ⟨t,f,install,both,idle,empty⟩ := prepare p base caller
  obtain ⟨openPair,mid,last,transfer,_,resolved,pending,_,_,step,quiet,forwarded,_⟩ :=
    both.adoption idle empty owner
  exact ⟨t,f,mid,last,_,install,both,openPair,transfer,resolved,pending,step,quiet,forwarded⟩

theorem overridden (p : Policies) (base : Nat) (caller : Realm) (reject : Bool) :
    let r := realm p base
    let δ := ecmaDispatch caller
    ∃ (t : State) (f mid : Heap),
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Two δ r t.heap f (base+129) t.next 0 ∧
      Runs δ f (call (.object (if reject then ⟨t.next+7⟩ else ⟨t.next+6⟩))
        .undefined [.undefined]) mid (.ok .undefined) ∧
      hasState mid ⟨t.next+5⟩ (terminal reject) ∧ Settled (terminal reject) ∧
      Redirected δ r mid (base+129) ⟨t.next+1⟩ ⟨t.next+5⟩ ⟨t.next+2⟩ ⟨t.next+3⟩ reject := by
  obtain ⟨t,f,install,both,_⟩ := prepare p base caller
  obtain ⟨mid,invoke,st,settled,_,_,_,redirect⟩ := both.redirect reject
  exact ⟨t,f,mid,install,both,invoke,st,settled,redirect⟩

theorem cannot_test_by_method_call (p : Policies) (caller : Realm) (reject : Bool) :
    ¬ Unqualified (ecmaDispatch caller) (realm p) reject := by
  obtain ⟨_,_,_,_,_,_,_,_,redirect⟩ := overridden p 0 caller reject
  exact redirect.refutes

/-- The chain includes installation, both capability allocations, the
original resolve call, an assimilation job, settlement, and a reaction
job. Each job actually satisfies the scheduling rule. -/
theorem propagation (p : Policies) (caller : Realm) (owner : ScriptOrModule → Realm)
    (reject : Bool) (v : Value) (direct : States.Direct reject v) :
    let r := realm p
    let δ := ecmaDispatch caller
    ∃ (t : State) (f mid waiting after last : Heap) (job next : ScheduledPromiseJob),
      let o : ObjectId := ⟨t.next+1⟩
      let q : ObjectId := ⟨t.next+5⟩
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Two δ r t.heap f 129 t.next 0 ∧
      Handoff δ r ⟨1⟩ o q ⟨t.next+2⟩ ⟨⟨140⟩,none⟩ f mid ∧
      RunPromiseJob δ owner r mid job waiting ∧
      Runs δ waiting (if reject then rejectPromise r q v else fulfillPromise r q v) after (.ok ()) ∧
      hasState after o (.pending [] []) ∧ hasState after q (outcome reject v) ∧
      RunPromiseJob δ owner r after next last ∧
      hasState last o (outcome reject v) ∧ hasState last q (outcome reject v) ∧
      Settled (outcome reject v) ∧ Spent last ⟨1⟩ ∧ Spent last ⟨4⟩ ∧ last.promiseJobs = [] := by
  obtain ⟨t,f,mid,waiting,job,install,both,_,transfer,_,_,step,quiet,relay⟩ :=
    adoption p 0 caller owner
  have idle := step.oldest.2.2
  obtain ⟨after,last,ran,_,pend,other,step₂,a,b,settled,_,spent,consumed,_,done⟩ :=
    relay.propagate (caller := caller) (opts := {}) idle quiet owner direct
  exact ⟨t,f,mid,waiting,after,last,job,_,install,both,transfer,step,ran,pend,other,step₂,
    a,b,settled,spent,consumed,done⟩

end Checks.PromiseStates
