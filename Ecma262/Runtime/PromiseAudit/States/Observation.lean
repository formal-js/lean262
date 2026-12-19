module

public import Ecma262.Runtime.PromiseAudit
public import Ecma262.Runtime.HostLayer.Rejections.Registration

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Pending (s : PromiseState) := ∃ fs rs, s = .pending fs rs
def Fulfilled (s : PromiseState) := ∃ v, s = .fulfilled v
def Rejected (s : PromiseState) := ∃ v, s = .rejected v
def Settled (s : PromiseState) := ¬ Pending s

theorem exclusive (s : PromiseState) :
    (Pending s ↔ ¬ Fulfilled s ∧ ¬ Rejected s) ∧ ¬ (Fulfilled s ∧ Rejected s) ∧
      (Settled s ↔ Fulfilled s ∨ Rejected s) ∧ (Settled s ↔ (result s).isSome) := by
  cases s <;> simp [Pending,Fulfilled,Rejected,Settled,result]

/-- The queue here records potentially observable job payloads. Dropping
the initial number of jobs retains the order of the newly enqueued jobs.
The creation realm and script origin are retained on the actual heap. -/
def added (h f : Heap) := (f.promiseJobs.drop h.promiseJobs.length).map ScheduledPromiseJob.job

def jobs (cap : Option PromiseCapability) (a b : Option JobCallback) : PromiseState → List PromiseJob
  | .pending .. => []
  | .fulfilled x => [.reaction ⟨cap,false,a⟩ x]
  | .rejected x => [.reaction ⟨cap,true,b⟩ x]

variable {δ : Dispatch} {h f : Heap} {r : Realm} {o : ObjectId} {c : Cell} {s : PromiseSlots}
    {cap : Option PromiseCapability} {a b : Option JobCallback} {value : Value}

theorem append (install : Rejections.Installed δ r o h f c s cap a b value) :
    h.promiseJobs <+: f.promiseJobs ∧ added h f = jobs cap a b s.state := by
  obtain ⟨mid,scheduled,rfl,_⟩ := install
  rcases s with ⟨_ | v | v,flag⟩
  · cases scheduled
    exact ⟨List.prefix_refl _,by simp [added,jobs,Rejections.handleStart,Heap.set]⟩
  · obtain ⟨owner,rfl,_⟩ := Rejections.enqueue scheduled
    exact ⟨⟨[_],rfl⟩,by simp [added,jobs,Rejections.handleStart,Fields.posted,Heap.set]⟩
  · obtain ⟨owner,rfl,_⟩ := Rejections.enqueue scheduled
    cases flag <;> exact ⟨⟨[_],rfl⟩,by simp [added,jobs,Rejections.handleStart,Fields.posted,
      Heap.set,Rejections.notify,Rejections.event]⟩

/-- The reaction kind matters even when both arguments are the very same
function. A missing handler enqueues an identity or thrower reaction. -/
structure Observed (h f : Heap) (state : PromiseState) (cap : Option PromiseCapability)
    (a b : Option JobCallback) : Prop where
  prefixKept : h.promiseJobs <+: f.promiseJobs
  fulfilled : ∀ v, state = .fulfilled v ↔ added h f = [.reaction ⟨cap,false,a⟩ v]
  rejected : ∀ v, state = .rejected v ↔ added h f = [.reaction ⟨cap,true,b⟩ v]
  pending : Pending state ↔ f.promiseJobs = h.promiseJobs
  settled : Settled state ↔ f.promiseJobs.length = h.promiseJobs.length + 1

theorem observed (install : Rejections.Installed δ r o h f c s cap a b value) :
    Observed h f s.state cap a b := by
  obtain ⟨keep,eq⟩ := append install
  refine ⟨keep,?_,?_,?_,?_⟩
  · rw [eq]
    cases s.state <;> simp [jobs]
  · rw [eq]
    cases s.state <;> simp [jobs]
  · obtain ⟨extra,after⟩ := keep
    simp only [added,← after,List.drop_left] at eq
    rw [← after]
    cases state : s.state <;> simp [state,jobs] at eq <;> simp [Pending] <;> grind
  · obtain ⟨extra,after⟩ := keep
    have len := congrArg List.length eq
    simp only [added,← after,List.drop_left,List.length_map] at len
    rw [← after,List.length_append]
    cases state : s.state <;> simp [state,jobs] at len <;> simp [Settled,Pending,len]

/-- All observable work prior to reading the internal slots is retained:
the species lookup, construction and both host callback captures may run
user code. The initial and final job lists need not agree with the lists
at the start and end of the registration step. -/
structure Snapshot (δ : Dispatch) (r : Realm) (h f : Heap) (o : ObjectId) (yes no value : Value)
    (base : Heap) (s : PromiseSlots) (cap : PromiseCapability) (a b : Option JobCallback) : Prop where
  prior : ∃ c₀ selected ctor start middle,
    h.objects o = some c₀ ∧ c₀.hasPromiseState = true ∧
    Runs δ h (speciesConstructor r o r.promiseConstructor) selected (.ok ctor) ∧
    Runs δ selected (newPromiseCapability r (.object ctor)) start (.ok cap) ∧
    Runs δ start (promiseHandler r.browser yes) middle (.ok a) ∧
    Runs δ middle (promiseHandler r.browser no) base (.ok b)
  registered : ∃ c, base.objects o = some c ∧ c.promise = some s ∧
    Rejections.Installed δ r o base f c s (some cap) a b value

theorem snapshot {yes no : Value} :
    Runs δ h (PromiseFn.thenDo r (.object o) yes no) f (.ok value) ↔
      ∃ base slots cap a b, Snapshot δ r h f o yes no value base slots cap a b := by
  change run _ _ _ _ _ ↔ _
  rw [run_then,followed_ok]
  constructor
  · rintro ⟨_,ok,test,more⟩
    cases ok
    · cases more.2
    obtain ⟨rfl,_,eq,c₀,found,has⟩ := positive.mp test
    cases eq
    simp only [ite_true,ArgumentAudit.expectObject,followed_success] at more
    obtain ⟨selected,ctor,species,tail⟩ := followed_ok.mp more
    obtain ⟨start,cap,made,registered⟩ := followed_ok.mp tail
    rw [←run_species] at species
    rw [←run_capability] at made
    obtain ⟨middle,a,base,b,c,s,one,two,live,atRead,install⟩ :=
      Rejections.registration_iff.mp registered
    exact ⟨base,s,cap,a,b,⟨c₀,selected,ctor,start,middle,found,has,species,made,one,two⟩,
      ⟨c,live,atRead,install⟩⟩
  · rintro ⟨base,s,cap,a,b,⟨c₀,selected,ctor,start,middle,found,initial,prior,made,one,two⟩,
      ⟨c,live,atRead,install⟩⟩
    refine ⟨h,true,positive.mpr ⟨rfl,_,rfl,c₀,found,?_⟩,?_⟩
    · exact initial
    simp only [ite_true,ArgumentAudit.expectObject,followed_success]
    rw [←run_species]
    refine .inl ⟨_,_,prior,?_⟩
    simp only [←run_capability]
    exact .inl ⟨_,_,made,Rejections.registration_iff.mpr
      ⟨middle,a,base,b,c,s,one,two,live,atRead,install⟩⟩

theorem then_states {yes no : Value}
    (ok : Runs δ h (PromiseFn.thenDo r (.object o) yes no) f (.ok value)) :
    ∃ base slots cap a b, Snapshot δ r h f o yes no value base slots cap a b ∧
      value = .object cap.promise ∧ Observed base f slots.state (some cap) a b := by
  obtain ⟨base,s,cap,a,b,path⟩ := snapshot.mp ok
  obtain ⟨_,_,_,install⟩ := path.registered
  exact ⟨_,_,_,_,_,path,(Rejections.installed_events install).2.2,observed install⟩

/-- Executing one of the handler jobs calls precisely that callback
with undefined as receiver and the original fulfillment or rejection
value. The host may surround that call with enter/leave effects. -/
theorem handler_job {cb : JobCallback} {arg : Value} {reject : Bool} {out : Outcome (Option Value)}
    (actual : Runs δ h (runPromiseJob r (.reaction ⟨cap,reject,some cb⟩ arg)) f out) :
    ∃ start finish answer, Runs δ start (call (.object cb.callback) .undefined [arg]) finish answer ∧
      ∃ after, Runs δ h (hostCallJobCallback r.browser cb .undefined [arg]) after answer := by
  change Runs δ h (runReaction r ⟨cap,reject,some cb⟩ arg) f out at actual
  unfold runReaction at actual
  obtain ⟨_,_,called,_⟩ := Conventions.steps_iff.mp actual
  obtain ⟨answer,_,callStep⟩ := JobCallback.uncapture called
  cases mode : r.browser
  · have invoked := callStep
    rw [mode] at invoked
    exact ⟨_,_,answer,invoked,_,invoked⟩
  · have inner := callStep
    rw [mode] at inner
    obtain ⟨_,_,_,_,invoked,_⟩ := JobCallback.browser_call.mp inner
    exact ⟨_,_,answer,invoked,_,inner⟩

end Ecma262.Runtime.PromiseAudit.States
