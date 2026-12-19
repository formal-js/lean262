module

public import Ecma262.Runtime.PromiseAudit.States.Propagate
public import Ecma262.Runtime.PromiseAudit.States.Counterexample

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {h f : Heap} {r caller : Realm} {opts : ScriptSyntax.Options} {i k j : Nat}

/-- Two fresh, distinct intrinsic promises and their disjoint, unused
sets of functions. This packages the premises for both scenarios below. -/
structure Two (δ : Dispatch) (r : Realm) (h f : Heap) (i k j : Nat) : Prop where
  created : ∃ mid,
    Runs δ h (newPromiseCapability r (.object r.promiseConstructor)) mid (.ok (capAt k)) ∧
    Runs δ mid (newPromiseCapability r (.object r.promiseConstructor)) f (.ok (capAt (k+4)))
  installed : Installed r f i
  first : f.objects ⟨k+1⟩ = some (initial r.promiseProto)
  second : f.objects ⟨k+5⟩ = some (initial r.promiseProto)
  firstPair : Pair r f ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩
  secondPair : Pair r f ⟨j+3⟩ ⟨k+6⟩ ⟨k+7⟩
  firstLive : Available f ⟨j+1⟩ ⟨k+1⟩
  secondLive : Available f ⟨j+3⟩ ⟨k+5⟩
  clear : Clear ⟨f,k+8⟩
  free : vacant f (j+4)
  jobs : f.promiseJobs = h.promiseJobs
  contexts : f.contexts = h.contexts

theorem two (live : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    ∃ f, Two (ecmaDispatch caller opts) r h f i k j := by
  obtain ⟨mk₁,e₁,a,pair₁,open₁,c₁,f₁,_⟩ :=
    factory (caller := caller) (opts := opts) live clear free
  obtain ⟨mk₂,e₂,b,pair₂,open₂,c₂,f₂,_⟩ :=
    factory (caller := caller) (opts := opts) (e₁.installed live) c₁ f₁
  exact ⟨_,⟨_,mk₁,mk₂⟩,(e₁.trans e₂).installed live,e₂.1 _ _ a,b,same_code e₂.1 pair₁,pair₂,
    e₂.2 _ _ open₁,open₂,c₂,f₂,rfl,rfl⟩

theorem Two.adoption (both : Two (ecmaDispatch caller opts) r h f i k j)
    (idle : h.contexts = []) (empty : h.promiseJobs = []) (owner : ScriptOrModule → Realm) :
    let δ := ecmaDispatch caller opts
    let o : ObjectId := ⟨k+1⟩
    let q : ObjectId := ⟨k+5⟩
    let id : RecordId := ⟨j+1⟩
    let cb : JobCallback := ⟨⟨i+11⟩,none⟩
    let job : ScheduledPromiseJob := ⟨.thenable o q cb,some r,none⟩
    Unresolved f id (.pending [] []) ∧
      ∃ mid last, Handoff δ r id o q ⟨k+2⟩ cb f mid ∧
        Locked mid id (.pending [] []) ∧ Resolved mid id (.pending [] []) ∧
        hasState mid o (.pending [] []) ∧ hasState mid q (.pending [] []) ∧
        Pair r mid id ⟨k+2⟩ ⟨k+3⟩ ∧
        RunPromiseJob δ owner r mid job last ∧ last.promiseJobs = [] ∧
        Forwarded r last o q id (k+8) (j+4) ∧
        Status δ r last id o ⟨k+2⟩ (.pending [] []) := by
  intro δ o q id cb job
  have diff : q ≠ o := by simp [q,o]
  have initialState : Status δ r f id o ⟨k+2⟩ (.pending [] []) :=
    .openPair ⟨_,_,rfl⟩ both.firstLive
  obtain ⟨transfer,_,pend,also,pair,_,locked,resolved⟩ :=
    adopt (caller := caller) (opts := opts) both.installed both.firstPair both.firstLive
      both.first both.second diff
  obtain ⟨last,ran,quiet,receivers⟩ :=
    oldest (caller := caller) (opts := opts) (yes := ⟨k+2⟩) both.installed both.first both.second
      diff both.firstLive (both.contexts.trans idle) (both.jobs.trans empty) both.clear both.free owner
  exact ⟨initialState.meaning.2.1.mpr both.firstLive,_,last,transfer,locked,resolved,
    pend,also,pair,ran,quiet,receivers,.adopting ⟨_,_,rfl⟩ receivers.spent ⟨_,_,_,_,transfer⟩⟩

theorem Two.redirect (both : Two (ecmaDispatch caller opts) r h f i k j) (reject : Bool) :
    let δ := ecmaDispatch caller opts
    let q : ObjectId := ⟨k+5⟩
    let id : RecordId := ⟨j+3⟩
    ∃ mid, Runs δ f (call (.object (if reject then ⟨k+7⟩ else ⟨k+6⟩))
      .undefined [.undefined]) mid (.ok .undefined) ∧
      hasState mid q (terminal reject) ∧ Settled (terminal reject) ∧
      Resolved mid id (terminal reject) ∧
      Status δ r mid id q ⟨k+6⟩ (terminal reject) ∧
      Pair r mid id ⟨k+6⟩ ⟨k+7⟩ ∧
      Redirected δ r mid i ⟨k+1⟩ q ⟨k+2⟩ ⟨k+3⟩ reject := by
  intro δ q id
  let mid := ended r f q id reject
  obtain ⟨run,live,target,pair,status,resolved,done,read,clear,free⟩ :=
    settle (caller := caller) (opts := opts) both.installed both.second both.secondPair
      both.secondLive reject both.clear both.free
  have orig : mid.objects ⟨k+1⟩ = some (initial r.promiseProto) :=
    (read _ (by simp)).trans both.first
  have first : Pair r mid ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩ :=
    ⟨preserve both.firstPair.resolve (read _ (by simp)),preserve both.firstPair.reject (read _ (by simp))⟩
  exact ⟨mid,run,⟨_,false,target,rfl⟩,done,resolved,status,pair,
    redirect_case live orig target (by simp [q]) first clear free⟩

end Ecma262.Runtime.PromiseAudit.States
