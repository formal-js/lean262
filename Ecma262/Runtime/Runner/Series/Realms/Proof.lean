module

public import Ecma262.Runtime.Runner.Series.Realms

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Realms
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {p : RealmLayout.Policies} {δ : Dispatch} {h f : Heap} {v : Value}

private def StackStep (before after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .contexts, res => after = before ∧ res = .ok before.contexts
  | _, .replaceContexts stack, res => after = {before with contexts := stack} ∧ res = .ok ()
  | _, _, _ => True

private theorem stack_step {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd f out) : StackStep h f cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

/-- The handle returned by a successful call was freshly allocated. The new
realm underwent full initialization before publication. Only the execution
stack is restored after the call. All other updates, including the realm
registration and the new intrinsic identities, are retained. -/
theorem created (run : Runs δ h (create p) f (.ok v)) :
    ∃ handle allocated initialized linked published,
      v = .object handle ∧
      Runs δ h (ordinaryObjectCreate none) allocated (.ok handle) ∧
      Runs δ allocated (initializeHostDefinedRealm (child p handle)) initialized (.ok ()) ∧
      Runs δ initialized (checkSuccess (invoke handle (.setProto (some (child p handle).objectProto))))
        linked (.ok ()) ∧
      Runs δ linked (publish (child p handle) handle) published (.ok ()) ∧
      f = {published with contexts := allocated.contexts} := by
  unfold create at run
  obtain ⟨allocated,handle,alloc,next⟩ := Series.split run
  obtain ⟨_,_,read,after⟩ := Series.split next
  obtain ⟨rfl,eq⟩ := stack_step (HostLayer.issue_iff.mp read)
  cases eq
  obtain ⟨published,out,cap,restore⟩ := Series.split after
  obtain ⟨_,answer,actual⟩ := JobCallback.uncapture cap
  cases answer
  obtain ⟨_,_,reset,done⟩ := Series.split restore
  obtain ⟨rfl,eq⟩ := stack_step (HostLayer.issue_iff.mp reset)
  cases eq
  cases out with
  | error => cases done
  | ok result =>
    cases done
    unfold initializeChild at actual
    obtain ⟨initialized,_,start,rest⟩ := Series.split actual
    obtain ⟨linked,_,link,rest⟩ := Series.split rest
    obtain ⟨_,_,expose,finish⟩ := Series.split rest
    cases finish
    exact ⟨_,_,_,_,_,rfl,alloc,start,link,expose,rfl⟩

variable {libs : List SourceText} {setup : Setup p libs} {text : SourceText} {fuel : Nat}

/-- Each reported success includes a successful harness run from the empty
heap, the actual Script run from exactly that snapshot, and no outstanding
work that would require an asynchronous host. -/
theorem snapshot (success : classify (run p libs setup text fuel) = .normal) :
    ∃ ready final value, Returned setup ready (.ok true) ∧ synchronous final = true ∧
      Runs (dispatch (RealmLayout.realm p) (host p)) ready
        (script (RealmLayout.realm p) text) final (.ok (.ok (.normal value))) := by
  have result : ∃ f v, synchronous f = true ∧
      Returned (run p libs setup text fuel) f (.ok (some (.ok (.normal v)))) := by
    generalize run p libs setup text fuel = s at success ⊢
    unfold classify at success
    split at success <;> try contradiction
    split at success <;> try contradiction
    exact ⟨_,_,by assumption,_,_,rfl⟩
  obtain ⟨final,value,quiet,got⟩ := result
  unfold run at got
  obtain ⟨ready,flag,saved,last⟩ := follow_result (checked_result got)
  cases flag with
  | false => cases last
  | true =>
    obtain ⟨_,_,test,done⟩ := Series.split last
    cases done
    exact ⟨ready,final,value,saved,quiet,test⟩

end Ecma262.Runtime.Runner.Series.Realms
