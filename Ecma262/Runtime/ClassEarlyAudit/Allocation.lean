module

public import Ecma262.Runtime.ClassEarlyAudit.Initializers
public import Ecma262.Runtime.TypedAllocationAudit

@[expose] public section

namespace Ecma262.Runtime.ClassEarlyAudit.Initializers
open WeakContinuity.Extended TypedAllocationAudit Runner
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {live h : Heap} {fn recv : ObjectId} {p : Program α}
    {next : Outcome Value → Program α} {es : List Event}

/-- The prefix ends immediately before the nested call. The suspended
initializer will be accounted for by its own recording. -/
inductive Logged (δ : Dispatch) (live : Heap) (fn recv : ObjectId)
    (next : Outcome Value → Program α) : Heap → Program α → List Event → Prop where
  | here : Logged δ live fn recv next live (.step (.invoke fn (.call (.object recv) [])) next) []
  | step {h : Heap} (cmd : Recording.Executes @emit δ h op mid response xs)
      (tail : Logged δ live fn recv next mid (k response) ys) :
      Logged δ live fn recv next h (.step op k) (xs ++ ys)

theorem Logged.erase (log : Logged δ live fn recv next h p es) :
    BeforeCall δ live fn recv next h p := by
  induction log with
  | here => exact .here
  | step cmd _ ih => exact .step cmd.erase ih

theorem Logged.replay (log : Logged δ live fn recv next h p es) :
    Replay δ (view h) es (view live) := by
  induction log with
  | here => exact .nil
  | step cmd _ ih =>
    have step := WeakContinuity.Extended.replay (Recording.Runs.step (k := Program.endWith) cmd .done)
    rw [List.append_nil] at step
    exact step.append ih

theorem BeforeCall.record (before : BeforeCall δ live fn recv next h p) :
    ∃ es, Logged δ live fn recv next h p es := by
  induction before with
  | here => exact ⟨[],.here⟩
  | step cmd _ ih =>
    obtain ⟨_,part⟩ := Recording.record_command @emit cmd
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.step part tail⟩

/-- Trace the allocation of the receiver in the constructor and show
that no nested allocation in the initializer can reuse its identity.
This is a prefix property. It does not require construction to finish. -/
theorem Certificate.receiver {policies : RealmLayout.Policies} {text : SourceText} {kind : Kind}
    (cert : Certificate policies text kind) :
    let r := RealmLayout.realm policies
    let δ := dispatch r (isolatedHost policies.agentSignifier policies.agentCanSuspend)
    ∃ ctor recv fn h c program live cell body last point resume next xs ys zs,
      Recording.Runs @emit δ empty (do initializeHostDefinedRealm r {}; script r text)
        h (.ok (.ok (.normal (some (.object ctor))))) xs ∧
      h.objects ctor = some c ∧ δ.body h.contexts ctor c (.construct [] ctor) = some program ∧
      Logged δ live fn recv next h program ys ∧
      live.objects fn = some cell ∧ δ.body live.contexts fn cell (.call (.object recv) []) = some body ∧
      Recording.Suspends @emit δ live body last point resume zs ∧ Evidence kind last point ∧
      ((xs ++ ys ++ zs).filterMap created).Nodup ∧
      ctor ∈ xs.filterMap created ∧ recv ∈ ys.filterMap created ∧ recv ∉ zs.filterMap created ∧
      ctor ≠ recv ∧ last.objects recv ≠ none ∧ last.objects ctor ≠ none := by
  obtain ⟨h,ctor,c,_,fn,program,live,recv,next,cell,_,body,last,point,resume,_,run,_,found,
    _,_,_,_,called,prefixRun,free,⟨obj,new⟩,initial,_,_,_,_,_,_,_,_,_,selected,_,_,pause,_,_,_,_,evidence⟩ :=
    cert.witnessed
  obtain ⟨xs,sourceLog⟩ := Recording.record @emit run
  obtain ⟨ys,constructLog⟩ := prefixRun.record
  obtain ⟨zs,initLog⟩ := Recording.record_pause @emit pause
  have a := replay sourceLog
  have b := constructLog.replay
  have d := replay_pause initLog
  have liveRecv : live.objects recv ≠ none := by simp [new]
  have liveCtor : h.objects ctor ≠ none := by simp [found]
  obtain ⟨presentRecv,unused⟩ := present d (o := recv) liveRecv
  exact ⟨ctor,recv,fn,h,c,program,live,cell,body,last,point,resume,next,xs,ys,zs,
    sourceLog,found,called,constructLog,initial,selected,initLog,evidence,
    unique ((a.append b).append d),(new_iff a).mpr ⟨rfl,liveCtor⟩,
    (new_iff b).mpr ⟨free,liveRecv⟩,unused,fun eq => liveCtor (eq.symm ▸ free),
    presentRecv,(present (b.append d) (o := ctor) liveCtor).1⟩

end Ecma262.Runtime.ClassEarlyAudit.Initializers
