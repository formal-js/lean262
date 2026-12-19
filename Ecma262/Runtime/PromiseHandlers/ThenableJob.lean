module

public import Ecma262.Runtime.PromiseHandlers.Assimilate

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o a other : ObjectId} {v reason : Value} {id : RecordId}
    {k j l : Nat} {side : Bool}
local notation "dispatch" => ecmaDispatch caller opts

def failedThen (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId) (l : Nat)
    (cap : PromiseCapability) (a : ObjectId) (reason : Value) :=
  let made := supply r h o l id
  let locked := store (entered r ⟨l+1⟩ made) id (.once none)
  let rejected := Rejections.rejectStart locked o (marked r (.pending [] []) cap a) reason true
  let posted := Fields.posted rejected (resumeJob cap a true reason) none
  {posted with contexts := h.contexts}

/-- The queued then action throws before using its fresh pair.
The thenable job catches the throw and rejects the promise already
bearing the cleanup handlers. Its rejection reaction has no callback. -/
theorem then_throws
    (cell : h.objects o = some (marked r (.pending [] []) (capAt k) a))
    (throws : Code r h fn (.promiseClosure (.thunk reason true)))
    (clear : Clear ⟨h,l⟩) (free : h.promiseRecords id = none)
    (other : ObjectId) :
    let last := failedThen r h o id l (capAt k) a reason
    Runs dispatch h (runPromiseJob r (.thenable o other ⟨fn,none⟩)) last (.ok (some .undefined)) ∧
      Spent last id ∧ hasState last o (.rejected reason) ∧
      last.promiseJobs = h.promiseJobs ++
        [⟨resumeJob (capAt k) a true reason,none,getActiveScriptOrModule h.contexts⟩] ∧
      (∀ q c, q ≠ o → h.objects q = some c → last.objects q = some c) ∧
      (∀ recd old, h.promiseRecords recd = some old → last.promiseRecords recd = some old) := by
  intro last
  let made := supply r h o l id
  let locked := store (entered r ⟨l+1⟩ made) id (.once none)
  let rejected := Rejections.rejectStart locked o (marked r (.pending [] []) (capAt k) a) reason true
  let posted := Fields.posted rejected (resumeJob (capAt k) a true reason) none
  obtain ⟨gen,pair,valid,keep,_⟩ := supply_pair (caller := caller) (opts := opts) r o clear free
  have read : locked.objects o = some (marked r (.pending [] []) (capAt k) a) := keep.1 _ _ cell
  have act : Runs dispatch made (hostCallJobCallback r.browser ⟨fn,none⟩ (.object other)
      [.object ⟨l⟩,.object ⟨l+1⟩]) made (.error (.thrown reason)) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr
      ((restore_call (keep.thenCode throws)).mpr ⟨rfl,rfl⟩)
  have reject : Runs dispatch locked (rejectPromise r o reason) posted (.ok ()) :=
    (Rejections.reject_iff read (fs := [⟨some (capAt k),false,some ⟨a,none⟩⟩])
      (rs := [⟨some (capAt k),true,none⟩]) (flag := true) rfl).mpr (.step .enqueuePromise .done)
  have sent : Runs dispatch made (call (.object ⟨l+1⟩) .undefined [reason]) last (.ok .undefined) :=
    attempt pair.reject valid _ _ _ reject
  have executed : Runs dispatch h (runThenable r o other ⟨fn,none⟩) last (.ok .undefined) :=
    Runs.bind_normal gen (Runs.bind_normal act.capture sent)
  refine ⟨Runs.bind_normal executed .done,stored _ _ _,
    ⟨Rejections.settled (marked r (.pending [] []) (capAt k) a) (.rejected reason) true,
      true,Heap.get_set _ _ _,rfl⟩,rfl,?_,?_⟩
  · intro q c ne atQ
    exact (Heap.get_other _ _ _ _ ne).trans (keep.1 _ _ atQ)
  · intro recd old atRecord
    have ne : recd ≠ id := by rintro rfl; rw [atRecord] at free; contradiction
    change (store (entered r ⟨l+1⟩ made) id (.once none)).promiseRecords recd = some old
    simp only [store,ite_eq_right ne]
    exact keep.2 _ _ atRecord

/-- Two actual oldest-job transitions, first calling then and next
propagating its throw. Neither settlement calls the restoring thunk. -/
theorem Waiting.reject_thenable (wait : Waiting r h f (.pending [] []) o a v side k j)
    (throws : Code r f fn (.promiseClosure (.thunk reason true)))
    (clear : Clear ⟨f,l⟩) (free : f.promiseRecords id = none)
    (idle : f.contexts = []) (owner : ScriptOrModule → Realm)
    (queued : f.promiseJobs = [⟨.thenable o other ⟨fn,none⟩,some r,none⟩]) :
    let reaction : ScheduledPromiseJob := ⟨resumeJob (capAt k) a true reason,none,none⟩
    ∃ mid last,
      RunPromiseJob dispatch owner r f ⟨.thenable o other ⟨fn,none⟩,some r,none⟩ mid ∧
      hasState mid o (.rejected reason) ∧ mid.promiseJobs = [reaction] ∧
      RunPromiseJob dispatch owner r mid reaction last ∧
      hasState last (capAt k).promise (.rejected reason) ∧ last.promiseJobs = [] := by
  intro reaction
  let ctx : ExecutionContext := {realm := r}
  let start := {f with contexts := [ctx],promiseJobs := []}
  let post := failedThen r start o id l (capAt k) a reason
  let mid := {post with contexts := []}
  let next := {mid with contexts := [ctx],promiseJobs := []}
  have keep : Extends f start := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  obtain ⟨run,_,state,queue,objs,records⟩ :=
    then_throws (caller := caller) (opts := opts) (l := l) (id := id)
      (keep.1 _ _ wait.source) (keep.thenCode throws) clear free other
  have diff : (capAt k).promise ≠ o := by
    intro eq
    have got : f.objects (capAt k).promise = some (initial r.promiseProto) := wait.downstream
    rw [eq,wait.source] at got
    have bad : true = false := congrArg (fun z : Cell => (z.promise.map PromiseSlots.handled).getD false) (Option.some.inj got)
    contradiction
  have away : ⟨k+3⟩ ≠ o := by
    intro eq
    obtain ⟨c,read,tag,_⟩ := wait.pair.reject.live
    rw [eq,wait.source] at read
    cases read
    contradiction
  have code : Code r next ⟨k+3⟩ (.promiseClosure (.resolve ⟨j+1⟩ true)) := by
    obtain ⟨c,read,rest⟩ := wait.pair.reject.live
    exact ⟨_,objs _ _ away read,rest⟩
  let done := delivered r next ⟨k+1⟩ ⟨j+1⟩ true reason
  have sent : Runs dispatch next (destination (capAt k) true reason) done (.ok .undefined) :=
    send code (objs _ _ diff wait.downstream) (records _ _ wait.available) (by simp [Direct])
  have prep : PreparedForJob owner ⟨.thenable o other ⟨fn,none⟩,some r,none⟩ [ctx] := by
    intro _
    exact ⟨by simp,rfl,fun _ bad => by contradiction⟩
  have prepNext : PreparedForJob owner reaction [ctx] := fun _ =>
    ⟨by simp,rfl,fun _ bad => by contradiction⟩
  have atEnd := delivered_at r next ⟨k+1⟩ ⟨j+1⟩ true reason
  have exec : Runs dispatch next (runPromiseJob r reaction.job) done (.ok (some .undefined)) :=
    resume_rejected sent
  have scheduled : mid.promiseJobs = [reaction] := queue
  exact ⟨mid,_,.run idle queued prep run,state,scheduled,.run rfl scheduled prepNext exec,
    ⟨_,false,atEnd.1,rfl⟩,atEnd.2.2.2.2.1⟩


/-- From an actual handler body to two host scheduling steps. The throw
from then wins over either original completion, with no appeal to a
precomputed outcome of PromiseResolve, then or a job. -/
theorem asynchronous_throw {i : Nat} {c : Cell} {w e b : Bool}
    (live : Installed r h i) (atO : h.objects other = some c)
    (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (unbranded : c.promise = none ∧ "PromiseState" ∉ c.undefinedSlots)
    (own : c.base.own (key "then") = some ⟨.data (.object fn) w,e,b⟩)
    (throws : Code r h fn (.promiseClosure (.thunk reason true)))
    (returns : Code r h a (.promiseClosure (.thunk (.object other) false)))
    (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (idle : h.contexts = []) (quiet : h.promiseJobs = [])
    (owner : ScriptOrModule → Realm) (v : Value) (side : Bool) :
    let job : ScheduledPromiseJob := ⟨.thenable ⟨k+1⟩ other ⟨fn,none⟩,some r,none⟩
    let reaction : ScheduledPromiseJob := ⟨resumeJob (capAt (k+5)) ⟨k+4⟩ true reason,none,none⟩
    ∃ queued mid last,
      Runs dispatch h (promiseFinally r r.promiseConstructor a side v)
        queued (.ok (.object (capAt (k+5)).promise)) ∧ queued.promiseJobs = [job] ∧
      RunPromiseJob dispatch owner r queued job mid ∧
      hasState mid ⟨k+1⟩ (.rejected reason) ∧ mid.promiseJobs = [reaction] ∧
      RunPromiseJob dispatch owner r mid reaction last ∧
      hasState last (capAt (k+5)).promise (.rejected reason) ∧ last.promiseJobs = [] := by
  intro job reaction
  obtain ⟨queued,ran,queue,contexts,act,more,next,wait⟩ :=
    cleanup_thenable (caller := caller) (opts := opts) live atO plain untyped unbranded
      own throws clear free returns v side
  rw [quiet,idle] at queue
  obtain ⟨mid,last,both⟩ :=
    wait.reject_thenable (caller := caller) (opts := opts) (other := other)
      act more (next ⟨j+4⟩ (Nat.le_refl _)) (contexts.trans idle) owner queue
  exact ⟨queued,mid,last,ran,queue,both⟩

end Ecma262.Runtime.PromiseHandlers
