module

public import Ecma262.Runtime.HostLayer.Rejections.Events
public import Ecma262.Runtime.HostLayer.Fields.Jobs

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Rejections

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {obj : ObjectId} {c : Cell} {r : Realm}
  {react : PromiseReaction} {arg : Value} {flag : Bool} {fs rs : List PromiseReaction}

theorem read_then {k : Cell → Program α} {out : Outcome α} :
    Runs δ h (Program.bind (read obj) k) f out ↔
      ∃ cell, h.objects obj = some cell ∧ Runs δ h (k cell) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨cell,present,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      exact ⟨cell,present,rest⟩
  · rintro ⟨cell,present,rest⟩
    exact .step (.read present) rest

theorem slots_then {k : PromiseSlots → Program α} {out : Outcome α} {s : Option PromiseSlots} :
    Runs δ h (Program.bind (required s) k) f out ↔
      ∃ slots, s = some slots ∧ Runs δ h (k slots) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨slots,present,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      exact ⟨slots,present,rest⟩
  · rintro ⟨slots,rfl,rest⟩
    exact .step .resolve rest

theorem write_then {k : Unit → Program α} {out : Outcome α} {new : Cell}
    (live : h.objects obj = some c) :
    Runs δ h (Program.bind (write obj new) k) f out ↔ Runs δ (h.set obj new) (k ()) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨_,rfl,rfl⟩ := witnessed cmd
      exact rest
  · exact fun rest => .step (.write live) rest

theorem track_then {k : Unit → Program α} {out : Outcome α} {op : Operation} :
    Runs δ h (Program.bind (rejectionTracker obj op.flag) k) f out ↔
      Runs δ (event h obj op) (k ()) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := witnessed cmd
      exact rest
  · exact fun rest => .step .trackRejection rest

theorem enqueue {out : Outcome Unit} (run : Runs δ h (enqueueReaction r react arg) f out) :
    ∃ owner, f = Fields.posted h (.reaction react arg) owner ∧ out = .ok () := by
  rcases react with ⟨cap,rej,_|cb⟩
  · cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := witnessed cmd
      cases rest
      exact ⟨none,rfl,rfl⟩
  · unfold enqueueReaction at run
    obtain ⟨_,_,lookup,rest⟩ := Conventions.steps_iff.mp run
    change Runs δ h (Program.bind (jobRealm r cb) (fun realm => .done (some realm))) _ _ at lookup
    obtain ⟨_,_,realm,done⟩ := Conventions.steps_iff.mp lookup
    obtain ⟨rfl,owner,rfl⟩ := job_realm realm
    cases done
    cases rest with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := witnessed cmd
      cases tail
      exact ⟨some owner,rfl,rfl⟩

/-- TriggerPromiseReactions appends every job in order. Even the realm
lookup for a revoked handler cannot issue a tracker call. -/
theorem batch {out : Outcome Unit}
    (run : Runs δ h (triggerPromiseReactions r rs arg) f out) :
    ∃ extra, f = {h with promiseJobs := h.promiseJobs ++ extra} ∧
      extra.map ScheduledPromiseJob.job = rs.map (fun x => PromiseJob.reaction x arg) ∧
      out = .ok () := by
  induction rs generalizing h with
  | nil =>
    cases run
    exact ⟨[],by rw [List.append_nil],rfl,rfl⟩
  | cons x xs ih =>
    rw [triggerPromiseReactions] at run
    obtain ⟨_,_,one,more⟩ := Conventions.steps_iff.mp run
    obtain ⟨owner,rfl,rfl⟩ := enqueue one
    obtain ⟨rest,rfl,ordered,done⟩ := ih more
    refine ⟨⟨.reaction x arg,owner,getActiveScriptOrModule h.contexts⟩ :: rest,?_,?_,done⟩
    · simp [Fields.posted]
    · simp [ordered]

def settled (c : Cell) (state : PromiseState) (flag : Bool) : Cell :=
  {c with promise := some ⟨state,flag⟩}

def rejectStart (h : Heap) (obj : ObjectId) (c : Cell) (reason : Value) (flag : Bool) :=
  notify (h.set obj (settled c (.rejected reason) flag)) obj flag .reject

/-- The rejection is installed before the tracker. All reaction jobs
are scheduled from that already observed heap. -/
theorem reject_iff {out : Outcome Unit} (live : h.objects obj = some c)
    (pending : c.promise = some ⟨.pending fs rs,flag⟩) :
    Runs δ h (rejectPromise r obj arg) f out ↔
      Runs δ (rejectStart h obj c arg flag) (triggerPromiseReactions r rs arg) f out := by
  simp only [rejectPromise,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    read_then,live,Option.some.injEq,exists_eq_left',slots_then,pending,write_then live]
  cases flag
  · exact track_then (op := .reject)
  · rfl

theorem fulfill_iff {out : Outcome Unit} (live : h.objects obj = some c)
    (pending : c.promise = some ⟨.pending fs rs,flag⟩) :
    Runs δ h (fulfillPromise r obj arg) f out ↔
      Runs δ (h.set obj (settled c (.fulfilled arg) flag)) (triggerPromiseReactions r fs arg) f out := by
  simp only [fulfillPromise,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    read_then,live,Option.some.injEq,exists_eq_left',slots_then,pending,write_then live]
  rfl

theorem reject_events {out : Outcome Unit} (live : h.objects obj = some c)
    (pending : c.promise = some ⟨.pending fs rs,flag⟩)
    (run : Runs δ h (rejectPromise r obj arg) f out) :
    f.rejectionEvents = h.rejectionEvents ++ emitted obj flag .reject ∧
    f.objects obj = some (settled c (.rejected arg) flag) ∧ out = .ok () := by
  obtain ⟨extra,rfl,_,rfl⟩ := batch ((reject_iff live pending).mp run)
  refine ⟨notify_events _ _ _ _,?_,rfl⟩
  cases flag <;> simp [rejectStart,notify,event,Heap.set]

theorem fulfill_events {out : Outcome Unit} (live : h.objects obj = some c)
    (pending : c.promise = some ⟨.pending fs rs,flag⟩)
    (run : Runs δ h (fulfillPromise r obj arg) f out) :
    f.rejectionEvents = h.rejectionEvents ∧
    f.objects obj = some (settled c (.fulfilled arg) flag) ∧ out = .ok () := by
  obtain ⟨extra,rfl,_,rfl⟩ := batch ((fulfill_iff live pending).mp run)
  exact ⟨rfl,by simp [Heap.set],rfl⟩

end Ecma262.Runtime.HostLayer.Rejections
