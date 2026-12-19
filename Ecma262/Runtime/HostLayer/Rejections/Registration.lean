module

public import Ecma262.Runtime.HostLayer.Rejections.Settlement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.HostLayer.Rejections

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {h f : Heap} {obj : ObjectId} {c : Cell} {r : Realm}
  {react : PromiseReaction} {arg : Value} {flag : Bool} {fs rs : List PromiseReaction}
  {cap : Option PromiseCapability} {a b : Option JobCallback} {u v result : Value}
  {slots : PromiseSlots}

/-- The event decision takes the snapshot *after* the two callbacks have
been captured. The handled flag is still unchanged at this point. -/
def handleStart (h : Heap) (obj : ObjectId) (slots : PromiseSlots) : Heap :=
  match slots.state with
  | .rejected _ => notify h obj slots.handled .handle
  | _ => h

def handledEvents (obj : ObjectId) (slots : PromiseSlots) :=
  match slots.state with
  | .rejected _ => emitted obj slots.handled .handle
  | _ => []

theorem handle_events (h : Heap) (obj : ObjectId) (slots : PromiseSlots) :
    (handleStart h obj slots).rejectionEvents = h.rejectionEvents ++ handledEvents obj slots := by
  cases slots with
  | mk state flag => cases state <;> simp [handleStart,handledEvents,notify_events]

def marked (c : Cell) (state : PromiseState) (cap : Option PromiseCapability)
    (a b : Option JobCallback) : Cell :=
  match state with
  | .pending fs rs => Fields.reactions c cap fs rs a b
  | .fulfilled v => settled c (.fulfilled v) true
  | .rejected v => settled c (.rejected v) true

def schedule (δ : Dispatch) (r : Realm) (h f : Heap) (state : PromiseState)
    (cap : Option PromiseCapability) (a b : Option JobCallback) : Prop :=
  match state with
  | .pending .. => f = h
  | .fulfilled v => Runs δ h (enqueueReaction r ⟨cap,false,a⟩ v) f (.ok ())
  | .rejected v => Runs δ h (enqueueReaction r ⟨cap,true,b⟩ v) f (.ok ())

def returned (cap : Option PromiseCapability) : Value :=
  match cap with
  | none => .undefined
  | some result => .object result.promise

def Installed (δ : Dispatch) (r : Realm) (obj : ObjectId) (h f : Heap) (c : Cell)
    (slots : PromiseSlots) (cap : Option PromiseCapability) (a b : Option JobCallback)
    (result : Value) : Prop :=
  ∃ mid, schedule δ r (handleStart h obj slots) mid slots.state cap a b ∧
    f = mid.set obj (marked c slots.state cap a b) ∧ result = returned cap

theorem installed_events (work : Installed δ r obj h f c slots cap a b result) :
    f.rejectionEvents = h.rejectionEvents ++ handledEvents obj slots ∧
    f.objects obj = some (marked c slots.state cap a b) ∧ result = returned cap := by
  obtain ⟨mid,run,rfl,rfl⟩ := work
  refine ⟨?_,by simp [Heap.set],rfl⟩
  change mid.rejectionEvents = _
  rw [← handle_events]
  cases slots with
  | mk state flag =>
    cases state
    · exact congrArg Heap.rejectionEvents run
    · obtain ⟨_,rfl,_⟩ := enqueue run
      rfl
    · obtain ⟨_,rfl,_⟩ := enqueue run
      rfl

theorem enqueue_then {k : Unit → Program α} {answer : Outcome α} :
    Runs δ h (Program.bind (enqueueReaction r react arg) k) f answer ↔
      ∃ mid, Runs δ h (enqueueReaction r react arg) mid (.ok ()) ∧ Runs δ mid (k ()) f answer := by
  constructor
  · intro run
    obtain ⟨mid,_,job,more⟩ := Conventions.steps_iff.mp run
    obtain ⟨_,_,rfl⟩ := enqueue job
    exact ⟨mid,job,more⟩
  · rintro ⟨_,job,more⟩
    exact Runs.bind_normal job more

private theorem enqueue_write {expected : Value} {new : Cell}
    (live : h.objects obj = some c) :
    Runs δ h (Program.bind (enqueueReaction r react arg)
      (fun _ => Program.bind (write obj new) (fun _ => .done expected))) f (.ok result) ↔
      ∃ mid, Runs δ h (enqueueReaction r react arg) mid (.ok ()) ∧
        f = mid.set obj new ∧ result = expected := by
  rw [enqueue_then]
  apply exists_congr
  intro mid
  apply and_congr_right
  intro job
  obtain ⟨_,rfl,_⟩ := enqueue job
  rw [write_then (show (Fields.posted h _ _).objects obj = some c from live)]
  simp only [Program.done,EnvironmentRecords.finish_iff,Except.ok.injEq]

/-- The two callback operations in PerformPromiseThen can themselves
invoke host code. This relation fixes precisely which heap carries
the promise whose [[PromiseIsHandled]] is tested. -/
def Registration (δ : Dispatch) (r : Realm) (h f : Heap) (obj : ObjectId) (u v : Value)
    (cap : Option PromiseCapability) (result : Value) : Prop :=
  ∃ first a after b c slots,
    Runs δ h (promiseHandler r.browser u) first (.ok a) ∧
    Runs δ first (promiseHandler r.browser v) after (.ok b) ∧
    after.objects obj = some c ∧ c.promise = some slots ∧
    Installed δ r obj after f c slots cap a b result

theorem registration_iff :
    Runs δ h (performPromiseThen r obj u v cap) f (.ok result) ↔
      Registration δ r h f obj u v cap result := by
  unfold Registration performPromiseThen
  simp only [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl]
  rw [Ecma262.Runtime.Conventions.bind_ok_iff]
  apply exists_congr; intro first
  apply exists_congr; intro a
  rw [Ecma262.Runtime.Conventions.bind_ok_iff]
  simp only [read_then,slots_then,← exists_and_left]
  apply exists_congr; intro after
  apply exists_congr; intro b
  apply exists_congr; intro cell
  apply exists_congr; intro s
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro live
  apply and_congr_right; intro _
  rcases s with ⟨_ | value | reason,flag⟩
  · simp only [Installed,schedule,handleStart,exists_eq_left]
    have done : ∀ (n : Cell) (x : Value),
      Runs δ after (Program.bind (write obj n) (fun _ => .done x)) f (.ok result) ↔
        f = after.set obj n ∧ result = x := by
      intro n x
      rw [write_then live]
      simp only [Program.done,EnvironmentRecords.finish_iff,Except.ok.injEq]
    cases cap <;> exact done _ _
  · cases cap <;> exact enqueue_write live
  · cases flag
    · have seen : (event after obj .handle).objects obj = some cell := live
      have observed := (track_then (δ := δ) (h := after) (f := f) (obj := obj) (k :=
        (fun _ => Program.bind (enqueueReaction r ⟨cap,true,b⟩ reason) (fun _ =>
          Program.bind (write obj (settled cell (.rejected reason) true)) (fun _ =>
          .done (returned cap))))) (out := .ok result) (op := .handle)).trans (enqueue_write seen)
      cases cap <;> exact observed
    · cases cap <;> exact enqueue_write live

private theorem callback_ok {browser : Bool} {out : Outcome (Option JobCallback)}
    (work : Runs δ h (promiseHandler browser v) f out) : ∃ cb, out = .ok cb := by
  cases v <;> try (cases work; exact ⟨none,rfl⟩)
  case object fn =>
    have found : ∃ cell, h.objects fn = some cell := by
      cases work with
      | step rd _ =>
        obtain ⟨cell,live,_⟩ := EnvironmentRecords.evidence rd
        exact ⟨cell,live⟩
    obtain ⟨cell,live⟩ := found
    have result := (Fields.handler live).mp work
    split at result
    · obtain ⟨_,_,rfl⟩ := result
      exact ⟨_,rfl⟩
    · exact ⟨none,result.2⟩

private theorem wrote_ok {out : Outcome Value} {new : Cell}
    (run : Runs δ h (Program.bind (write obj new) (fun _ => .done result)) f out) :
    out = .ok result := by
  cases run with
  | step cmd rest =>
    obtain ⟨_,rfl,rfl⟩ := witnessed cmd
    cases rest
    rfl

private theorem posted_ok {out : Outcome Value} {new : Cell}
    (run : Runs δ h (Program.bind (enqueueReaction r react arg)
      (fun _ => Program.bind (write obj new) (fun _ => .done result))) f out) :
    out = .ok result := by
  obtain ⟨_,_,done⟩ := enqueue_then.mp run
  exact wrote_ok done

theorem normal {out : Outcome Value}
    (run : Runs δ h (performPromiseThen r obj u v cap) f out) : out = .ok (returned cap) := by
  unfold performPromiseThen at run
  obtain ⟨_,_,one,more⟩ := Conventions.steps_iff.mp run
  obtain ⟨a,rfl⟩ := callback_ok one
  obtain ⟨after,_,two,more⟩ := Conventions.steps_iff.mp more
  obtain ⟨b,rfl⟩ := callback_ok two
  obtain ⟨cell,_,rest⟩ := read_then.mp more
  obtain ⟨⟨_ | value | reason,flag⟩,_,done⟩ := slots_then.mp rest
  · cases cap <;> exact wrote_ok done
  · cases cap <;> exact posted_ok done
  · cases flag
    · cases done with
      | step cmd tail =>
        obtain ⟨rfl,rfl⟩ := witnessed cmd
        cases cap <;> exact posted_ok tail
    · cases cap <;> exact posted_ok done

theorem then_iff {out : Outcome Value} :
    Runs δ h (performPromiseThen r obj u v cap) f out ↔
      out = .ok (returned cap) ∧ Registration δ r h f obj u v cap (returned cap) := by
  constructor
  · intro run
    have done := normal run
    subst out
    exact ⟨rfl,registration_iff.mp run⟩
  · rintro ⟨rfl,trace⟩
    exact registration_iff.mpr trace

/-- Even with no callable rejection handler the request counts as
handling the promise. It creates a thrower job and marks it handled. -/
def unobservedThen (h : Heap) (obj : ObjectId) (c : Cell) (reason : Value) (flag : Bool)
    (cap : Option PromiseCapability) : Heap :=
  (Fields.posted (notify h obj flag .handle)
    (.reaction ⟨cap,true,none⟩ reason) none).set obj (settled c (.rejected reason) true)

theorem no_callbacks {out : Outcome Value}
    (live : h.objects obj = some c) (rejected : c.promise = some ⟨.rejected arg,flag⟩) :
    Runs δ h (performPromiseThen r obj .undefined .undefined cap) f out ↔
      f = unobservedThen h obj c arg flag cap ∧ out = .ok (returned cap) := by
  rw [then_iff]
  constructor
  · rintro ⟨done,_,_,_,_,cell,s,a,b,found,slots,mid,job,rfl,_⟩
    cases a; cases b
    rw [live] at found
    cases found
    rw [rejected] at slots
    cases slots
    cases job with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := witnessed cmd
      cases rest
      exact ⟨rfl,done⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,h,none,h,none,c,_,.done,.done,live,rejected,_,.step .enqueuePromise .done,rfl,rfl⟩

/-- Two successive registrations on a rejected promise enqueue two
jobs, but only the first can append a handle event. -/
theorem repeated {mid : Heap} {cap' : Option PromiseCapability} {out out' : Outcome Value}
    (live : h.objects obj = some c) (rejected : c.promise = some ⟨.rejected arg,flag⟩)
    (one : Runs δ h (performPromiseThen r obj .undefined .undefined cap) mid out)
    (two : Runs δ mid (performPromiseThen r obj .undefined .undefined cap') f out') :
    mid.rejectionEvents = h.rejectionEvents ++ emitted obj flag .handle ∧
    f.rejectionEvents = mid.rejectionEvents ∧
    f.promiseJobs.length = h.promiseJobs.length + 2 := by
  obtain ⟨rfl,_⟩ := (no_callbacks live rejected).mp one
  have now : (unobservedThen h obj c arg flag cap).objects obj =
      some (settled c (.rejected arg) true) := by simp [unobservedThen,Heap.set]
  obtain ⟨rfl,_⟩ := (no_callbacks now (arg := arg) (flag := true) rfl).mp two
  refine ⟨notify_events h obj flag .handle,rfl,?_⟩
  cases flag <;> simp [unobservedThen,notify,event,Fields.posted,Heap.set]

end Ecma262.Runtime.HostLayer.Rejections
