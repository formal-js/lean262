module

public import Ecma262.Runtime.HostLayer.Fields.Records
public import Ecma262.Runtime.JobCallback.Laws
public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.WeakProcessing
public import Ecma262.Runtime.PromiseJobs

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Fields
open SourceSuccess

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h f mid : Heap} {r : Realm} {fn obj ctor : ObjectId} {token : Option Nat}
    {c function : Cell} {cap : Option PromiseCapability} {browser : Bool} {cb : JobCallback}

def Captured (δ : Dispatch) (browser : Bool) (h f : Heap) (fn : ObjectId) (data : Option Nat) :=
  if browser then Runs δ h (δ.host.makeJobCallback fn) f (.ok data)
  else f = h ∧ data = none

theorem capture :
    Runs δ h (hostMakeJobCallback browser fn) f (.ok cb) ↔
      cb.callback = fn ∧ Captured δ browser h f fn cb.hostDefined := by
  cases browser
  · cases cb
    simp only [JobCallback.default_make,Program.done,EnvironmentRecords.finish_iff,
      Except.ok.injEq,JobCallback.mk.injEq,Captured,Bool.false_eq_true,ite_false]
    exact and_left_comm
  · cases cb
    simp only [JobCallback.browser_make,Except.ok.injEq,JobCallback.mk.injEq,
      Captured,ite_true]
    constructor
    · rintro ⟨_,work,rfl,rfl⟩
      exact ⟨rfl,work⟩
    · rintro ⟨rfl,work⟩
      exact ⟨_,work,rfl,rfl⟩

/-- The handler is captured when the reaction is registered. A
non-callable input never reaches the host's capture operation. -/
theorem handler (live : h.objects fn = some function) {out : Outcome (Option JobCallback)} :
    Runs δ h (promiseHandler browser (.object fn)) f out ↔
      if function.callable then
        ∃ token, Captured δ browser h f fn token ∧ out = .ok (some ⟨fn,token⟩)
      else f = h ∧ out = .ok none := by
  constructor
  · intro work
    cases work with
    | step read next =>
      obtain ⟨_,here,rfl,eq⟩ := EnvironmentRecords.evidence read
      cases eq
      rw [live] at here
      cases here
      cases ok : function.callable
      · simp only [Program.bind,ok] at next
        cases next
        exact ⟨rfl,rfl⟩
      · simp only [Program.bind,ok] at next
        change Runs δ _ (Program.bind (hostMakeJobCallback browser fn)
          (fun cb => .done (some cb))) f out at next
        obtain ⟨_,_,work,tail⟩ := Conventions.steps_iff.mp next
        obtain ⟨b,rfl,equal⟩ := JobCallback.preserves_function work
        cases tail
        exact ⟨b.hostDefined,(capture.mp work).2,by rw [← equal]⟩
  · intro result
    refine .step (.read live) ?_
    cases ok : function.callable <;> simp only [ok,Program.bind,Bool.false_eq_true,ite_false,
      ite_true] at result ⊢
    · obtain ⟨rfl,rfl⟩ := result
      exact .done
    · obtain ⟨t,hook,rfl⟩ := result
      change Runs δ h (Program.bind (hostMakeJobCallback browser fn) (fun cb => .done (some cb))) f _
      exact Runs.bind_normal ((capture (cb := ⟨fn,t⟩)).mpr ⟨rfl,hook⟩) .done

def reactions (c : Cell) (cap : Option PromiseCapability) (fs rs : List PromiseReaction)
    (onFulfilled onRejected : Option JobCallback) : Cell :=
  {c with promise := some {state := .pending (fs ++ [⟨cap,false,onFulfilled⟩]) (rs ++ [⟨cap,true,onRejected⟩]),handled := true}}

/-- Both host captures precede the read of the promise. An effect of
the first capture is visible at the second, and the second may also
have performed effects by the time the lists are appended. -/
theorem pending_handlers {after : Heap} {a b : ObjectId} {ca cb : Cell}
    {data data' : Option Nat} {fs rs : List PromiseReaction} {flag : Bool}
    (fa : h.objects a = some ca) (ac : ca.callable = true)
    (captureA : Captured δ r.browser h mid a data)
    (fb : mid.objects b = some cb) (bc : cb.callable = true)
    (captureB : Captured δ r.browser mid after b data')
    (live : after.objects obj = some c)
    (pending : c.promise = some ⟨.pending fs rs,flag⟩) :
    let changed := reactions c cap fs rs (some ⟨a,data⟩) (some ⟨b,data'⟩)
    Runs δ h (performPromiseThen r obj (.object a) (.object b) cap)
      (after.set obj changed) (.ok (cap.map (fun q => Value.object q.promise) |>.getD .undefined)) := by
  intro changed
  unfold performPromiseThen
  apply Runs.bind_normal (h' := mid) (a := some (JobCallback.mk a data))
  · exact (handler fa).mpr (by rw [ac]; exact ⟨_,captureA,rfl⟩)
  apply Runs.bind_normal (h' := after) (a := some (JobCallback.mk b data'))
  · exact (handler fb).mpr (by rw [bc]; exact ⟨_,captureB,rfl⟩)
  refine .step (.read live) ?_
  simp only [Program.bind,pending]
  refine .step .resolve (.step (.write live) ?_)
  cases cap <;> exact .done

def posted (h : Heap) (job : PromiseJob) (owner : Option Realm) : Heap :=
  {h with promiseJobs := h.promiseJobs ++ [ScheduledPromiseJob.mk job owner (getActiveScriptOrModule h.contexts)]}

theorem reaction {arg : Value} {reject : Bool} {owner : Realm}
    (found : Runs δ h (jobRealm r cb) mid (.ok owner)) :
    let recd : PromiseReaction := ⟨cap,reject,some cb⟩
    Runs δ h (enqueueReaction r recd arg) (posted mid (.reaction recd arg) (some owner)) (.ok ()) := by
  intro recd
  apply Runs.bind_normal (h' := mid) (a := some owner)
  · exact Runs.bind_normal found .done
  exact .step .enqueuePromise .done

theorem thenable {other : ObjectId} {owner : Realm}
    (found : Runs δ h (jobRealm r cb) mid (.ok owner)) :
    Runs δ h (enqueueThenable r obj other cb) (posted mid (.thenable obj other cb) (some owner))
      (.ok ()) :=
  Runs.bind_normal found (.step .enqueuePromise .done)

/-- At a browser host, even the cleanup hook receives the exact
callback record stored earlier, separately from the per-call token. -/
theorem execute_reaction {arg result : Value} {reject : Bool}
    (browser : r.browser = true)
    (enter : Runs δ h (δ.host.enterJobCallback cb .undefined [arg]) before (.ok saved))
    (invoke : Runs δ before (call (.object cb.callback) .undefined [arg]) mid (.ok result))
    (leave : Runs δ mid (δ.host.leaveJobCallback cb .undefined [arg] saved (.ok result)) f (.ok ())) :
    Runs δ h (runPromiseJob r (.reaction ⟨none,reject,some cb⟩ arg)) f (.ok none) := by
  have used : Runs δ h (hostCallJobCallback r.browser cb .undefined [arg]) f (.ok result) := by
    rw [browser]
    exact JobCallback.browser_call.mpr ⟨_,_,_,enter,invoke,leave⟩
  exact Runs.bind_normal used.capture .done

/-- Registration on the FinalizationRegistry path also captures exactly
once. The installed slots are computed from the post-hook cell. -/
theorem registry {proto : ObjectId}
    (live : h.objects fn = some function) (callable : function.callable = true)
    (chosen : Runs δ h (getPrototypeFromConstructor r ctor (fun owner => owner.weakProto .registry))
      mid (.ok proto))
    (fresh : mid.objects obj = none)
    (made : Captured δ r.browser (mid.set obj (registryBeforeCapture r proto)) f fn token)
    (found : f.objects obj = some c) :
    let after := f.set obj (registryAfterCapture c ⟨fn,token⟩)
    Runs δ h (finalizationRegistryConstructor r (some ctor) (.object fn)) after (.ok obj) ∧
      ∃ stored, after.objects obj = some stored ∧ stored.finalization =
        some ⟨⟨fn,token⟩,[]⟩ := by
  intro after
  refine ⟨?_,_,Heap.get_set ..,rfl⟩
  have hook := (capture (cb := ⟨fn,token⟩)).mpr ⟨rfl,made⟩
  refine .step (.read live) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal chosen
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal hook
  exact .step (.read found) (.step (.write found) .done)

/-- Removal of a cleared cell precedes invocation. Even on an abrupt
return from the function, the token passed to the job hooks is the one
captured at registration. -/
theorem cleanup_throw {cells : List FinalizationCell} {i : Nat} {held : FinalizationCell}
    {e : Abrupt} (live : h.objects obj = some c)
    (slots : c.finalization = some ⟨cb,cells⟩)
    (atIndex : cells[i]? = some held) (cleared : held.target = none)
    (invoke : Runs δ (h.set obj {c with finalization := some ⟨cb,cells.eraseIdx i⟩})
      (hostCallJobCallback (c.realm.any Realm.browser) cb .undefined [held.held]) f (.error e)) :
    Runs δ h (cleanupFinalizationRegistry obj) f (.error e) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slots]
  refine .step .resolve (.loop (.abrupt ?_) .done)
  refine .step (.read live) ?_
  simp only [Program.bind,slots]
  refine .step .resolve (.step (.chooseCleared atIndex cleared) ?_)
  simp only [Program.bind,atIndex]
  refine .step .resolve (.step (.write live) ?_)
  change Runs δ _ (Program.bind (hostCallJobCallback (c.realm.any Realm.browser) cb .undefined [held.held])
    (fun _ => .done (Sum.inl () : Unit ⊕ Unit))) f (.error e)
  exact Runs.bind_abrupt invoke

end Ecma262.Runtime.HostLayer.Fields
