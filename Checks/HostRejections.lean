import Ecma262.Runtime.HostLayer.Rejections
import Ecma262.Runtime.Runner.Base

namespace Checks.HostRejections

open Ecma262 Ecma262.Runtime Ecma262.Runtime.HostLayer.Rejections

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {h : Heap} {r : Realm} {obj fn : ObjectId} {c handler : Cell} {reason : Value}

theorem executable (δ : Dispatch) (run : Runner.Evaluate δ) (s : Runner.Supply)
    (h : Heap) (obj : ObjectId) (op : Operation) :
    Runner.command δ run s h (.trackRejection obj op.flag) =
      .ok ⟨event h obj op,.ok (),s,.trackRejection⟩ := rfl

theorem rejection_then_twice (δ : Dispatch) (r : Realm) (reason : Value)
    (live : h.objects obj = some c) (pending : c.promise = some ⟨.pending [] [],false⟩) :
    ∃ rejected first last,
      Runs δ h (rejectPromise r obj reason) rejected (.ok ()) ∧
      Runs δ rejected (performPromiseThen r obj .undefined .undefined) first (.ok .undefined) ∧
      Runs δ first (performPromiseThen r obj .undefined .undefined) last (.ok .undefined) ∧
      last.rejectionEvents = h.rejectionEvents ++ [(obj,false),(obj,true)] ∧
      last.promiseJobs.length = h.promiseJobs.length + 2 := by
  have rejected : Runs δ h (rejectPromise r obj reason) (rejectStart h obj c reason false) (.ok ()) :=
    (reject_iff live pending).mpr .done
  obtain ⟨events,found,_⟩ := reject_events live pending rejected
  have first := (no_callbacks (r := r) (δ := δ) (cap := none) (arg := reason)
    (flag := false) found rfl).mpr ⟨rfl,rfl⟩
  have now : (unobservedThen (rejectStart h obj c reason false) obj
      (settled c (.rejected reason) false) reason false none).objects obj =
      some (settled (settled c (.rejected reason) false) (.rejected reason) true) := by
    simp [unobservedThen,Heap.set]
  have last := (no_callbacks (r := r) (δ := δ) (cap := none) (arg := reason)
    (flag := true) now rfl).mpr ⟨rfl,rfl⟩
  obtain ⟨more,same,length⟩ := repeated found rfl first last
  refine ⟨_,_,_,rejected,first,last,?_,length⟩
  rw [same,more,events,List.append_assoc]
  rfl

theorem handle_before_reject (δ : Dispatch) (r : Realm) (reason : Value)
    (live : h.objects obj = some c) (pending : c.promise = some ⟨.pending [] [],false⟩) :
    ∃ first last,
      Runs δ h (performPromiseThen r obj .undefined .undefined) first (.ok .undefined) ∧
      Runs δ first (rejectPromise r obj reason) last (.ok ()) ∧
      last.rejectionEvents = h.rejectionEvents ∧
      last.promiseJobs = h.promiseJobs ++ [⟨.reaction ⟨none,true,none⟩ reason,none,
        getActiveScriptOrModule h.contexts⟩] := by
  let updated := HostLayer.Fields.reactions c none [] [] none none
  have first : Runs δ h (performPromiseThen r obj .undefined .undefined)
      (h.set obj updated) (.ok .undefined) :=
    registration_iff.mpr ⟨h,none,h,none,c,_,.done,.done,live,pending,h,rfl,rfl,rfl⟩
  have now : (h.set obj updated).objects obj = some updated := by simp [Heap.set]
  let last := HostLayer.Fields.posted (rejectStart (h.set obj updated) obj updated reason true)
    (.reaction ⟨none,true,none⟩ reason) none
  refine ⟨_,last,first,?_,rfl,rfl⟩
  exact (reject_iff now (fs := [⟨none,false,none⟩]) (rs := [⟨none,true,none⟩])
    (flag := true) rfl).mpr (.step .enqueuePromise .done)

/-- The callback capture registers the first handler from inside an
outer registration. The outer call must see the mark and skip its own
notification even though the promise was unhandled at entry. -/
def nested (δ : Dispatch) (r : Realm) (obj : ObjectId) : Dispatch :=
  {δ with host := {δ.host with makeJobCallback := fun _ => do
    let _ ← performPromiseThen r obj .undefined .undefined
    return some 7}}

theorem reentrant (δ : Dispatch) (browser : r.browser = true) (live : h.objects obj = some c)
    (rejected : c.promise = some ⟨.rejected reason,false⟩)
    (found : h.objects fn = some handler) (callable : handler.callable = true) :
    ∃ f, Runs (nested δ r obj) h (performPromiseThen r obj (.object fn) .undefined) f
      (.ok .undefined) ∧ f.rejectionEvents = h.rejectionEvents ++ [(obj,true)] ∧
        f.promiseJobs.length = h.promiseJobs.length + 2 := by
  let mid := unobservedThen h obj c reason false none
  have inner : Runs (nested δ r obj) h (performPromiseThen r obj .undefined .undefined) mid
      (.ok .undefined) := (no_callbacks live rejected).mpr ⟨rfl,rfl⟩
  have capture : HostLayer.Fields.Captured (nested δ r obj) r.browser h mid fn (some 7) := by
    rw [browser]
    exact Runs.bind_normal inner .done
  have onYes : Runs (nested δ r obj) h (promiseHandler r.browser (.object fn)) mid
      (.ok (some ⟨fn,some 7⟩)) :=
    (HostLayer.Fields.handler found).mpr (by rw [callable]; exact ⟨_,capture,rfl⟩)
  have current : mid.objects obj = some (settled c (.rejected reason) true) := by
    simp [mid,unobservedThen,Heap.set]
  let last := unobservedThen mid obj (settled c (.rejected reason) true) reason true none
  refine ⟨last,registration_iff.mpr ⟨mid,_,mid,none,_,⟨.rejected reason,true⟩,
    onYes,.done,current,rfl,_,.step .enqueuePromise .done,rfl,rfl⟩,rfl,?_⟩
  simp [last,mid,unobservedThen,notify,event,HostLayer.Fields.posted,Heap.set]

end Checks.HostRejections
