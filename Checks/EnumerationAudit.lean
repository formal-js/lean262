import Ecma262.Runtime.EnumerationAudit

namespace Checks.EnumerationAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Enumeration

def id : ObjectId := ⟨1⟩
def target : ObjectId := ⟨2⟩
def x := lit "x"
def y := lit "y"
def z := lit "z"
def prop : Property := ⟨.data .null true,true,true⟩
def original : Ordinary :=
  (((Ordinary.create none).put (.str z) prop).put (.str x) prop).put (.str y) prop

/-- z was just returned under the reference algorithm. The loop body
now deletes it, releasing the order constraint for the next call. -/
def state : ForInIterator :=
  {object := some target,objectVisited := true,visited := [z],remaining := [x,y]}
def iterator : Cell := {base := .create none,forInIterator := some state}
def initial : Heap where
  envs := fun _ => none
  objects := fun o => if o = target then some {base := original}
    else if o = id then some iterator else none
  guards := [(id,.watch target [])]

def current : Cell := {base := original.remove (.str z)}
def released := initial.set target current
def queued : Frontier :=
  {current := some target,unprocessed := some [],visited := [y,x,z],ready := [y],delivered := [x]}
def drained : Frontier := {queued with ready := [],delivered := [y,x]}
def finished : Frontier := {drained with current := none,unprocessed := none}
def first (r : Realm) := deliver r released id iterator queued (some x) ⟨3⟩
def removed (r : Realm) := (first r).set target {base := current.base.remove (.str y)}
def second (r : Realm) :=
  deliver r (removed r) id {iterator with forInIterator := some (parked queued)}
    drained (some y) ⟨4⟩
def last (r : Realm) :=
  deliver r (second r) id {iterator with forInIterator := some (parked drained)}
    finished none ⟨5⟩

def body (k : JSString) : Program Unit := do
  if k = x then
    let _ ← invoke target (.delete (.str y))

theorem trigger (r : Realm) :
    Runs (runtimeDispatch r) initial (invoke target (.delete (.str z))) released (.ok true) ∧
      released.enumerations id = some .varying := by
  have live : initial.objects target = some {base := original} := rfl
  exact ⟨.step (.invoke live rfl (.step (.write live) .done)) .done,(by with_unfolding_all rfl)⟩

theorem first_answer (r : Realm) :
    Answer (runtimeDispatch r) released (resumeFrontier state) released queued (some x) := by
  have live : released.objects target = some current := rfl
  have one : Runs (runtimeDispatch r) released (invoke target (.own (.str x)))
      released (.ok (some prop)) := .step (.invoke live rfl .done) .done
  have two : Runs (runtimeDispatch r) released (invoke target (.own (.str y)))
      released (.ok (some prop)) := .step (.invoke live rfl .done) .done
  refine .more (.descriptor (left := []) (right := [y]) rfl rfl (by decide) one) ?_
  refine .more (.descriptor (left := []) (right := []) rfl rfl (by decide) two) ?_
  exact .emit (left := [y]) (right := []) rfl

theorem deletion (r : Realm) :
    Runs (runtimeDispatch r) (first r) (body x) (removed r) (.ok ()) ∧
      ((removed r).objects target).bind (fun c => c.base.own (.str y)) = none := by
  have live : (first r).objects target = some current := rfl
  exact ⟨.step (.invoke live rfl (.step (.write live) .done)) .done,rfl⟩

/-- Both descriptors are processed before x is delivered. Deleting y
afterwards does not make it disappear from the private ready list. -/
theorem after_deletion (r : Realm) :
    Trace (runtimeDispatch r) id (Planned r (runtimeDispatch r) id) body released
      (resumeFrontier state) [x,y] (last r) finished := by
  apply (trace_iff (runtime_results r {} none {})).mpr
  have start : Active released id (resumeFrontier state) :=
    ⟨(trigger r).2,iterator,state,rfl,rfl,rfl⟩
  have next : Active (removed r) id queued :=
    ⟨(by with_unfolding_all rfl),{iterator with forInIterator := some (parked queued)},parked queued,rfl,rfl,rfl⟩
  have endStep : Active (second r) id drained :=
    ⟨(by with_unfolding_all rfl),{iterator with forInIterator := some (parked drained)},parked drained,rfl,rfl,rfl⟩
  have parent : Runs (runtimeDispatch r) (second r) (invoke target .getProto) (second r)
      (.ok none) := by
    have live : (second r).objects target = some {base := current.base.remove (.str y)} := rfl
    exact .step (.invoke live rfl .done) .done
  refine .yield (obj := ⟨3⟩) start ⟨released,iterator,first_answer r,rfl,rfl,rfl⟩ (deletion r).1 ?_
  refine .yield (obj := ⟨4⟩) (mid := second r) (resumed := second r) next
    ⟨removed r,{iterator with forInIterator := some (parked queued)},
      .emit (left := []) (right := []) rfl,rfl,rfl,rfl⟩ .done ?_
  exact .done (obj := ⟨5⟩) endStep ⟨second r,{iterator with forInIterator := some (parked drained)},
    .more (.parent rfl rfl parent) (.done rfl rfl rfl),rfl,rfl,rfl⟩

theorem dispatch_trace (r : Realm) :
    Trace (runtimeDispatch r) id (Dispatched r (runtimeDispatch r) id) body released
      (resumeFrontier state) [x,y] (last r) finished :=
  (after_deletion r).dispatch

theorem dispatch_after_deletion (r : Realm) :
    Runs (runtimeDispatch r) (removed r) (dispatch r (.object id)) (second r) (.ok (.object ⟨4⟩)) := by
  have live : (removed r).objects id = some {iterator with forInIterator := some (parked queued)} :=
    rfl
  exact ((parked_reply_iff (runtime_results r {} none {}) live rfl (by with_unfolding_all rfl)
    (result := some y) (g := drained)).mpr
    ⟨removed r,_,.emit (left := []) (right := []) rfl,live,rfl,rfl⟩).1

theorem refuse_early_done (r : Realm) :
    ¬Runs (runtimeDispatch r) (removed r) (perform queued .done) final out := by
  simp only [perform,checked_iff]
  exact fun ⟨⟨bad,_,_⟩,_⟩ => nomatch bad

theorem reject_forged (r : Realm) :
    ¬Runs (runtimeDispatch r) (removed r) (perform queued (.emit [] x [])) final out := by
  simp only [perform,checked_iff]
  exact fun ⟨bad,_⟩ => (by decide : queued.ready ≠ [] ++ x :: []) bad

/-- An observable refresh may produce no additions. Preserve all of
its effects even though the work list itself is unchanged. -/
theorem no_new_keys (get : Runs δ h (invoke target .ownKeys) final (.ok keys)) :
    Runs δ h (act queued (.refresh [])) final (.ok queued) := by
  simp only [act,Bind.bind,EnvironmentRecords.required_iff]
  exact ⟨target,rfl,[],rfl,get.bind_normal (checked_iff.mpr ⟨by simp,.done⟩)⟩

end Checks.EnumerationAudit
