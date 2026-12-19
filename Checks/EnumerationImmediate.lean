import Checks.EnumerationAudit
import Ecma262.Runtime.EnumerationAudit.Immediate

namespace Checks.EnumerationAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Enumeration
open Ecma262.Runtime.Enumeration.Immediate

def reordered : Cell := {iterator with forInIterator := some {state with remaining := [y,x]}}
def awaitingX : ForInIterator := {state with remaining := [x],visited := [z,y]}
def waitingCell : Cell := {iterator with forInIterator := some awaitingX}
def poppedY : Cell := {iterator with forInIterator := some {state with remaining := [x]}}
def seenY : Heap := ((released.set id reordered).set id poppedY).set id waitingCell
def gaveY (r : Realm) := publish r seenY ⟨3⟩ (.string y) false
def acceptedX : Frontier :=
  {current := some target,visited := [x,y,z],unprocessed := some [],delivered := [x]}
def gaveX (r : Realm) := deliver r (gaveY r) id waitingCell acceptedX (some x) ⟨4⟩
def saved : Cell := {waitingCell with forInIterator := some (parked acceptedX)}
def over : Frontier := {acceptedX with current := none,unprocessed := none}
def endHeap (r : Realm) := deliver r (gaveX r) id saved over none ⟨5⟩

theorem reversed_y (r : Realm) :
    Runs (runtimeDispatch r) released (dispatch r (.object id)) (gaveY r) (.ok (.object ⟨3⟩)) := by
  let shuffled := released.set id reordered
  let popped := shuffled.set id poppedY
  have start : released.objects id = some iterator := rfl
  have sorted : shuffled.objects id = some reordered := rfl
  have live : popped.objects target = some current := rfl
  have here : popped.objects id = some poppedY := rfl
  have result : Runs (runtimeDispatch r) seenY (createIterResultObject r (.string y) false)
      (gaveY r) (.ok ⟨3⟩) :=
    (create_iff (runtime_results r {} none {})).mpr ⟨⟨3⟩,rfl,rfl,rfl⟩
  apply (dispatch_iff _ _ _ _ _ _ _ (trigger r).2).mpr
  refine ⟨some reversed,.loop (.more (h' := shuffled) (next := false) ?_ (.stop ?_)) .done⟩
  · exact .step (.read start) (.step .resolve (.step (.read start) (.step (.write start) .done)))
  refine .step (.read sorted) (.step .resolve (.step (.read sorted) (.step (.write sorted) ?_)))
  refine .step (.invoke live (body := .done (some prop)) rfl .done) ?_
  exact .step (.read here) (.step (.write here) (result.bind_normal .done))

theorem buffered_x (r : Realm) :
    Runs (runtimeDispatch r) (gaveY r) (dispatch r (.object id)) (gaveX r) (.ok (.object ⟨4⟩)) := by
  have live : (gaveY r).objects target = some current := rfl
  have get : Runs (runtimeDispatch r) (gaveY r) (invoke target (.own (.str x))) (gaveY r)
      (.ok (some prop)) := .step (.invoke live rfl .done) .done
  have answer : Answer (runtimeDispatch r) (gaveY r) (resumeFrontier awaitingX) (gaveY r)
      acceptedX (some x) :=
    .more (.descriptor (left := []) (right := []) rfl rfl (by decide) get)
      (.emit (left := []) (right := []) rfl)
  have start : Active (gaveY r) id (resumeFrontier awaitingX) :=
    ⟨(by with_unfolding_all rfl),waitingCell,awaitingX,rfl,rfl,rfl⟩
  have reply : SpecReply r (runtimeDispatch r) id (gaveY r) (resumeFrontier awaitingX)
      (gaveX r) acceptedX (some x) ⟨4⟩ := ⟨_,waitingCell,answer,rfl,rfl,rfl⟩
  exact ((planned_iff (runtime_results r {} none {}) start).mpr reply).dispatch start

theorem buffered_end (r : Realm) :
    Runs (runtimeDispatch r) (gaveX r) (dispatch r (.object id)) (endHeap r) (.ok (.object ⟨5⟩)) := by
  have live : (gaveX r).objects target = some current := rfl
  have proto : Runs (runtimeDispatch r) (gaveX r) (invoke target .getProto) (gaveX r)
      (.ok none) := .step (.invoke live rfl .done) .done
  have stored : (gaveX r).objects id = some saved := rfl
  exact ((parked_reply_iff (runtime_results r {} none {}) stored
    (f := acceptedX) (g := over) (result := none) rfl (by with_unfolding_all rfl)).mpr
    ⟨_,_,.more (.parent rfl rfl proto) (.done rfl rfl rfl),stored,rfl,rfl⟩).1

/-- The first call uses a reverse permutation. The second switches to a
buffered plan. No special policy restriction is present in Calls. -/
theorem mixed (r : Realm) :
    Calls r (runtimeDispatch r) id (fun _ => .done ()) released [y,x] (endHeap r) := by
  have access : PlainMethods (runtimeDispatch r) := runtime_plain r {} none {}
  have before : released.objects id = some iterator := rfl
  have afterY : (gaveY r).objects id = some waitingCell := rfl
  have afterX : (gaveX r).objects id = some saved := rfl
  have a : Supported (runtimeDispatch r) id released :=
    supported_ordinary access before (state := state) rfl
      (.link (c := current) rfl ⟨rfl,rfl⟩ .root)
  have b : Supported (runtimeDispatch r) id (gaveY r) :=
    supported_ordinary access afterY (state := awaitingX) rfl
      (.link (c := current) rfl ⟨rfl,rfl⟩ .root)
  have c : Supported (runtimeDispatch r) id (gaveX r) :=
    supported_parked afterX (f := acceptedX) rfl
  exact .yield a (reversed_y r) rfl .done (fun _ _ found slot => ⟨_,found,slot⟩)
    (.yield b (buffered_x r) rfl .done (fun _ _ found slot => ⟨_,found,slot⟩)
      (.done c (buffered_end r) rfl))

/-- The private buffered slot records only the final x. The logical
delivery history still contains y and the earlier z. -/
theorem mixed_history (r : Realm) :
    ∃ g : Frontier, g.delivered = [x,y,z] ∧ g.Safe ∧ g.current = none ∧ g.ready = [] := by
  let logical := {(resumeFrontier state) with delivered := [z]}
  have tracks : Tracks logical state := ⟨rfl,rfl,rfl,rfl,⟨_,rfl,List.Perm.refl _⟩⟩
  have safe : logical.Safe := by
    change [z].Nodup ∧ ∀ k ∈ [z], k ∈ [z]
    simp
  have live : released.objects id = some iterator := rfl
  obtain ⟨g,history,ok,atEnd,_,empty,_⟩ :=
    (mixed r).history (runtime_results r {} none {}) live rfl (.immediate tracks) safe
  exact ⟨g,history,ok,atEnd,empty⟩

end Checks.EnumerationAudit
