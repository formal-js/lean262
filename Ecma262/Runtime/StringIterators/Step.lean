module

public import Ecma262.Runtime.StringIterators.Generator

@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ClosureIterators ContainerIterators
open Enumeration (publish hasDone)
open StandardConstructors.Generic (pushed lift)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- No effects on the rest of the object table, even for unallocated
objects. This allows all result objects to coexist in the final heap. -/
structure Effect (h f : Heap) (g id : ObjectId) : Prop where
  stack : f.contexts = h.contexts
  other : ∀ z, z ≠ g → z ≠ id → f.objects z = h.objects z

variable {h f : Heap} {g fn id : ObjectId} {s a : JSString} {i j : Nat}
  {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem advance (method : Installed h fn owner .stringNext) (active : Active r s h g i)
    (hit : stringStep s i = some (a.val,j)) (pos : i < j) (free : h.objects id = none)
    (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ Active r s f g j ∧
      f.objects id = some (hasDone r (.string a) false) ∧ Effect h f g id := by
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  obtain ⟨fr,saved,resume⟩ := active.saved
  let enter := pushed owner h fn
  let executing := running r enter g
  let start := executing.beginGenerator g fr.context
  let sent := publish r start id (.string a) false
  let hold := sent.pauseGenerator g enter.contexts
    ⟨fr.context,afterYield (ClosureIterators.stringBody r s) j⟩ (.yielding (.object id))
  let last := hold.set g (cell r .suspendedYield)
  have sep := decidedFresh free active.live
  have fresh : start.objects id = none := (enter.get_other _ _ _ sep.symm).trans free
  have visible : hold.objects g = some (cell r .executing) :=
    published fresh (show start.objects g = _ from enter.get_set g _) _ _ _
  have stack : sent.contexts = fr.context :: executing.contexts := rfl
  have suspension := suspend caller opts host policy r hit fresh
  rw [← resume] at suspension
  refine ⟨{last with contexts := h.contexts},?_,?_,?_,rfl,?_⟩
  · refine lift (final := last) installed realm code yes ?_
    refine beginNext active args ?_
    refine .step (.generatorPause (frame := fr) saved suspension stack) ?_
    exact .step (.read visible) (.step .resolve (.step (.write visible) .done))
  · refine ⟨?_,⟨⟨fr.context,afterYield (ClosureIterators.stringBody r s) j⟩,?_,rfl⟩⟩
    · rw [Mode.status,ite_eq_right (by omega : ¬j = 0)]
      exact hold.get_set _ _
    · simp [last,Heap.set,hold,Heap.pauseGenerator,Heap.storeFrame]
  · exact (hold.get_other _ _ _ sep.symm).trans (Heap.get_set _ _ _)
  · intro z other diff
    change last.objects z = h.objects z
    simp [last,hold,sent,publish,Heap.set,Heap.pauseGenerator,Heap.storeFrame,diff,other,
      start,Heap.beginGenerator,executing,running,enter,pushed]

theorem finish (method : Installed h fn owner .stringNext) (active : Active r s h g i)
    (stop : s.val.length ≤ i) (free : h.objects id = none) (args : List Value) :
    let f := publish owner (closed r h g) id .undefined true
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ Finished r f g ∧
      f.objects id = some (hasDone owner .undefined true) ∧ Effect h f g id := by
  intro f
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  obtain ⟨fr,saved,resume⟩ := active.saved
  let enter := pushed owner h fn
  let executing := running r enter g
  let start := executing.beginGenerator g fr.context
  let restored := executing.storeFrame g none
  have closedLive : (closed r h g).objects g = some (cell r .completed) := Heap.get_set _ g _
  have survive (z : ObjectId) (sep : z ≠ g) : (closed r h g).objects z = h.objects z :=
    (restored.get_other _ _ _ sep).trans (enter.get_other _ _ _ sep)
  have fresh : (closed r h g).objects id = none :=
    (survive _ (decidedFresh free active.live).symm).trans free
  refine ⟨?_,⟨published fresh closedLive owner .undefined true,?_⟩,Heap.get_set _ _ _,rfl,?_⟩
  · have done : Runs (ecmaDispatch caller opts host policy) start
        (Program.repeatFrom i (ClosureIterators.stringBody r s)) start (.ok (Completion.normal none)) := by
      refine .loop (.stop ?_) .done
      unfold ClosureIterators.stringBody
      rw [stringStep_end s i stop]
      exact .done
    rw [← resume] at done
    have visible : restored.objects g = some (cell r .executing) := enter.get_set _ _
    refine lift (final := publish owner (closed r enter g) id .undefined true) installed realm code yes ?_
    refine beginNext active args ?_
    refine .step (.generatorFinish (frame := fr) saved done) ?_
    refine .step (.read visible) (.step .resolve (.step (.write visible) ?_))
    exact Runs.bind_normal (k := fun z => .done (Value.object z))
      (result caller opts host policy (h := closed r enter g) fresh owner .undefined true) .done
  · change restored.generators g = none
    simp [restored,Heap.storeFrame]
  · intro z sep diff
    simp [f,publish,Heap.set,diff,survive z sep]

theorem again (method : Installed h fn owner .stringNext) (ended : Finished r h g)
    (free : h.objects id = none) (args : List Value) :
    let f := publish owner h id .undefined true
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ Finished r f g ∧
      f.objects id = some (hasDone owner .undefined true) := by
  intro f
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  let enter := pushed owner h fn
  refine ⟨?_,⟨published free ended.live owner .undefined true,ended.released⟩,Heap.get_set _ _ _⟩
  refine lift (final := publish owner enter id .undefined true) installed realm code yes ?_
  have live : enter.objects g = some (cell r .completed) := ended.live
  refine .step (.read live) ?_
  simp only [Program.bind,cell,bne_self_eq_false,Bool.false_or]
  exact Runs.bind_normal (k := fun z => .done (Value.object z))
    (result caller opts host policy (h := enter) free owner .undefined true) .done

end Ecma262.Runtime.StringIterators
