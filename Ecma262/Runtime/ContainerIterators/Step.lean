module

public import Ecma262.Runtime.ContainerIterators.Generator

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open Collections ClosureIterators
open Enumeration (publish hasDone)
open StandardConstructors.Generic (pushed lift)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- The only pre-existing object modified by a successful keyed step
is the iterator. Fresh result and entry arrays have separate identities. -/
def Unchanged (h f : Heap) (g : ObjectId) : Prop :=
  ∀ z c, z ≠ g → h.objects z = some c → f.objects z = some c

def Representation (r : Realm) (f : Heap) (pairId : ObjectId) : Yield → Prop
  | .item _ => True
  | .array a b => f.objects pairId = some (pairCell r a b) ∧
      StandardConstructors.Array.Contents r.arrayProto 2 [a,b] (pairCell r a b)

theorem decidedFresh {h : Heap} {z id : ObjectId} {c : Cell}
    (empty : h.objects id = none) (live : h.objects z = some c) : z ≠ id := by
  rintro rfl;rw [live] at empty;contradiction

theorem published {h : Heap} {z id : ObjectId} {c : Cell}
    (empty : h.objects id = none) (live : h.objects z = some c) (r : Realm) (v : Value) (done : Bool) :
    (publish r h id v done).objects z = some c := by
  simp [publish,Heap.set,decidedFresh empty live,live]

namespace Mode
variable {q : Mode α} {h : Heap} {o g id fn pairId : ObjectId} {c : Cell}
    {xs : Entries α} {i j : Nat} {k : Value} {v : α}
    {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def Available (h : Heap) (id pairId : ObjectId) (y : Yield) :=
  h.objects id = none ∧ space h pairId y ∧ (∀ a b, y = .array a b → id ≠ pairId)

/-- The resumed body reads the current cell. A yielded pair is a new
Array in the origin realm, as is the not-done iterator result object.
The outer call returns with the supplied caller context restored. -/
theorem advance (method : Installed h fn owner q.successor) (active : q.Active r h o g i)
    (found : h.objects o = some c) (data : q.slot c = some xs)
    (hit : Collections.next xs (.active i) = (some (k,v),.active j))
    (free : Available h id pairId (q.item k v)) (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ q.Active r f o g j ∧
      f.objects id = some (hasDone r (value pairId (q.item k v)) false) ∧
      Representation r f pairId (q.item k v) ∧ Unchanged h f g ∧ f.contexts = h.contexts ∧
      ∀ z, z ≠ id → z ≠ pairId → h.objects z = none → f.objects z = none := by
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  obtain ⟨frame,saved,resume⟩ := active.saved
  let y := q.item k v
  let enter := pushed owner h fn
  let running := q.execute r enter g
  let start := running.beginGenerator g frame.context
  let made := deliver r start pairId y
  let w := value pairId y
  let sent := publish r made id w false
  let hold := sent.pauseGenerator g enter.contexts
    ⟨frame.context,afterYield (q.body r o) j⟩ (.yielding (.object id))
  let last := hold.set g (q.cell r .suspendedYield)
  have distinct := decidedFresh free.1 active.live
  have source : start.objects o = some c := (enter.get_other _ _ _ active.distinct).trans found
  have room : space start pairId y := by
    have available : space h pairId y := free.2.1
    cases eq : y with
    | item => trivial
    | array a b => rw [eq] at available; change h.objects pairId = none at available; exact (enter.get_other _ _ _ (decidedFresh available active.live).symm).trans available
  have fresh : made.objects id = none := by
    have separate : ∀ a b, y = .array a b → id ≠ pairId := free.2.2
    have initial : start.objects id = none := (enter.get_other _ _ _ distinct.symm).trans free.1
    unfold made
    cases eq : y with
    | item => exact initial
    | array a b => simp [deliver,pairHeap,Heap.set,separate a b eq,initial]
  have visible : hold.objects g = some (q.cell r .executing) :=
    published fresh (kept r y room (show start.objects g = _ from enter.get_set g _)) r w false
  have stack : sent.contexts = frame.context :: running.contexts := by
    unfold sent w made;cases y <;> rfl
  have suspension := suspend caller opts host policy r source data hit room fresh
  rw [← resume] at suspension
  refine ⟨{last with contexts := h.contexts},?_,?_,?_,?_,?_,rfl,?_⟩
  · refine lift (final := last) installed realm code yes ?_
    refine beginNext active args ?_
    refine .step (.generatorPause (frame := frame) saved suspension stack) ?_
    exact .step (.read visible) (.step .resolve (.step (.write visible) .done))
  · have lt := (position hit).2.1
    refine ⟨active.distinct,?_,⟨⟨frame.context,afterYield (q.body r o) j⟩,?_,rfl⟩⟩
    · rw [status,ite_eq_right (by omega : ¬j = 0)]
      exact hold.get_set _ _
    · simp [last,Heap.set,hold,Heap.pauseGenerator,Heap.storeFrame]
  · exact (hold.get_other _ _ _ distinct.symm).trans (Heap.get_set _ _ _)
  · change Representation r {last with contexts := h.contexts} pairId y
    have form : Representation r made pairId y := by
      unfold made
      cases eq : y with
      | item => trivial
      | array a b =>
        rw [eq] at room; change start.objects pairId = none at room
        exact ⟨Heap.get_set _ _ _,(pair (TemplateAudit.ecma caller opts host policy) room r a b).2⟩
    have survive (z : ObjectId) (d : Cell) (sep : z ≠ g) (live : made.objects z = some d) :
        last.objects z = some d := (hold.get_other _ _ _ sep).trans (published fresh live r w false)
    have sep : ∀ a b, y = .array a b → pairId ≠ g := by
      intro a b eq
      have test : space h pairId y := free.2.1
      rw [eq] at test
      exact (decidedFresh test active.live).symm
    generalize y = t at form sep ⊢
    cases t with
    | item => trivial
    | array a b => exact ⟨survive _ _ (sep a b rfl) form.1,form.2⟩
  · intro z d sep live
    have present : start.objects z = some d := (enter.get_other _ _ _ sep).trans live
    exact (hold.get_other _ _ _ sep).trans (published fresh (kept r y room present) r w false)

  · intro z nr np empty
    have other := (decidedFresh empty active.live).symm
    have seen : start.objects z = none := (enter.get_other _ _ _ other).trans empty
    have freePair : made.objects z = none := by
      unfold made;cases y <;> simp [deliver,pairHeap,Heap.set,np,seen]
    change last.objects z = none
    rw [show last.objects z = hold.objects z from hold.get_other _ _ _ other]
    change sent.objects z = none
    simp [sent,publish,Heap.set,nr,freePair]

/-- The first exhausted step releases the frame and marks the generator
completed. Unlike a yield, the terminal result uses the next method's realm. -/
theorem finish (method : Installed h fn owner q.successor) (active : q.Active r h o g i)
    (found : h.objects o = some c) (data : q.slot c = some xs)
    (stop : Collections.next xs (.active i) = (none,.finished))
    (free : h.objects id = none) (args : List Value) :
    let f := publish owner (q.closed r h g) id .undefined true
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ q.Finished r f g ∧
      f.objects id = some (hasDone owner .undefined true) ∧ Unchanged h f g := by
  intro f
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  obtain ⟨frame,saved,resume⟩ := active.saved
  let enter := pushed owner h fn
  let running := q.execute r enter g
  let start := running.beginGenerator g frame.context
  let restored := running.storeFrame g none
  have source : start.objects o = some c := (enter.get_other _ _ _ active.distinct).trans found
  have closedLive : (q.closed r h g).objects g = some (q.cell r .completed) := Heap.get_set _ g _
  have survive (z : ObjectId) (sep : z ≠ g) : (q.closed r h g).objects z = h.objects z :=
    (restored.get_other _ _ _ sep).trans (enter.get_other _ _ _ sep)
  have fresh : (q.closed r h g).objects id = none :=
    (survive _ (decidedFresh free active.live).symm).trans free
  refine ⟨?_,⟨published fresh closedLive owner .undefined true,?_⟩,Heap.get_set _ _ _,?_⟩
  · have done := complete (δ := ecmaDispatch caller opts host policy) r source data stop
    rw [← resume] at done
    have visible : restored.objects g = some (q.cell r .executing) := enter.get_set _ _
    refine lift (final := publish owner (q.closed r enter g) id .undefined true) installed realm code yes ?_
    refine beginNext active args ?_
    refine .step (.generatorFinish (frame := frame) saved done) ?_
    refine .step (.read visible) (.step .resolve (.step (.write visible) ?_))
    exact Runs.bind_normal (k := fun z => .done (Value.object z)) (result caller opts host policy (h := q.closed r enter g)
      fresh owner .undefined true) .done
  · change (restored.generators g) = none
    simp [restored,Heap.storeFrame]
  · intro z d sep live
    exact published fresh ((survive _ sep).trans live) owner .undefined true

/-- No source object or saved frame is consulted on later calls, even
if the original collection has been cleared and repopulated. -/
theorem again (method : Installed h fn owner q.successor) (ended : q.Finished r h g)
    (free : h.objects id = none) (args : List Value) :
    let f := publish owner h id .undefined true
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
        f (.ok (.object id)) ∧ q.Finished r f g ∧
      f.objects id = some (hasDone owner .undefined true) := by
  intro f
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  let enter := pushed owner h fn
  refine ⟨?_,⟨published free ended.live owner .undefined true,ended.released⟩,Heap.get_set _ _ _⟩
  refine lift (final := publish owner enter id .undefined true) installed realm code yes ?_
  have eq : builtinCall owner fn q.successor (.object g) args opts =
      ClosureIterators.next owner q.tag (.object g) := by cases q <;> rfl
  rw [eq]
  have live : enter.objects g = some (q.cell r .completed) := ended.live
  refine .step (.read live) ?_
  simp only [Program.bind,cell,bne_self_eq_false,Bool.false_or]
  exact Runs.bind_normal (k := fun z => .done (Value.object z)) (result caller opts host policy (h := enter) free owner .undefined true) .done

end Mode
end Ecma262.Runtime.ContainerIterators
