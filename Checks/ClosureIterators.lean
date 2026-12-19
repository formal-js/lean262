import Ecma262.Runtime.ClosureIterators

namespace Checks.ClosureIterators
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ClosureIterators
open Ecma262.Collections

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable (r : Realm) {δ : Dispatch} {h : Heap} {g o result : ObjectId} {c : Cell}

def iterator (r : Realm) (kind : Runtime.ClosureIterators.Kind) (state : GeneratorState) : Cell :=
  {base := Ordinary.create (some (prototype r kind)),
   generatorSlots := some {asynchronous := false,brand := some (brand kind),state}}

theorem wrong_brand (origin : Realm) (actual requested : Runtime.ClosureIterators.Kind) (state : GeneratorState)
    (different : actual ≠ requested) (live : h.objects g = some (iterator origin actual state)) :
    Runs δ h (ClosureIterators.next r requested (.object g)) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp [Program.bind,iterator,brand_eq,different]
  exact .done

theorem no_generator_next (origin : Realm) (kind : Runtime.ClosureIterators.Kind) (state : GeneratorState)
    (live : h.objects g = some (iterator origin kind state)) (v : Value) :
    Runs δ h (generatorResume r (.object g) v) h (.error (.fault .typeError)) :=
  .step (.read live) .done

theorem rejects_reentry (origin : Realm) (kind : Runtime.ClosureIterators.Kind)
    (live : h.objects g = some (iterator origin kind .executing)) :
    Runs δ h (ClosureIterators.next r kind (.object g)) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp [Program.bind,iterator]
  exact .done

theorem no_map_slot (kind : IterKind) (live : h.objects o = some c) (absent : c.mapData = none) :
    Runs δ h (createMapIterator r (.object o) kind) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,absent]
  exact .done

theorem no_set_slot (pairs : Bool) (live : h.objects o = some c) (absent : c.setData = none) :
    Runs δ h (createSetIterator r (.object o) pairs) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,absent]
  exact .done

theorem rejects_null : Runs δ h (ClosureIterators.stringIter r .null) h
    (.error (.fault .typeError)) := .done

def initialContext (ctx : ExecutionContext) (g : ObjectId) : ExecutionContext :=
  {realm := ctx.realm,origin := ctx.origin,generator := some g}

/-- Creation installs the actual map closure in a fresh generator frame.
No element is read until the first resumption. -/
theorem map_created (kind : IterKind) (live : h.objects o = some c) (slot : c.mapData = some xs)
    (ctx : ExecutionContext) (stack : h.contexts.head? = some ctx)
    (fresh : h.objects g = none) (unsaved : h.generators g = none) :
    Runs δ h (createMapIterator r (.object o) kind)
      ((h.set g (iterator r .map .suspendedStart)).storeFrame g
        (some ⟨initialContext ctx g,fun _ => Program.repeatFrom 0 (mapBody r o kind)⟩))
      (.ok (.object g)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slot]
  refine .step (.alloc fresh) (.step .contexts ?_)
  simp only [Program.bind,Heap.set,stack]
  exact .step .resolve (.step .contexts (.step .replaceContexts (.step .contexts
    (.step .replaceContexts (.saveGenerator unsaved (.step .replaceContexts .done))))))

def emptyResult (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

def withValue (r : Realm) (v : Value) : Cell :=
  {base := (emptyResult r).base.put (key "value") ⟨.data v true,true,true⟩}

def withDone (r : Realm) (v : Value) (done : Bool) : Cell :=
  {base := (withValue r v).base.put (key "done") ⟨.data (.boolean done) true,true,true⟩}

def resultHeap (r : Realm) (h : Heap) (id : ObjectId) (v : Value) (done : Bool) :=
  ((h.set id (emptyResult r)).set id (withValue r v)).set id (withDone r v done)

theorem emit_yields (j : Nat) (v : Value) (fresh : h.objects result = none) :
    Suspends basic h (emit r j v) (resultHeap r h result v false)
      (.yielding (.object result)) (continueAt j) := by
  have one := h.get_set result (emptyResult r)
  have two := (h.set result (emptyResult r)).get_set result (withValue r v)
  exact .step (.alloc fresh)
    (.step (.invoke one rfl (.step (.write one) .done))
      (.step (.invoke two rfl (.step (.write two) .done)) .yielded))

theorem completed_next (origin : Realm) (kind : Runtime.ClosureIterators.Kind)
    (live : h.objects g = some (iterator origin kind .completed))
    (fresh : h.objects result = none) :
    Runs basic h (ClosureIterators.next r kind (.object g))
      (resultHeap r h result .undefined true) (.ok (.object result)) := by
  have one := h.get_set result (emptyResult r)
  have two := (h.set result (emptyResult r)).get_set result (withValue r .undefined)
  refine .step (.read live) ?_
  simp only [Program.bind,iterator,bne_self_eq_false,Bool.false_or]
  exact .step (.alloc fresh)
    (.step (.invoke one rfl (.step (.write one) .done))
      (.step (.invoke two rfl (.step (.write two) .done)) .done))


/-- Key 1 has been deleted while the map iterator was suspended. A
new entry appended at index 2 must be read from the updated cell. -/
theorem map_skips_deleted (v : Value) (live : h.objects o = some c)
    (slot : c.mapData = some [some (.null,.undefined),none,some (.undefined,v)])
    (fresh : h.objects result = none) :
    Suspends basic h (afterYield (mapBody r o .value) 1 (.ok .undefined))
      (resultHeap r h result v false) (.yielding (.object result))
      (afterYield (mapBody r o .value) 3) := by
  rw [yield_continues]
  refine .inLoop (resume := continueAt 3) (.step (.read live) ?_)
  simp only [Program.bind,slot]
  exact emit_yields r 3 v fresh

theorem map_sees_updated_value (v : Value) (live : h.objects o = some c)
    (slot : c.mapData = some [some (.null,.undefined),some (.undefined,v)])
    (fresh : h.objects result = none) :
    Suspends basic h (afterYield (mapBody r o .value) 1 (.ok .undefined))
      (resultHeap r h result v false) (.yielding (.object result))
      (afterYield (mapBody r o .value) 2) := by
  rw [yield_continues]
  refine .inLoop (resume := continueAt 2) (.step (.read live) ?_)
  simp only [Program.bind,slot]
  exact emit_yields r 2 v fresh

theorem set_reinserted (live : h.objects o = some c)
    (slot : c.setData = some (setAdd (clear [some (.null,()),some (.undefined,())]) .null))
    (fresh : h.objects result = none) :
    Suspends basic h (afterYield (setBody r o false) 1 (.ok .undefined))
      (resultHeap r h result .null false) (.yielding (.object result))
      (afterYield (setBody r o false) 3) := by
  rw [yield_continues]
  refine .inLoop (resume := continueAt 3) (.step (.read live) ?_)
  simp only [Program.bind,slot]
  exact emit_yields r 3 .null fresh

theorem set_exhausted (live : h.objects o = some c)
    (slot : c.setData = some [none,none]) :
    Runs δ h (afterYield (setBody r o true) 1 (.ok .undefined)) h (.ok (.normal none)) := by
  rw [yield_continues]
  refine .loop (.stop (.step (.read live) ?_)) .done
  simp only [Program.bind,slot]
  exact .done

theorem map_pair (k v : Value) : mapResult r .pair k v =
    Program.bind (createArrayFromList r [k,v]) (fun o => .done (.object o)) := by rfl

theorem set_pair (k : Value) : setResult r true k () =
    Program.bind (createArrayFromList r [k,k]) (fun o => .done (.object o)) := by rfl

def mixed : JSString := ⟨[0xD801,0xDC01,0xD801],by decide⟩

theorem string_pair (fresh : h.objects result = none) :
    Suspends basic h (Program.repeatFrom 0 (ClosureIterators.stringBody r mixed))
      (resultHeap r h result (.string ⟨[0xD801,0xDC01],by decide⟩) false)
      (.yielding (.object result)) (afterYield (ClosureIterators.stringBody r mixed) 2) := by
  refine .inLoop (resume := continueAt 2) ?_
  simp only [ClosureIterators.stringBody,mixed,stringStep_pair]
  refine .step (.string (by decide)) ?_
  simp only [Program.bind]
  exact emit_yields r 2 (.string ⟨[0xD801,0xDC01],by decide⟩) fresh

theorem string_lone (fresh : h.objects result = none) :
    Suspends basic h (afterYield (ClosureIterators.stringBody r mixed) 2 (.ok .undefined))
      (resultHeap r h result (.string ⟨[0xD801],by decide⟩) false)
      (.yielding (.object result)) (afterYield (ClosureIterators.stringBody r mixed) 3) := by
  rw [yield_continues]
  refine .inLoop (resume := continueAt 3) ?_
  simp only [ClosureIterators.stringBody,mixed,stringStep_lone]
  refine .step (.string (by decide)) ?_
  simp only [Program.bind]
  exact emit_yields r 3 (.string ⟨[0xD801],by decide⟩) fresh


/-- A full branded resumption, including the two generator state writes,
a changed collection, the origin realm's iterator-result prototype,
and restoration of the caller's stack. -/
theorem next_after_deletion (origin : Realm) (ctx : ExecutionContext) (v : Value)
    (found : h.objects g = some (iterator origin .map .suspendedYield))
    (live : h.objects o = some c) (sep : o ≠ g)
    (slot : c.mapData = some [some (.null,.undefined),none,some (.undefined,v)])
    (saved : h.generators g = some ⟨ctx,afterYield (mapBody origin o .value) 1⟩)
    (fresh : h.objects result = none) :
    let executing := h.set g (iterator origin .map .executing)
    let entered := executing.beginGenerator g ctx
    let delivered := resultHeap origin entered result v false
    let paused := delivered.pauseGenerator g h.contexts
      ⟨ctx,afterYield (mapBody origin o .value) 3⟩ (.yielding (.object result))
    Runs basic h (ClosureIterators.next r .map (.object g))
      (paused.set g (iterator origin .map .suspendedYield)) (.ok (.object result)) := by
  intro executing entered delivered paused
  have distinct : result ≠ g := by
    intro eq
    subst result
    rw [found] at fresh
    contradiction
  have mapLive : entered.objects o = some c := (h.get_other g o _ sep).trans live
  have fresh' : entered.objects result = none := (h.get_other g result _ distinct).trans fresh
  have visible : paused.objects g = some (iterator origin .map .executing) := by
    simp [paused,delivered,resultHeap,Heap.pauseGenerator,Heap.storeFrame,
      Heap.set,entered,Heap.beginGenerator,executing,Ne.symm distinct]
  refine .step (.read found) (.step (.read found) (.step .resolve (.step (.write found) ?_)))
  refine .step (.generatorPause saved (map_skips_deleted origin _ mapLive slot fresh') rfl) ?_
  exact .step (.read visible) (.step .resolve (.step (.write visible) .done))


/-- The first done result already belongs to the resumer's realm. The
saved generator frame is removed before allocating that result. -/
theorem first_done (origin : Realm) (ctx : ExecutionContext)
    (found : h.objects g = some (iterator origin .set .suspendedYield))
    (live : h.objects o = some c) (sep : o ≠ g)
    (slot : c.setData = some [none,none])
    (saved : h.generators g = some ⟨ctx,afterYield (setBody origin o true) 1⟩)
    (fresh : h.objects result = none) :
    let executing := h.set g (iterator origin .set .executing)
    let restored := executing.storeFrame g none
    let finished := restored.set g (iterator origin .set .completed)
    Runs basic h (ClosureIterators.next r .set (.object g))
      (resultHeap r finished result .undefined true) (.ok (.object result)) := by
  intro executing restored finished
  have distinct : result ≠ g := by
    intro eq
    subst result
    rw [found] at fresh
    contradiction
  have setLive : (executing.beginGenerator g ctx).objects o = some c :=
    (h.get_other g o _ sep).trans live
  have visible : restored.objects g = some (iterator origin .set .executing) :=
    h.get_set _ _
  have fresh' : finished.objects result = none :=
    (restored.get_other g result _ distinct).trans ((h.get_other g result _ distinct).trans fresh)
  have one := finished.get_set result (emptyResult r)
  have two := (finished.set result (emptyResult r)).get_set result (withValue r .undefined)
  refine .step (.read found) (.step (.read found) (.step .resolve (.step (.write found) ?_)))
  refine .step (.generatorFinish saved (set_exhausted origin setLive slot)) ?_
  refine .step (.read visible) (.step .resolve (.step (.write visible) ?_))
  exact .step (.alloc fresh')
    (.step (.invoke one rfl (.step (.write one) .done))
      (.step (.invoke two rfl (.step (.write two) .done)) .done))

end Checks.ClosureIterators
