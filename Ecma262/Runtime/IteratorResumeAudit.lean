module

public import Ecma262.Runtime.IteratorResumeAudit.Reentry

@[expose] public section

namespace Ecma262.Runtime.IteratorResumeAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {r initial : Realm} {h m f : Heap} {δ : Dispatch} {obj fn id : ObjectId}
  {c : Cell} {sl : HelperSlots} {state : HelperState} {status : HelperStatus}
  {closing : Bool} {recv v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy
open Enumeration (ResultMethods publish)
open PromiseAudit (Code)
variable {next : HelperState} {it : IteratorRecord} {owner : Realm} {bound : ObjectId}

def paused (h : Heap) (obj : ObjectId) (c : Cell) (sl : HelperSlots)
    (id : ObjectId) (v : Value) (next : HelperState) :=
  let work := running h obj c sl
  let saved := publish sl.realm work id v false
  exit h saved obj (record c sl .executing) sl (.suspendedYield next)

/-- When an iterator step leaves the heap unchanged, resumption
allocates exactly the saved-realm result and updates the helper, keeping
the caller's stack and every unrelated object. -/
theorem pause (basic : ResultMethods δ) (live : h.objects obj = some c)
    (present : c.helper = some sl)
    (ready : sl.status = .suspendedStart state ∨ sl.status = .suspendedYield state)
    (free : h.objects id = none)
    (step : let work := running h obj c sl
            advance δ sl.realm state work work (.ok (some (v,next)))) :
    let f := paused h obj c sl id v next
    Runs δ h (iteratorHelper r (.object obj) false) f (.ok (.object id)) ∧
    f.objects obj = some (record c sl (.suspendedYield next)) ∧
    f.objects id = some (Enumeration.hasDone sl.realm v false) ∧
    f.contexts = h.contexts ∧
    ∀ o, o ≠ obj → o ≠ id → f.objects o = h.objects o := by
  intro f
  have ne : id ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have fresh : (running h obj c sl).objects id = none := (Heap.get_other _ _ _ _ ne).trans free
  have current : (publish sl.realm (running h obj c sl) id v false).objects obj =
      some (record c sl .executing) := by
    simp only [publish,Heap.get_other _ _ _ _ ne.symm]
    exact Heap.get_set ..
  refine ⟨(next_iff basic live present ready).mpr (.suspended step fresh current),
    Heap.get_set ..,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),rfl,?_⟩
  intro o notObj notId
  simp only [f,paused,exit,set,publish,running,entered,Heap.get_other _ _ _ _ notObj,
    Heap.get_other _ _ _ _ notId]

theorem Callback.paused (cb : Callback owner h it obj fn bound closing)
    (free : h.objects id = none)
    (keep : ∀ o, o ≠ obj → o ≠ id → m.objects o = h.objects o) :
    Callback owner m it obj fn bound closing := by
  obtain ⟨src,⟨_,found,data⟩,⟨_,live,typ⟩,a,b,d⟩ := cb
  have off {o : ObjectId} {cell : Cell} (seen : h.objects o = some cell) : o ≠ id := by
    rintro rfl
    rw [seen] at free
    contradiction
  exact ⟨(keep _ a (off src)).trans src,⟨_,(keep _ b (off found)).trans found,data⟩,
    ⟨_,(keep _ d (off live)).trans live,typ⟩,a,b,d⟩


/-- A helper is represented by its own branded slots. Passing it to
a generic Generator prototype method, which requires the empty brand,
fails before invocation. Conversely a plain generator does not pass
either helper method's check. -/
theorem separate_brands (live : h.objects obj = some c) (plain : c.generatorSlots = none)
    (helperSlot : c.helper = some sl)
    (other : m.objects id = some d) (ordinary : d.helper = none) :
    (Runs δ h (generatorValidate (.object obj) none) f gen ↔
      f = h ∧ gen = .error (.fault .typeError)) ∧
    (Runs dispatch m (iteratorHelper r (.object id) closing) f out ↔
      f = m ∧ out = .error (.fault .typeError)) ∧
    c.hasInternalSlot .GeneratorBrand = true ∧ c.hasInternalSlot .UnderlyingIterators = true := by
  refine ⟨?_,?_,by simp [Cell.hasInternalSlot,Cell.typedSlot,helperSlot],
    by simp [Cell.hasInternalSlot,Cell.typedSlot,helperSlot]⟩
  · simp only [generatorValidate,Bind.bind,CollectionKeys.Methods.read_at live,plain]
    exact EnvironmentRecords.finish_iff
  · simp only [iteratorHelper,requireObject,Bind.bind,Program.done,Program.bind,
      CollectionKeys.Methods.read_at other,ordinary]
    exact EnvironmentRecords.finish_iff

/-- Starting a helper only saves its state. Whenever it is first
resumed, the closure frame carries the original caller's ScriptOrModule,
but sits above the current invocation stack. -/
theorem activation {ctx : ExecutionContext} {rest : ContextStack}
    (top : h.contexts = ctx :: rest) (realm : ctx.realm = r)
    (made : Runs δ h (createIteratorHelper r state) f (.ok (.object obj)))
    (stack : ContextStack) :
    ∃ c sl, f.objects obj = some c ∧ c.helper = some sl ∧
      sl.status = .suspendedStart state ∧ f.contexts = h.contexts ∧
      let w := running {f with contexts := stack} obj c sl
      w.contexts = {realm := ctx.realm, generator := some obj, origin := ctx.origin} :: stack ∧
      Runs δ w (Program.issue .generatorKind) w (.ok (some false)) := by
  obtain ⟨id,_,rfl,eq⟩ := IteratorConstructors.helper_iff.mp made
  cases eq
  let c := IteratorConstructors.helper r h state
  let sl : HelperSlots := ⟨r,h.contexts.head?.bind (·.origin),.suspendedStart state⟩
  let now := {(h.set obj c) with contexts := stack}
  let w := running now obj c sl
  have kind : w.generatorKind = some false :=
    (running_sync (h := now) (obj := obj) (sl := sl) (c := c) rfl rfl).1
  refine ⟨c,sl,Heap.get_set ..,rfl,rfl,rfl,?_,?_⟩
  · simp only [running,entered,helperContext,sl,set,Heap.set,top,List.head?_cons,
      Option.bind_some,realm]
  · change Runs δ w _ w _
    rw [←kind]
    exact .step .generatorKind .done


end Ecma262.Runtime.IteratorResumeAudit
