module

public import Ecma262.CollectionCost.Sweep
public import Ecma262.Runtime.WeakRefs
public import Ecma262.Runtime.Errors

@[expose] public section

namespace Ecma262.Runtime

def addToKeptObjects (v : Value) : Program Unit := .issue (.keepAlive v)
def clearKeptObjects : Program Unit := .issue .clearKept

/-- Choose a cleared cell from the live registry on each iteration. Removal
precedes the callback, which may unregister other cells or register new ones.
The implementation may end cleanup even if cleared cells remain. -/
def cleanupFinalizationRegistry (obj : ObjectId) : Program Unit := do
  let registry ← read obj
  let callback := (← required registry.finalization).callback
  Program.repeatFrom () fun _ => do
    let c ← read obj
    let slots ← required c.finalization
    let some i ← Program.issue (.chooseCleared slots.cells) | return .inr ()
    let cell ← required slots.cells[i]?
    let updated := {slots with cells := slots.cells.eraseIdx i}
    write obj {c with finalization := some updated}
    let _ ← hostCallJobCallback (registry.realm.any Realm.browser) callback .undefined [cell.held]
    return .inl ()

/-- The registry's saved JobCallback is invoked, with the host error report retained in
the heap. The job itself always returns normally after reporting. -/
def finalizationJob (obj : ObjectId) : Program Unit := do
  let r ← required (← read obj).realm
  if let .error e ← (cleanupFinalizationRegistry obj).capture then
    Program.issue (.cleanupError (← thrownValue r e))

namespace WeakProcessing

abbrev World := Nat → Heap

def identities (xs : Targets) : Prop :=
  ∀ v ∈ xs, v.kind = .object ∨ v.kind = .symbol

/-- Observations of a hypothetical execution. The validity relation on
futures is a parameter, since it depends on the whole program, host, and
other agents. The trace can have infinitely many observations. -/
structure Future where
  deref : Nat → Option (Value × Value)
  observes : Nat → Value → Prop

def Future.oblivious (f : Future) (xs : Targets) :=
  ∀ i target result, f.deref i = some (target,result) → target ∈ xs → result = .undefined

abbrev ValidFuture := World → Targets → Future → Prop

def live (valid : ValidFuture) (w : World) (xs : Targets) : Prop :=
  (∃ a v, v ∈ xs ∧ v ∈ (w a).keptAlive) ∨
  ∃ f, valid w xs f ∧ f.oblivious xs ∧ ∃ i v, v ∈ xs ∧ f.observes i v

def clearTarget (xs : Targets) (v : Option Value) := v.filter (fun x => !xs.contains x)

def clearRegistry (xs : Targets) (s : FinalizationSlots) : FinalizationSlots :=
  {s with cells := s.cells.map fun c => {c with target := clearTarget xs c.target}}

def clearCell (xs : Targets) (c : Cell) : Cell :=
  {c with
    weakRefTarget := c.weakRefTarget.map (clearTarget xs)
    finalization := c.finalization.map (clearRegistry xs)
    weakMapStorage := c.weakMapData.map (fun data => .load (clearEntries xs data))
    weakSetStorage := c.weakSetData.map (fun data => .load (clearEntries xs data))}

def clearCellIndexed (xs : Targets) (c : Cell) : Cell :=
  {c with
    weakRefTarget := c.weakRefTarget.map (clearTarget xs)
    finalization := c.finalization.map (clearRegistry xs)
    weakMapStorage := c.weakMapStorage.map (fun data => data.reclaim xs)
    weakSetStorage := c.weakSetStorage.map (fun data => data.reclaim xs)}

@[csimp] theorem clearCell_eq : clearCell = clearCellIndexed := by
  funext xs c
  simp only [clearCell,clearCellIndexed,Cell.weakMapData,Cell.weakSetData,
    Option.map_map,Function.comp_def,CollectionCost.Storage.reclaim_eq]

/-- Select distinct registration occurrences to enqueue. Several cells in
one registry may hold the same target and each permits a cleanup request. -/
abbrev Requests := List (ObjectId × Nat)

def eligible (h : Heap) (xs : Targets) (jobs : Requests) : Prop :=
  jobs.Nodup ∧ ∀ obj i, (obj,i) ∈ jobs → ∃ c s cell v, h.objects obj = some c ∧ c.finalization = some s ∧
    s.cells[i]? = some cell ∧ cell.target = some v ∧ v ∈ xs

def clearHeap (h : Heap) (xs : Targets) (jobs : Requests) : Heap :=
  {h with objects := fun o => (h.objects o).map (clearCell xs)
          cleanupJobs := h.cleanupJobs ++ jobs.map Prod.fst}

/-- One atomic step for the entire non-live set. A collector may also refrain
from making a step. No reachability approximation is used for the premise. -/
inductive Collect (valid : ValidFuture) : World → World → Prop
  | clear (xs : Targets) (jobs : Nat → Requests) (allowed : identities xs)
      (dead : ¬ live valid w xs) (ok : ∀ a, eligible (w a) xs (jobs a)) :
      Collect valid w (fun a => clearHeap (w a) xs (jobs a))

/-- The host can select pending cleanup jobs between synchronous sequences.
Removing the job does not remove any cell from the registry. -/
inductive Boundary (δ : Dispatch) : Heap → Heap → Prop
  | clear (idle : h.contexts = []) (run : Runs δ h clearKeptObjects h' (.ok ())) :
      Boundary δ h h'
  | cleanup (idle : h.contexts = []) (job : h.cleanupJobs[i]? = some obj)
      (run : Runs δ {h with cleanupJobs := h.cleanupJobs.eraseIdx i} (finalizationJob obj) h' (.ok ())) :
      Boundary δ h h'

theorem kept_is_live {w : World} {valid : ValidFuture} {a : Nat} {v : Value} {xs : Targets}
    (mem : v ∈ xs) (kept : v ∈ (w a).keptAlive) : live valid w xs :=
  .inl ⟨a,v,mem,kept⟩

theorem kept_survives_collection {w w' : World} {valid : ValidFuture} (gc : Collect valid w w')
    (kept : v ∈ (w a).keptAlive) (atObj : (w b).objects o = some c)
    (ref : c.weakRefTarget = some (some v)) :
    ∃ d, (w' b).objects o = some d ∧ d.weakRefTarget = some (some v) := by
  cases gc with
  | clear xs jobs _ dead _ =>
    have outside : v ∉ xs := fun h => dead (kept_is_live h kept)
    refine ⟨clearCell xs c,by simp [clearHeap,atObj],?_⟩
    simp [clearCell,ref,clearTarget,Option.filter,outside]

theorem no_weak_key {xs : Targets} (ids : identities xs) (mem : v ∈ xs) (entries : Collections.Entries α) :
    Collections.lookup v (clearEntries xs entries) = none := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | none => exact ih
    | some kv =>
      obtain ⟨k,val⟩ := kv
      by_cases h : k ∈ xs
      · simpa [clearEntries,Option.filter,h,Collections.lookup] using ih
      · have ne : k ≠ v := fun eq => h (eq.symm ▸ mem)
        have canon : Collections.canon v = v := by
          have weak := ids v mem
          cases v <;> first | rfl | contradiction | simp [Value.kind] at weak
        simpa [clearEntries,Option.filter,h,Collections.lookup,canon,ne] using ih

end WeakProcessing
end Ecma262.Runtime
