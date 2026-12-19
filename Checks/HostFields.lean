import Ecma262.Runtime.HostLayer.Fields
import Checks.JobCallback
import Checks.ParseScript
import Checks.Modules
import Checks.ModuleLoading

namespace Checks.HostFields
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Ecma262.Runtime.HostLayer.Fields
open Checks.ModuleLoading (entry req source)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {h f : Heap} {δ : Dispatch} {m : ModuleId} {id : Nat} {r : Realm}
    {x : ModuleRecord} {obj fn : ObjectId} {c : Cell}

theorem defaults (table : Nat → Option (Datum Value)) :
    HostLayer.Fields.interpret table .realm none = some .undefined ∧
    HostLayer.Fields.interpret table .module none = some .undefined ∧
    HostLayer.Fields.interpret table .script none = some .empty ∧
    HostLayer.Fields.interpret table .callback none = some .empty ∧
    HostLayer.Fields.interpret table .graph none = some .empty := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem script_persistent {p : Program α} {out : Outcome α}
    (fresh : h.scripts id = none) (token : Option Nat)
    (exec : Runs δ (ParseScript.saved h id (ParseScript.emptyRecord r token)) p f out) :
    (f.scripts id).map ScriptRecord.hostDefined = some token := by
  obtain ⟨_,_,_,_,later,_⟩ := parsed_script (ParseScript.empty_script r δ h id token fresh)
  rw [later exec]
  rfl

theorem module_replayed (δ : Dispatch) (r : Realm) (fresh : h.modules m = none) (t : Nat) :
    ∃ after, Runs δ h (parseSourceModule r (.points []) (some t)) after (.ok (.ok m)) ∧
      after.modules m = some {Modules.emptyRecord r with hostDefined := some t} := by
  have run : Runs δ h (parseSourceModule r (.points [])) (h.setModule m (Modules.emptyRecord r))
      (.ok (.ok m)) :=
    Runs.bind_normal (Modules.parse_empty_module r δ h m fresh).capture .done
  obtain ⟨tree,code,_,_,stored,replay⟩ := parsed_module run
  have eq : Modules.emptyRecord r = Runtime.SourceSuccess.record r none tree code := by
    simp only [Heap.setModule,ite_true,Option.some.injEq] at stored
    exact stored
  rw [eq]
  exact replay (some t)

/-- A module handle 41 does not override the graph's distinct handle
23. The latter is passed to the loader and saved for deferred delivery. -/
theorem graph (r : Realm) (cap : PromiseCapability) (h : Heap)
    (hook : δ.host.loadImportedModule (.module entry) req (some 23) = .done none) :
    let x := {source r req with hostDefined := some 41}
    let s := ModuleLoading.first cap
    let start := (h.setModule entry x).setLoadingState 0 s
    let after := start.enqueueGraph ModuleLoading.pending
    Runs δ start (Runtime.ModuleLoading.step r graphModuleLoader 0 [.request entry req]) after
      (.ok (.inl [])) ∧
    (after.modules entry).map ModuleRecord.hostDefined = some (some 41) ∧
    (after.loadingStates 0).map GraphLoadingState.hostDefined = some (some 23) := by
  intro x s start after
  refine ⟨?_,rfl,rfl⟩
  apply (request_step (s := s) (x := x) rfl rfl rfl rfl rfl).mpr
  exact ⟨start,none,by rw [show s.hostDefined = some 23 from rfl,hook]; exact .done,rfl,rfl⟩

theorem low_level_write (live : h.modules m = some x) (before : x.hostDefined = some 41)
    (δ : Dispatch) :
    ∃ after, Runs δ h (writeModule m {x with hostDefined := none}) after (.ok ()) ∧
      (after.modules m).map ModuleRecord.hostDefined ≠ (h.modules m).map ModuleRecord.hostDefined := by
  have work : Runs δ h (writeModule m {x with hostDefined := none})
      (h.setModule m {x with hostDefined := none}) (.ok ()) := .step (.writeModule live) .done
  exact ⟨_,work,fun eq => by have := (update live work).mp eq; simp [before] at this⟩

/-- Browser handler registration captures the host data of the
incumbent realm before either list is stored in the pending promise. -/
theorem incumbent (r : Realm) (v : Value)
    (here : h.objects fn = some JobCallback.callable)
    (live : h.objects obj = some c) (slots : c.promise = some {}) :
    let start := JobCallback.entered r h
    let cb := some (JobCallback.saved fn)
    let next := start.set obj (reactions c none [] [] cb cb)
    Runs (JobCallback.browser r (.ok v)) start
      (performPromiseThen (JobCallback.window r) obj (.object fn) (.object fn)) next
        (.ok .undefined) := by
  intro start cb next
  have made : Captured (JobCallback.browser r (.ok v)) (JobCallback.window r).browser
      start start fn (some 41) :=
    (capture.mp (JobCallback.before_enqueue (h := h) r fn (.ok v))).2
  exact pending_handlers (r := JobCallback.window r) (h := start) (cap := none)
    here rfl made here rfl made live (fs := []) (rs := []) (flag := false) slots

/-- A mark on a free identity is insufficient to reserve it in the
raw heap. This creates a precise boundary for admissible host setups. -/
theorem unreserved (slots : WebCompatibility.HTMLDDA supplied realms)
    (present : realms r) (on : r.options.web.enabled = true)
    (marked : slots.marked obj = true) (free : h.objects obj = none) (δ : Dispatch) :
    let cell : Cell := {base := Ordinary.create (some r.objectProto)}
    Runs δ h (alloc cell) (h.set obj cell) (.ok obj) ∧
      Value.toBoolean r.options.web (.object obj) = false ∧ ¬Reserved slots h := by
  intro cell
  have run : Runs δ h (alloc cell) (h.set obj cell) (.ok obj) := .step (.alloc free) .done
  refine ⟨run,(slots.behavior present on marked).1,?_⟩
  intro reserved
  have bad := (reserved_iff slots δ cell).mp reserved obj _ run
  rw [marked] at bad
  contradiction

end Checks.HostFields
