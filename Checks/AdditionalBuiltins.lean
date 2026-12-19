import Ecma262.Runtime.HostLayer.Builtins

namespace Checks.AdditionalBuiltins
open Ecma262 Runtime HostLayer.Builtins

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

def echo (r : Realm) : Definition where
  realm := r
  name := lit "echo"
  length := 1
  finite := by decide
  constructor := true
  asynchronous := false
  algorithm _ entry args :=
    match entry with
    | .call receiver => pure (args.head?.getD receiver)
    | .construct target => pure (.object target)

def registry (r : Realm) (fn : ObjectId) : Registry := fun o =>
  if o = fn then some (echo r) else none

def dispatch (r : Realm) (fn : ObjectId) :=
  ecmaDispatch r {} (install {} (registry r fn))

variable (r : Realm) (o : ObjectId) (h : Heap)

theorem live : Live (dispatch r o) (h.set o (echo r).cell) o (echo r) := by
  exact ⟨HostLayer.Exotic.ecma r {} (install {} (registry r o)) none,⟨{},registry r o,rfl,by simp [registry]⟩,
    _,Heap.get_set ..,rfl,rfl,rfl,rfl⟩

theorem receiver (v : Value) :
    let heap := h.set o (echo r).cell
    Runs (dispatch r o) heap (invoke o (.call v [])) heap (.ok v) := by
  exact ((live r o h).call _ _).mpr ⟨⟨_,.done,rfl⟩,rfl⟩

theorem explicitUndefined (v : Value) :
    let heap := h.set o (echo r).cell
    Runs (dispatch r o) heap (invoke o (.call v [.undefined])) heap (.ok .undefined) := by
  exact ((live r o h).call _ _).mpr ⟨⟨_,.done,rfl⟩,rfl⟩

theorem target (nt : ObjectId) (args : List Value) :
    let heap := h.set o (echo r).cell
    Runs (dispatch r o) heap (invoke o (.construct args nt)) heap (.ok nt) := by
  exact ((live r o h).constructor_result rfl _ _).mpr ⟨⟨_,.done,rfl⟩,rfl⟩

theorem primitiveResult {δ : Dispatch} {f : Heap} :
    ¬ Runs δ h (resultObject .null) f out := by
  rw [asserted]
  simp

end Checks.AdditionalBuiltins
