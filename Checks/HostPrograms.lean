import Ecma262.Runtime.InvariantAudit.Prototypes
import Ecma262.Runtime.HostLayer.Source

namespace Checks.HostPrograms
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Invariants Ecma262.Runtime.Invariants.Prototypes
open Ecma262.Runtime.HostLayer.Source
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def x : ObjectId := ⟨1⟩
def y : ObjectId := ⟨2⟩
def obj : Cell := {base := Ordinary.create none}
def other : Cell := {base := Ordinary.create (some x), flavor := .hostExotic}
def heap : Heap := {objects := fun i =>
  if i = x then some obj else if i = y then some other else none, envs := fun _ => none}

variable (r : Realm) (h : Heap) (o : ObjectId)

/-- Both objects have identical storage in the two cases. The selected
GetPrototypeOf algorithm determines whether x is reached from y. -/
example : Runs (ecmaDispatch r {} {ordinaryGetPrototypeOf := fun _ => true}) heap
    (ordinarySetPrototypeOf x obj (some y)) heap (.ok false) := by
  let host : Host := {ordinaryGetPrototypeOf := fun _ => true}
  have path : Path host heap (some y) [y,x] :=
    .next (cell := other) rfl rfl (.next (cell := obj) rfl rfl .root)
  apply (set_iff (r := r) (opts := {}) (sort := none) (host := host)
    (o := x) (c := obj) (h := heap) (p := some y) rfl
    (fun _ _ => path_iff.mpr ⟨_,path⟩)).mpr
  exact ⟨_,path,by rw [ite_eq_left (show x ∈ [y,x] by decide)]; exact ⟨rfl,rfl⟩⟩

example : Runs (ecmaDispatch r) heap (ordinarySetPrototypeOf x obj (some y))
    (heap.set x {obj with base := {obj.base with prototype := some y}}) (.ok true) := by
  have path : Path {} heap (some y) [y] := .stop (cell := other) rfl (by intro e; cases e)
  apply (set_iff (r := r) (opts := {}) (sort := none) (host := {})
    (o := x) (c := obj) (h := heap) (p := some y) rfl
    (fun _ _ => path_iff.mpr ⟨_,path⟩)).mpr
  exact ⟨_,path,by rw [ite_eq_right (show x ∉ [y] by decide)]; exact ⟨rfl,rfl⟩⟩

/-- A synthetic slot test independent of parsing. -/
def klass : Cell := {
  base := Ordinary.create none, callable := true,
  flavor := .builtin .defaultClassConstructor, builtinSourceText := some [⟨0xD800,by decide⟩]}

def lone : JSString := ⟨[⟨0xD800,by decide⟩],by decide⟩

example (live : h.objects o = some klass) :
    Runs (ecmaDispatch r) h (functionToString (.object o)) h (.ok (.string lone)) :=
  (print_iff live).mpr ⟨lone,rfl,rfl,rfl⟩

example (live : h.objects o = some klass) (clear : h.nativeTexts o = none)
    (s : JSString) (native : Grammar.NativeRepresentation none s) :
    Runs (ecmaDispatch r {} {sourceAvailable := fun _ => false}) h
      (functionToString (.object o)) (save h o s) (.ok (.string s)) := by
  apply (print_iff live).mpr
  exact ⟨s,⟨native,by intro _ seen; rw [clear] at seen; contradiction,rfl⟩,rfl⟩

end Checks.HostPrograms
