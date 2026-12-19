module

public import Ecma262.Runtime.ArrayEnds.Boundary

@[expose] public section

namespace Ecma262.Runtime.Flatten
open StandardObjects

theorem Installed.after (installed : Installed r h)
    (unchanged : ∀ o, h.objects o ≠ none → final.objects o = h.objects o) : Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [unchanged i (by intro no; rw [no] at found; contradiction)]
    exact found
  refine ⟨?_,?_,prop installed.alias.1,prop installed.alias.2⟩
  · obtain ⟨c,seen,rest⟩ := installed.array
    exact ⟨c,(unchanged _ (by simp [seen])).trans seen,rest⟩
  · intro label arity code listed
    obtain ⟨fn,desc,entry⟩ := installed.methods label arity code listed
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,prop desc,entry.after (unchanged fn (by simp [atFn]))⟩

end Ecma262.Runtime.Flatten

namespace Ecma262.Runtime.ArrayEnds.Boundary
open Flatten ArrayInstances
open WeakConstructors (enter)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2000000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h z : Heap} {o err : ObjectId} {s : JSString}
local notation "dispatch" => ecmaDispatch initial opts host policy

def prepare (r : Realm) : Program ObjectId := do
  let o ← arrayCreate r maximum
  let _ ← invoke o (.setProto none)
  return o

def prepared (r : Realm) (h : Heap) (o : ObjectId) :=
  (h.set o (ArrayInstances.initial r maximum)).set o full

theorem ready_run (r : Realm) (free : h.objects o = none) :
    Runs dispatch h (prepare r) (prepared r h o) (.ok o) := by
  let c := ArrayInstances.initial r maximum
  have new : Runs dispatch h (arrayCreate r maximum) (h.set o c) (.ok o) := .step (.alloc free) .done
  have set : Runs dispatch (h.set o c) (invoke o (.setProto none)) (prepared r h o) (.ok true) := by
    refine .step (.invoke (Heap.get_set ..)
      (body := ordinarySetPrototypeOf o c none) rfl ?_) .done
    exact .step (.write (Heap.get_set ..)) .done
  apply Runs.bind_normal new
  exact Runs.bind_normal set .done

def program (r : Realm) (v : Value) : Program Value := do
  let obj ← prepare r
  publicCall r (lit "push") (.object obj) [v]

/-- Start at the installed methods, create a genuine maximal array, set
its prototype to null and borrow push. The result includes the new
property, unchanged length, and the materialized RangeError. -/
theorem public_write (ins : Installed r h) (v : Value)
    (free : h.objects o = none) (vacant : h.objects err = none) (ne : err ≠ o)
    (fmt : Number.ToString (Number.ofInt maximum) decimal s) :
    ∃ final c, Runs dispatch h (program r v) final (.error (.thrown (.object err))) ∧
      final.contexts = h.contexts ∧ final.objects o = some c ∧
      c.base.own (.str s) = some (data v) ∧
      c.base.own lengthKey = some (lengthProp maximum true) ∧
      final.objects err = some (errorCell (r.errorProto (.native .rangeError))) := by
  let g := prepared r h o
  have same (i : ObjectId) (diff : i ≠ o) : g.objects i = h.objects i :=
    (Heap.get_other _ _ _ _ diff).trans (Heap.get_other _ _ _ _ diff)
  have installed : Installed r g := ins.after (fun i live => same i (by rintro rfl; exact live free))
  obtain ⟨fn,_,law⟩ := ArrayEnds.installed installed .push (.object o) [v] initial opts host policy
  let e := enter g r fn
  let mid := e.set o (changed s v)
  let last := mid.set err (errorCell (r.errorProto (.native .rangeError)))
  have initialCell : e.objects o = some full := Heap.get_set ..
  obtain ⟨effect,len,property,_⟩ := partial_write (initial := initial) (opts := opts)
    (host := host) (policy := policy) initialCell v fmt r
  have available : mid.objects err = none :=
    (Heap.get_other e o err _ ne).trans ((same err ne).trans vacant)
  refine ⟨{last with contexts := g.contexts},changed s v,?_,rfl,?_,property,len,Heap.get_set ..⟩
  · apply Runs.bind_normal (ready_run r free)
    apply (law _ _).mpr
    exact ⟨mid,last,.fault .rangeError,effect,⟨err,available,rfl,rfl⟩,rfl⟩
  · exact (Heap.get_other mid err o _ ne.symm).trans (Heap.get_set ..)

end Ecma262.Runtime.ArrayEnds.Boundary
