module

public import Ecma262.Runtime.TypedAllocationAuditSeparation
public import Ecma262.Runtime.HostLayer.Exotic.Tables
public import Ecma262.Runtime.BufferAudit.Preserve

@[expose] public section

namespace Ecma262.Runtime.TypedAllocationAudit
open TypedConstructors
open WeakConstructors (active enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {δ : Dispatch} {e : Buffer.Element} {o src fn : ObjectId}
    {h f : Heap} {reason : Abrupt} {result : Outcome Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An ordinary source object whose only own property is an accessor. -/
def source (r : Realm) (fn : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (.sym r.iteratorSymbol)
    ⟨.accessor (some fn) none,true,true⟩}

/-- The callback receives exactly the source as its receiver. Its
argument list is empty. Getting the method short-circuits on a throw. -/
theorem read_accessor (live : h.objects src = some (source r fn))
    (run : Runs dispatch h (call (.object fn) (.object src) []) f result) :
    Runs dispatch h (getV r (.object src) (.sym r.iteratorSymbol)) f result := by
  let k := Key.sym r.iteratorSymbol
  have own : (source r fn).base.own k = some ⟨.accessor (some fn) none,true,true⟩ := by
    simp [source,Ordinary.put,k]
  have inner : Runs dispatch h (ordinaryGet src k (.object src)) f result := by
    refine .step (.invoke live (body := .done ((source r fn).base.own k)) rfl .done) ?_
    rw [own]
    exact run
  exact .step (.invoke live (body := ordinaryGet src k (.object src)) rfl inner) .done

theorem rejected {a : PendingTypedArray} (live : h.objects src = some (source r fn))
    (run : Runs dispatch h (call (.object fn) (.object src) []) f (.error reason)) :
    Runs dispatch h (initializeTypedArrayFromElements r a src) f (.error reason) :=
  Runs.bind_abrupt (Runs.bind_abrupt (read_accessor live run))

def stagedSource (h : Heap) (r : Realm) (e : Buffer.Element) (o : ObjectId) :=
  (enter h r (r.typedConstructor e)).set o (pendingView (r.typedProto e) e true)

/-- AllocateTypedArray with the length omitted has already run when
GetMethod invokes this getter. The following throw skips buffer
allocation, and the public call restores the caller's contexts while
preserving *all* heap changes from the accessor. -/
theorem accessor_failure {v : Value}
    (typed : Record r h e) (live : h.objects src = some (source r fn))
    (free : h.objects o = none)
    (run : Runs dispatch (stagedSource h r e o) (call (.object fn) (.object src) []) f
      (.error (.thrown v))) (args : List Value) :
    Runs dispatch h (construct (r.typedConstructor e) (.object src :: args))
      {f with contexts := h.contexts} (.error (.thrown v)) := by
  have sep : src ≠ o := by rintro rfl; rw [live] at free; contradiction
  have present : (stagedSource h r e o).objects src = some (source r fn) :=
    (Heap.get_other _ _ _ _ sep).trans live
  apply typed.construct_iff.mpr
  apply withContext_restores
  apply Runs.expose_thrown
  have beginRun : Runs dispatch (enter h r (r.typedConstructor e))
      (beginTypedArray r e (r.typedConstructor e) true) (stagedSource h r e o) (.ok ⟨o,e⟩) :=
    begin_iff.mpr ⟨_,_,(typed.proto (base := enter h r (r.typedConstructor e)) rfl).mpr
      ⟨rfl,rfl⟩,free,rfl,rfl⟩
  apply Runs.bind_normal beginRun
  apply Runs.bind_normal (show Runs dispatch (stagedSource h r e o) (read src) _
      (.ok (source r fn)) from .step (.read present) .done)
  exact Runs.bind_abrupt (rejected (a := ⟨o,e⟩) present run)

end Ecma262.Runtime.TypedAllocationAudit
