module

public import Ecma262.Runtime.ObjectGrouping.Adder

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open WeakConstructors (enter)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h final : Heap} {c : Cell}
    {items cb value recv : Value} {o fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Entries

def targetCell (r : Realm) := ordinaryWithSlots (some r.objectProto) []

def start (r : Realm) (h : Heap) (o fn : ObjectId) :=
  prepared r (h.set o (targetCell r)) o fn

/-- Every normal or abrupt outcome after the coercibility check has the
actual two allocations. The fresh function has the captured target,
the builtin owner realm, length 2, no constructor and the empty name. -/
theorem started (ok : items.kind ≠ .undefined) (present : items.kind ≠ .null) :
    Runs dispatch h (fromEntries r items) final out ↔
      ∃ o fn, h.objects o = none ∧ h.objects fn = none ∧ fn ≠ o ∧
        (start r h o fn).objects o = some (targetCell r) ∧
        Adder r (start r h o fn) fn o ∧
        drain dispatch r o items (.object fn) (start r h o fn) final out := by
  have check : Program.fromResult items.requireObjectCoercible = Program.done () := by
    cases items <;> first | rfl | exact (ok rfl).elim | exact (present rfl).elim
  unfold fromEntries
  rw [check]
  change Runs _ _ (Program.bind (alloc (targetCell r)) fun o =>
    Program.bind (createBuiltinFunction r (.fromEntriesAdder o) 2 (.str JSString.empty))
      fun fn => addEntriesFromIterable r o items (.object fn)) _ _ ↔ _
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,alloc,after⟩
    obtain ⟨o,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    obtain ⟨_,_,created,traverse⟩ := Conventions.steps_iff.mp after
    obtain ⟨fn,room,rfl,rfl⟩ := create.mp created
    have diff : fn ≠ o := by intro same; subst fn; rw [Heap.get_set] at room; contradiction
    rw [Heap.get_other _ _ _ _ diff] at room
    exact ⟨o,fn,free,room,diff,(other diff.symm).trans (Heap.get_set ..),adder ..,
      by rw [← run_drain]; exact traverse⟩
  · rintro ⟨o,fn,free,room,diff,_,_,body⟩
    rw [← run_drain] at body
    exact ⟨_,_,ArrayInstances.alloc_iff.mpr ⟨o,free,rfl,rfl⟩,Conventions.steps_iff.mpr
      ⟨_,_,create.mpr ⟨fn,(Heap.get_other _ _ _ _ diff).trans room,rfl,rfl⟩,body⟩⟩

end Entries
end Ecma262.Runtime.ObjectGrouping
