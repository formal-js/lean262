import Ecma262.Runtime.StandardConstructors.Generic.Installer
import Ecma262.Runtime.StandardConstructors.Generic.ReadOnly

namespace Checks.ArrayGeneric
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable (r : Realm) (opts : ScriptSyntax.Options) (host : Host)

def dispatch := ecmaDispatch r opts host (some StableSort.policy)

/-- Local heap for dispatch. Only the receiver and two builtin cells
are needed. This fixture has no claim to be an initialized realm. -/
def setup (op : Builtin) (receiver : Cell) : Heap :=
  let h : Heap := {objects := fun _ => none,envs := fun _ => none}
  ((h.set ⟨0⟩ receiver).set ⟨1⟩ (builtinCell r (.array .join) (some r.functionProto))).set
    ⟨2⟩ (builtinCell r op (some r.functionProto))

theorem normal {op : Builtin} (can : Supported op) :
    let d := dispatch r opts host
    let h := setup r op (specimen ⟨1⟩ op)
    Runs d h (isArray (.object ⟨0⟩)) h (.ok false) ∧
    ∃ args last v, Runs d h (call (.object ⟨2⟩) (.object ⟨0⟩) args) last (.ok v) :=
  transferred (o := ⟨0⟩) (cb := ⟨1⟩) (fresh := ⟨3⟩) (methodId := ⟨2⟩) (r := r)
    (fn := builtinCell r (.array .join) (some r.functionProto))
    (c := builtinCell r op (some r.functionProto))
    StableSort.policy can rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- For each of the 38 method headings we check a normal Call using
the actual method code and a non-array ordinary receiver. -/
theorem allNamed :
    let d := dispatch r opts host
    SortDispatch.Admissible d StableSort.policy ∧
    inputs.install r = installArray r ∧
    ∀ m ∈ headings, ∃ op, (m.1,m.2.length,op) ∈ inputs.rows ∧
      let h := setup r op (specimen ⟨1⟩ op)
      Runs d h (isArray (.object ⟨0⟩)) h (.ok false) ∧
      ∃ args last v, Runs d h (call (.object ⟨2⟩) (.object ⟨0⟩) args) last (.ok v) := by
  refine ⟨StableSort.admissible rfl,(installer r).1,?_⟩
  intro m row
  obtain ⟨op,used,pass⟩ := listed row
  exact ⟨op,used,normal r opts host pass⟩

example {h : Heap} {options : StandardObjects.Options} (start : functionProperties r h options) :
    pointsTo h r.arrayProto (.sym r.iteratorSymbol) r.arrayValues ∧
    inputs.values = (lit "values",0,.arrayIter .value) ∧
    let localHeap := setup r (.arrayIter .value) receiverCell
    Runs (dispatch r opts host) localHeap (call (.object ⟨2⟩) (.object ⟨0⟩) [])
      (localHeap.set ⟨3⟩ (iterCell r ⟨0⟩ .value)) (.ok (.object ⟨3⟩)) := by
  refine ⟨(iterator_alias start).2,rfl,?_⟩
  let localHeap := setup r (.arrayIter .value) receiverCell
  exact lift (r := r) (op := .arrayIter .value) (h := localHeap)
    (c := builtinCell r (.arrayIter .value) (some r.functionProto))
    (final := (pushed r localHeap ⟨2⟩).set ⟨3⟩ (iterCell r ⟨0⟩ .value))
    rfl rfl rfl rfl (iterators (fresh := ⟨3⟩) r ⟨0⟩ .value rfl)

theorem readOnly (edit : Edit) :
    let h := setup r (.array edit.op) (sized 0 false)
    Runs (dispatch r opts host) h (call (.object ⟨2⟩) (.object ⟨0⟩) edit.args)
      ((edit.beforeThrow r h ⟨0⟩ ⟨3⟩).set ⟨4⟩ (typeErrorCell r))
      (.error (.thrown (.object ⟨4⟩))) :=
  readOnly_call (r := r) (fresh := ⟨3⟩)
    (c := builtinCell r (.array edit.op) (some r.functionProto))
    edit rfl rfl rfl (by decide) rfl rfl rfl rfl

example (front : Bool) (v : Value) :
    let h := setup r (.array (addOp front)) (sized 0 false)
    let last := (h.set ⟨0⟩ (indexed false v)).set ⟨4⟩ (typeErrorCell r)
    Runs (dispatch r opts host) h (call (.object ⟨2⟩) (.object ⟨0⟩) [v]) last
      (.error (.thrown (.object ⟨4⟩))) ∧
    last.objects ⟨0⟩ = some (indexed false v) ∧
    (indexed false v).base.own lengthKey = some (ArrayInstances.lengthProp 0 false) ∧
    (indexed false v).base.own (key "0") = some (DestructuringAudit.Fresh.data v) :=
  ⟨readOnly r opts host (.add front v),rfl,indexed_props false v⟩

end Checks.ArrayGeneric
