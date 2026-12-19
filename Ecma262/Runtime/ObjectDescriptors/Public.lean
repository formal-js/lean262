module

public import Ecma262.Runtime.ObjectPublic
public import Ecma262.Runtime.ObjectDescriptors.Query
public import Ecma262.Runtime.ObjectDescriptors.Regression

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

open ObjectPublic (Installed Link publicCall)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value}

local notation "dispatch" => ecmaDispatch initial opts host policy
local notation "arg" i => argument args i

/-- A real property lookup and call, including realm entry, exception
materialization and return to the caller. This quantifies over every
argument list, including omitted and surplus arguments. -/
def Public (δ : Dispatch) (h : Heap) (r : Realm) (recv : Value) (args : List Value)
    (op : ObjectMethod) (sem : Effect Value) : Prop :=
  ∃ fn, Link r h (.ctor op) fn ∧ ∀ f out,
    Runs δ h (publicCall r (.ctor op) recv args) f out ↔
      ArrayPublic.observe r fn sem h f out

theorem installed_create (ins : Installed r h) :
    Public dispatch h r recv args .create (create dispatch r (arg 0) (arg 1)) :=
  ObjectPublic.installed ins (.ctor .create) rfl (run_create _ _)

theorem installed_defineProperty (ins : Installed r h) :
    Public dispatch h r recv args .defineProperty (single dispatch r (arg 0) (arg 1) (arg 2)) :=
  ObjectPublic.installed ins (.ctor .defineProperty) rfl (run_defineProperty _ _ _)

theorem installed_defineProperties (ins : Installed r h) :
    Public dispatch h r recv args .defineProperties (many dispatch r (arg 0) (arg 1)) :=
  ObjectPublic.installed ins (.ctor .defineProperties) rfl (run_defineProperties _ _)

theorem installed_getOwnPropertyDescriptor (ins : Installed r h) :
    Public dispatch h r recv args .getOwnPropertyDescriptor (query dispatch r (arg 0) (arg 1)) :=
  ObjectPublic.installed ins (.ctor .getOwnPropertyDescriptor) rfl (run_getOwnPropertyDescriptor _ _)

theorem installed_getOwnPropertyDescriptors (ins : Installed r h) :
    Public dispatch h r recv args .getOwnPropertyDescriptors (all dispatch r (arg 0)) :=
  ObjectPublic.installed ins (.ctor .getOwnPropertyDescriptors) rfl (run_getOwnPropertyDescriptors _)

theorem installed_hasOwn (ins : Installed r h) :
    Public dispatch h r recv args .hasOwn (has dispatch r (arg 0) (arg 1)) :=
  ObjectPublic.installed ins (.ctor .hasOwn) rfl (run_hasOwn _ _)

namespace TwoPhase
open WeakConstructors (enter)
variable {attrs err : ObjectId}

def withError (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

theorem public_conversion_failure (ins : Installed r h) (target : ObjectId)
    (props : h.objects p = some (pair (.object attrs) .null))
    (source : h.objects attrs = some (ReflectAudit.lock (key "value") x))
    (free : h.objects err = none) :
    Runs dispatch h (publicCall r (.ctor .defineProperties) recv [.object target,.object p])
      (withError r h err) (.error (.thrown (.object err))) := by
  obtain ⟨fn,link⟩ := ins.methods (.ctor .defineProperties) rfl
  rw [ObjectPublic.observed ins link (run_defineProperties _ _)]
  refine ⟨enter h r fn,withError r (enter h r fn) err,.fault .typeError,?_,⟨err,free,rfl,rfl⟩,rfl⟩
  rw [← run_defineProperties]
  exact conversion_failure (h := enter h r fn) target props source

theorem public_definition_failure (ins : Installed r h)
    (target : h.objects o = some original)
    (props : h.objects p = some (pair (.object attrs) (.object attrs)))
    (source : h.objects attrs = some (ReflectAudit.lock (key "value") (.boolean false)))
    (free : h.objects err = none) :
    Runs dispatch h (publicCall r (.ctor .defineProperties) recv [.object o,.object p])
      (withError r (h.set o changed) err) (.error (.thrown (.object err))) := by
  have ne : err ≠ o := by rintro rfl; rw [target] at free; contradiction
  obtain ⟨fn,link⟩ := ins.methods (.ctor .defineProperties) rfl
  rw [ObjectPublic.observed ins link (run_defineProperties _ _)]
  let m := (enter h r fn).set o changed
  have still : m.objects err = none := by simp [m,Heap.set,ne,enter,free]
  refine ⟨m,withError r m err,.fault .typeError,?_,⟨err,still,rfl,rfl⟩,rfl⟩
  rw [← run_defineProperties]
  exact definition_failure (h := enter h r fn) target props source

end TwoPhase

end Ecma262.Runtime.ObjectDescriptors
