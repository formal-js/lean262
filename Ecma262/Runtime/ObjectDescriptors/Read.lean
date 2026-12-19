module

public import Ecma262.Runtime.ReflectAuditEffects
public import Ecma262.Runtime.GlobalAudit.Operations
public import Ecma262.Runtime.ReferenceRecords.Operators

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

/-- ToPropertyDescriptor queries inherited attributes too. A missing field
and a field containing undefined must remain distinguishable. -/
def field (δ : Dispatch) (o : ObjectId) (k : Key) : Effect (Option Value) :=
  followed (method δ o (.has k)) fun present =>
    if present then followed (method δ o (.get k (.object o))) fun x => success (some x)
    else success none

def validate (a : Option Value) : Effect (Option Accessor) :=
  match a with
  | none => success none
  | some .undefined => success (some none)
  | some (.object f) => followed (objectSlot f) fun c =>
    if c.callable then success (some (some f)) else failure .typeError
  | _ => failure .typeError

def access (δ : Dispatch) (o : ObjectId) (k : Key) := followed (field δ o k) validate

def assemble (e c : Option Bool) (v : Option Value) (w : Option Bool)
    (g s : Option Accessor) : Effect Descriptor :=
  if g.isSome || s.isSome then
    if v.isSome || w.isSome then failure .typeError
    else success ⟨.accessor g s,e,c⟩
  else success ⟨.data v w,e,c⟩

def attributes (δ : Dispatch) (r : Realm) : Value → Effect Descriptor
  | .object o =>
    let b := Value.toBoolean r.options.web
    followed (field δ o (key "enumerable")) fun e =>
    followed (field δ o (key "configurable")) fun c =>
    followed (field δ o (key "value")) fun v =>
    followed (field δ o (key "writable")) fun w =>
    followed (access δ o (key "get")) fun g =>
    followed (access δ o (key "set")) fun s =>
    assemble (e.map b) (c.map b) v (w.map b) g s
  | _ => failure .typeError

theorem run_field (o : ObjectId) (k : Key) :
    run δ (optionalField o k) = field δ o k := by
  simp only [optionalField,field,hasProperty,Runtime.get,Bind.bind,pure,run_bind,run_if,
    run_done,run_invoke]

theorem run_access (o : ObjectId) (k : Key) :
    run δ (optionalAccessor o k) = access δ o k := by
  simp only [optionalAccessor,access,Bind.bind,run_bind,run_field]
  congr 1
  funext x
  cases x with
  | none => exact run_done _
  | some v =>
    cases v <;> first | exact run_raise _ | exact run_done _ |
      simp only [run_bind,run_read,run_if,run_done,run_raise,validate,pure]

theorem run_attributes (v : Value) :
    run δ (toPropertyDescriptor r v) = attributes δ r v := by
  cases v <;> first | exact run_raise _ |
    simp only [toPropertyDescriptor,attributes,assemble,Bind.bind,pure,run_bind,run_field,
      run_access,run_if,run_done,run_raise]

/-- A present undefined accessor still conflicts with any data field. -/
theorem undefined_conflict (e c w : Option Bool) (v : Value) (s : Option Accessor) :
    assemble e c (some v) w (some none) s = failure .typeError := rfl

theorem missing_getter (e c : Option Bool) (s : Option Accessor) :
    assemble e c none none (some none) s = success ⟨.accessor (some none) s,e,c⟩ := rfl

end Ecma262.Runtime.ObjectDescriptors
