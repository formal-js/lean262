module

public import Ecma262.Runtime.DateAudit.Effects
public import Ecma262.Runtime.Normalization

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {δ : Dispatch} {r : Realm} {v : Value} {obj : ObjectId}

def isoCall (δ : Dispatch) (o : ObjectId) : Effect Value :=
  followed (method δ o (.get (key "toISOString") (.object o))) fun f =>
    dispatchCall δ f (.object o) []

theorem run_isoCall (r : Realm) (o : ObjectId) :
    run δ (invokeValue r (.object o) (key "toISOString")) = isoCall δ o := by
  change run δ (Program.bind (invoke o (.get (key "toISOString") (.object o))) _) = _
  simp only [run_bind,run_invoke,run_call,isoCall]

def json (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (objectFor r recv) fun obj =>
  followed (coercion δ (toPrimitive r.options (.object obj) .number)) fun prim =>
  match prim.val with
  | .number n => if n.isFinite then isoCall δ obj else success .null
  | _ => isoCall δ obj

theorem run_json : run δ (DateFn.toJSON r v) = json δ r v := by
  simp only [DateFn.toJSON,json,Bind.bind,run_bind,run_object,run_coercion]
  congr 1; funext o; congr 1; funext prim
  cases eq : prim.val <;> first | exact run_isoCall _ _ | skip
  case number n =>
    simp only
    cases n.isFinite
    · exact run_done _
    · exact run_isoCall _ _

def hints := [Hint.string.text,Hint.number.text,Hint.default.text]

def primitive (δ : Dispatch) (recv hint : Value) : Effect Value :=
  match recv, hint with
  | .object o,.string s =>
    if hints.contains s then
      let mode := if s == Hint.number.text then Hint.number else Hint.string
      followed (coercion δ (ordinaryToPrimitive o mode)) (fun p => success p.val)
    else failure .typeError
  | _,_ => failure .typeError

/-- The inline hint checks are exactly ValidateStringOption with
~reject~ and ~required~. Neither branch coerces a non-string. -/
theorem validate_hint (r : Realm) (hint : Value) :
    validateStringOption r hint .reject (some hints) .required =
      match hint with
      | .string text => if hints.contains text then .done (some text) else .raise .typeError
      | _ => .raise .typeError := by
  cases hint <;> rfl

theorem run_primitive (recv hint : Value) :
    run δ (DateFn.symbolToPrimitive recv hint) = primitive δ recv hint := by
  cases recv <;> first | exact run_raise _ | skip
  cases hint <;> first | exact run_raise _ | skip
  case string o s =>
    simp only [DateFn.symbolToPrimitive,requireObject,Bind.bind,run_bind,run_done,followed_success,
      primitive,hints]
    split <;> rename_i h <;> simp only [h,Bool.false_eq_true,ite_true,ite_false,pure,run_bind,run_done,run_raise,run_coercion]

end Ecma262.Runtime.DateAudit
