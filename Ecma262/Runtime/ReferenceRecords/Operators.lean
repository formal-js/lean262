module

public import Ecma262.Runtime.ReferenceRecords.Properties

@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm}

theorem run_if (p : Prop) [Decidable p] (yes no : Program α) :
    run δ (if p then yes else no) = if p then run δ yes else run δ no := by split <;> rfl

def typeName (r : Realm) : Value → Effect JSString
  | .undefined => success (lit "undefined")
  | .null => success (lit "object")
  | .string _ => success (lit "string")
  | .symbol _ => success (lit "symbol")
  | .boolean _ => success (lit "boolean")
  | .number _ => success (lit "number")
  | .bigint _ => success (lit "bigint")
  | .object o =>
    if r.options.web.enabled && r.options.web.hasIsHTMLDDA o then success (lit "undefined")
    else followed (objectSlot o) fun cell =>
      if cell.callable then success (lit "function") else success (lit "object")

def typeOf (δ : Dispatch) (r : Realm) (x : Operand) : Effect JSString :=
  match x with
  | .ref ⟨.unresolved _,_⟩ => success (lit "undefined")
  | _ => followed (valueOf δ r x) (typeName r)

theorem run_typeof (x : Operand) : run δ (typeofOperand r x) = typeOf δ r x := by
  rcases x with v|⟨(_|_|_),s⟩
  all_goals first | exact run_done _ | skip
  all_goals
    simp only [typeofOperand,typeOf,Bind.bind,pure,run_bind,run_value]
    congr 1
    funext v
    cases v <;> simp only [typeName,run_if,run_bind,run_done,run_read]

def unaryAction (δ : Dispatch) (r : Realm) (x : Operand) : Unary → Effect Value
  | .delete => followed (delete δ r x) fun result => success (.boolean result)
  | .typeOf => followed (typeOf δ r x) fun text => success (.string text)
  | .void => followed (valueOf δ r x) fun _ => success .undefined
  | .negation => followed (valueOf δ r x) fun v => success (.boolean (!v.toBoolean r.options.web))
  | .plus =>
    followed (valueOf δ r x) fun v =>
    followed (run δ (interpret (toNumber r.options v))) fun n => success (.number n)
  | .minus =>
    followed (valueOf δ r x) fun v =>
    followed (run δ (interpret (toNumeric r.options v))) fun
      | .number n => success (.number n.unaryMinus)
      | .bigint z => success (.bigint (BigInt.unaryMinus z))
  | .complement =>
    followed (valueOf δ r x) fun v =>
    followed (run δ (interpret (toNumeric r.options v))) fun
      | .number n => success (.number n.bitwiseNOT)
      | .bigint z => success (.bigint (BigInt.bitwiseNOT z))

theorem run_unary (op : Unary) (expr : Evaluation) :
    run δ (unary r op expr) = followed (run δ expr) fun x => unaryAction δ r x op := by
  cases op <;>
    simp only [unary,unaryAction,Bind.bind,pure,run_bind,run_done,run_value,run_typeof,run_delete]
  all_goals
    congr 1
    funext x
    congr 1
    funext v
    congr 1
    funext n
    cases n <;> exact run_done _

def before : Numeric → Value
  | .number n => .number n
  | .bigint i => .bigint i

def changed (increment : Bool) : Numeric → Value
  | .number n =>
    .number (if increment then n.add (Number.ofInt 1) else n.subtract (Number.ofInt 1))
  | .bigint i =>
    .bigint (if increment then BigInt.add i 1 else BigInt.subtract i 1)

def updateAction (δ : Dispatch) (r : Realm) (operand : Operand)
    (webCompat increment postfixForm : Bool) : Effect Value :=
  if webCompat then failure .referenceError else
    followed (get δ r operand) fun (v,ref) =>
    followed (run δ (interpret (toNumeric r.options v))) fun old =>
    followed (put δ r ref (changed increment old)) fun _ =>
      success (if postfixForm then before old else changed increment old)

theorem run_update (expr : Evaluation) (webCompat increment postfixForm : Bool) :
    run δ (update r expr webCompat increment postfixForm) =
      followed (run δ expr) fun x => updateAction δ r x webCompat increment postfixForm := by
  cases webCompat with
  | true =>
    simp only [update,updateAction,Bind.bind,ite_true,run_bind,run_raise]
  | false =>
    simp only [update,updateAction,Bind.bind,Bool.false_eq_true,ite_false,run_bind,run_get]
    congr 1
    funext x
    congr 1
    funext pair
    obtain ⟨v,ref⟩ := pair
    simp only
    congr 1
    funext old
    cases old <;> simp only [changed,before,pure,run_put,run_done]

theorem run_assign (lhs : Evaluation) (webCompat : Bool)
    (identifier : Option JSString) (rhs : AssignmentRhs) :
    run δ (assign r lhs webCompat identifier rhs) =
      followed (run δ lhs) fun x =>
        if webCompat then failure .referenceError else
          followed (run δ (rhs.evaluate r identifier)) fun v =>
          followed (put δ r x v) fun _ => success v := by
  simp only [assign,Bind.bind,pure,run_bind,run_if,run_raise,run_put,run_done]

theorem run_compound (lhs : Evaluation) (webCompat : Bool) (op : BinaryOp) (rhs : Evaluation) :
    run δ (compoundAssign r lhs webCompat op rhs) =
      followed (run δ lhs) fun x =>
        if webCompat then failure .referenceError else
          followed (get δ r x) fun (left,ref) =>
          followed (evaluateValue δ r rhs) fun right =>
          followed (run δ (binaryResult r left op right)) fun value =>
          followed (put δ r ref value) fun _ => success value := by
  simp only [compoundAssign,Bind.bind,pure,run_bind,run_if,run_raise,run_get,run_eval,run_put,run_done]

theorem run_logical (lhs : Evaluation) (identifier : Option JSString)
    (op : Logical) (rhs : AssignmentRhs) :
    run δ (logicalAssign r lhs identifier op rhs) =
      followed (run δ lhs) fun x =>
      followed (get δ r x) fun (v,ref) =>
        if op.needsRight r v then
          followed (run δ (rhs.evaluate r identifier)) fun value =>
          followed (put δ r ref value) fun _ => success value
        else success v := by
  simp only [logicalAssign,Bind.bind,pure,run_bind,run_if,run_get,run_put,run_done]

end Ecma262.Runtime.ReferenceRecords
