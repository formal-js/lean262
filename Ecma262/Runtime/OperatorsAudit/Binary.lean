module

public import Ecma262.Runtime.OperatorsAudit.Arithmetic
public import Ecma262.Runtime.ReferenceRecords.Operators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open ReferenceRecords

set_option maxRecDepth 2048
set_option maxHeartbeats 800000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {lhs rhs : Evaluation}
  {a b : Value} {op : BinaryOp} {err : Abrupt}

def concatenate (s t : JSString) : Effect Value :=
  if h : (s.val ++ t.val).length < 2^53 then success (.string ⟨s.val ++ t.val,h⟩)
  else unavailable

theorem concat_iff (s t : JSString) :
    concatenate s t h final out ↔
      final = h ∧ ∃ u : JSString, u.val = s.val ++ t.val ∧ out = .ok (.string u) := by
  unfold concatenate
  split
  · constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨rfl,⟨us,bound⟩,eq,rfl⟩
      change us = _ at eq
      subst us
      exact ⟨rfl,rfl⟩
  · rename_i large
    refine ⟨fun h => False.elim h,?_⟩
    rintro ⟨_,u,eq,_⟩
    exact large (eq ▸ u.property)

private theorem concat_run (s t : JSString) : run δ (finish r (if h :
    (s.val ++ t.val).length < 2^53 then .done (.value (.string ⟨s.val ++ t.val,h⟩))
    else .done (.concat s t))) = concatenate s t := by
  unfold concatenate
  split
  · exact run_done _
  · rename_i big
    change run δ (Program.bind (buildString (s.val ++ t.val))
      (fun s => .done (Value.string s))) = _
    rw [run_bind,no_string (Nat.le_of_not_lt big)]
    funext h final out
    simp [followed,unavailable]

def numeric (δ : Dispatch) (r : Realm) (a : Value) (op : BinaryOp) (b : Value) : Effect Value :=
  followed (coercion δ (toNumeric r.options a)) fun x =>
  followed (coercion δ (toNumeric r.options b)) fun y =>
    arithmetic r x op y

def addPrimitives (δ : Dispatch) (r : Realm) (a b : Primitive) : Effect Value :=
  if a.val.kind = .string ∨ b.val.kind = .string then
    followed (coercion δ (toJSString r.options a.val)) fun s =>
    followed (coercion δ (toJSString r.options b.val)) fun t =>
      concatenate s t
  else numeric δ r a.val .add b.val

/-- Both ToPrimitive calls use the default hint, and both have
returned before even the first ToString or ToNumeric is attempted. -/
def applyOperator (δ : Dispatch) (r : Realm) (a : Value) (op : BinaryOp)
    (b : Value) : Effect Value :=
  if op = .add then
    followed (coercion δ (toPrimitive r.options a)) fun x =>
    followed (coercion δ (toPrimitive r.options b)) fun y =>
      addPrimitives δ r x y
  else numeric δ r a op b

theorem run_result (a : Value) (op : BinaryOp) (b : Value) :
    run δ (binaryResult r a op b) = applyOperator δ r a op b := by
  change run δ (finish r (applyStringOrNumericBinaryOperator r.options a op b)) = _
  unfold applyStringOrNumericBinaryOperator applyOperator
  split
  · subst op
    simp only [Bind.bind,finish_bind]
    congr 1
    funext x
    congr 1
    funext y
    unfold addPrimitives
    split
    · simp only [finish_bind,primitive_string]
      congr 1
      funext s
      congr 1
      funext t
      exact concat_run s t
    · simp only [numeric,finish_bind,primitive_numeric,run_arithmetic]
  · simp only [numeric,Bind.bind,finish_bind,run_arithmetic]

def binary (δ : Dispatch) (r : Realm) (lhs : Evaluation) (op : BinaryOp)
    (rhs : Evaluation) : Effect Value :=
  followed (evaluateValue δ r lhs) fun a =>
  followed (evaluateValue δ r rhs) fun b =>
    applyOperator δ r a op b

theorem run_binary (lhs : Evaluation) (op : BinaryOp) (rhs : Evaluation) :
    run δ (binaryExpression r lhs op rhs) = binary δ r lhs op rhs := by
  simp only [binaryExpression,binary,Bind.bind,run_bind,run_eval,run_result]

theorem followed_assoc {α β γ} (p : Effect α) (q : α → Effect β) (k : β → Effect γ) :
    followed (followed p q) k = followed p (fun a => followed (q a) k) := ReferenceRecords.followed_followed p q k

/-- All abrupt paths before the operator itself are independent of
its spelling. In particular a failing right GetValue precedes either
operand's coercion, including for addition and exponentiation. -/
theorem binary_error :
    Runs δ h (binaryExpression r lhs op rhs) final (.error err) ↔
    Runs δ h lhs final (.error err) ∨
    ∃ h₁ l, Runs δ h lhs h₁ (.ok l) ∧
      (valueOf δ r l h₁ final (.error err) ∨
        ∃ h₂ x, valueOf δ r l h₁ h₂ (.ok x) ∧
          (Runs δ h₂ rhs final (.error err) ∨
            ∃ h₃ v, Runs δ h₂ rhs h₃ (.ok v) ∧
              (valueOf δ r v h₃ final (.error err) ∨
                ∃ h₄ y, valueOf δ r v h₃ h₄ (.ok y) ∧
                  applyOperator δ r x op y h₄ final (.error err)))) := by
  change run δ _ h final _ ↔ _
  rw [run_binary]
  simp only [binary,evaluateValue,followed_assoc]
  simp only [followed_error,run]

theorem numeric_error :
    numeric δ r a op b h final (.error err) ↔
      coercion δ (toNumeric r.options a) h final (.error err) ∨
      ∃ h₁ x, coercion δ (toNumeric r.options a) h h₁ (.ok x) ∧
        (coercion δ (toNumeric r.options b) h₁ final (.error err) ∨
          ∃ h₂ y, coercion δ (toNumeric r.options b) h₁ h₂ (.ok y) ∧
            arithmetic r x op y h₂ final (.error err)) := by
  simp only [numeric,followed_error]

theorem addition_error :
    Runs δ h (binaryResult r a .add b) final (.error err) ↔
      coercion δ (toPrimitive r.options a) h final (.error err) ∨
      ∃ h₁ x, coercion δ (toPrimitive r.options a) h h₁ (.ok x) ∧
        (coercion δ (toPrimitive r.options b) h₁ final (.error err) ∨
          ∃ h₂ y, coercion δ (toPrimitive r.options b) h₁ h₂ (.ok y) ∧
            addPrimitives δ r x y h₂ final (.error err)) := by
  change run δ _ h final _ ↔ _
  simp only [run_result,applyOperator,ite_true,followed_error]

end Ecma262.Runtime.OperatorsAudit
