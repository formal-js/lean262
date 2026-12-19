module

public import Ecma262.Runtime.OperatorsAudit.Bitwise
public import Ecma262.Runtime.OperatorsAudit.Grammar
public import Ecma262.Runtime.OperatorsAudit.Update

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open Grammar ReferenceRecords

set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- The result of translating this production is a value expression,
never an assignment target. Equality of effects is pointwise over *all*
initial heaps, final heaps and completions, in both directions. -/
def Translates (δ : Dispatch) (r : Realm) (tr : Syntax.Translation Syntax.Part)
    (meaning : Effect Value) : Prop :=
  ∃ expr : Syntax.Expr, tr = .ok (.expression expr) ∧ expr.target = .invalid ∧
    run δ (expr.eval r) = followed meaning (fun v => success (.value v))

variable {δ : Dispatch} {r : Realm} {e : Effect Value}

/-- A value-producing lowered expression whose evaluation runs `p`. -/
theorem translates_result (c : IR.Code) (p : Program Value)
    (meaning : c.denote r = (do return .value (← p))) (proof : run δ p = e) :
    Translates δ r (.ok (Syntax.result c)) e := by
  refine ⟨{code := c},rfl,rfl,?_⟩
  change run δ (c.denote r) = _
  rw [meaning]
  simp only [Bind.bind,pure,run_bind,run_done,proof]

theorem tokens (r : Realm) (c : Config) (legacy tail : Bool) (op : BinaryOp) :
    Syntax.production r c legacy .AssignmentOperator [.word (symbol op ++ [61])] tail =
      .ok (.word (symbol op ++ [61])) ∧
    (level op = .MultiplicativeExpression →
      Syntax.production r c legacy .MultiplicativeOperator [.word (symbol op)] tail =
        .ok (.word (symbol op))) := by
  cases op <;> exact ⟨rfl,fun _ => rfl⟩

theorem binary_production (δ : Dispatch) (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (op : BinaryOp) (y : Syntax.Expr) :
    Translates δ r (Syntax.production r c legacy (level op)
      [.expression x,.word (symbol op),.expression y] tail) (binary δ r (x.eval r) op (y.eval r)) := by
  have eq : Syntax.production r c legacy (level op)
      [.expression x,.word (symbol op),.expression y] tail =
      .ok (Syntax.result (.binary x.code op y.code)) := by cases op <;> rfl
  rw [eq]
  exact translates_result _ _ rfl (run_binary _ _ _)

def compound (δ : Dispatch) (r : Realm) (lhs : Evaluation) (web : Bool) (op : BinaryOp)
    (rhs : Evaluation) : Effect Value :=
  followed (run δ lhs) fun x =>
    if web then ReferenceRecords.failure .referenceError else
      followed (ReferenceRecords.get δ r x) fun (left,ref) =>
      followed (evaluateValue δ r rhs) fun right =>
      followed (applyOperator δ r left op right) fun value =>
      followed (put δ r ref value) fun _ => success value

theorem run_assignment (lhs : Evaluation) (web : Bool) (op : BinaryOp) (rhs : Evaluation) :
    run δ (compoundAssign r lhs web op rhs) = compound δ r lhs web op rhs := by
  simp only [run_compound,compound,run_result]

/-- Syntax errors precede execution. A web-compatible call target passes
translation and raises a ReferenceError only after evaluating the call. -/
def Checked (δ : Dispatch) (r : Realm) (reject : Bool) (tr : Syntax.Translation Syntax.Part)
    (meaning : Effect Value) : Prop :=
  if reject then tr = .error .syntaxError else Translates δ r tr meaning

private theorem checked_result (reject : Bool) (c : IR.Code) (p : Program Value)
    (meaning : c.denote r = (do return .value (← p))) (proof : run δ p = e) :
    Checked δ r reject (if reject then .error .syntaxError else .ok (Syntax.result c)) e := by
  cases reject
  · exact translates_result _ _ meaning proof
  · rfl

theorem compound_production (δ : Dispatch) (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (op : BinaryOp) (y : Syntax.Expr) :
    Checked δ r (x.target == .invalid) (Syntax.production r c legacy .AssignmentExpression
      [.expression x,.word (symbol op ++ [61]),.expression y] tail)
      (compound δ r (x.eval r) (x.target == .webCompat) op (y.eval r)) := by
  have eq : Syntax.production r c legacy .AssignmentExpression
      [.expression x,.word (symbol op ++ [61]),.expression y] tail =
      (if x.target == .invalid then .error .syntaxError else
        .ok (Syntax.result (.compoundAssign x.code (x.target == .webCompat) op y.code))) := by
    cases x with
    | mk code target => cases target <;> cases op <;> rfl
  rw [eq]
  exact checked_result _ _ _ rfl (run_assignment _ _ _ _)

def updateParts (x : Syntax.Expr) (inc post : Bool) : List Syntax.Part :=
  if post then [.expression x,.word (updateText inc)] else [.word (updateText inc),.expression x]

theorem update_production (δ : Dispatch) (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (inc post : Bool) :
    Checked δ r (x.target == .invalid) (Syntax.production r c legacy .UpdateExpression
      (updateParts x inc post) tail)
      (writeBack δ r (x.eval r) (x.target == .webCompat) inc post) := by
  have eq : Syntax.production r c legacy .UpdateExpression (updateParts x inc post) tail =
      (if x.target == .invalid then .error .syntaxError else
        .ok (Syntax.result (.update x.code (x.target == .webCompat) inc post))) := by
    cases x with
    | mk code target => cases target <;> cases inc <;> cases post <;> rfl
  rw [eq]
  exact checked_result _ _ _ rfl (run_writeBack _ _ _ _)

def rejectUnary (c : Config) (x : Syntax.Expr) : Unary → Bool
  | .delete => c.strict && (x.privateRef || x.identifier.isSome || x.oversizedIdentifier.isSome)
  | _ => false

theorem unary_production (δ : Dispatch) (r : Realm) (c : Config) (legacy tail : Bool)
    (op : Unary) (x : Syntax.Expr) :
    Checked δ r (rejectUnary c x op)
      (Syntax.production r c legacy .UnaryExpression [.word (unaryText op),.expression x] tail)
      (followed (run δ (x.eval r)) fun operand => unaryAction δ r operand op) := by
  have eq : Syntax.production r c legacy .UnaryExpression [.word (unaryText op),.expression x] tail =
      (if rejectUnary c x op then .error .syntaxError else
        .ok (Syntax.result (.unary op x.code))) := by
    cases op <;> rfl
  rw [eq]
  exact checked_result _ _ _ rfl (run_unary _ _)

/-- Compound assignments keep the updated Reference Record across
evaluation of the entire right operand and both conversions. A failure
of any of these steps excludes a subsequent PutValue. -/
theorem compound_error {h final : Heap} {lhs rhs : Evaluation} {op : BinaryOp} {err : Abrupt} :
    Runs δ h (compoundAssign r lhs false op rhs) final (.error err) ↔
      Runs δ h lhs final (.error err) ∨
      ∃ evaluated target, Runs δ h lhs evaluated (.ok target) ∧
        (ReferenceRecords.get δ r target evaluated final (.error err) ∨
         ∃ readDone left ref, ReferenceRecords.get δ r target evaluated readDone (.ok (left,ref)) ∧
           (evaluateValue δ r rhs readDone final (.error err) ∨
            ∃ rightDone right, evaluateValue δ r rhs readDone rightDone (.ok right) ∧
              (applyOperator δ r left op right rightDone final (.error err) ∨
               ∃ computed value, applyOperator δ r left op right rightDone computed (.ok value) ∧
                 put δ r ref value computed final (.error err)))) := by
  change run δ _ h final _ ↔ _
  rw [run_assignment]
  simp [compound,followed_error,success,Prod.exists,run]

/-- Unary plus is the sole arithmetic unary operator that requires a
Number. In the other cases the resulting numeric type chooses the
operation. An object conversion receives the number hint in each. -/
theorem unary_numeric (x : Evaluation) :
    run δ (unary r .plus x) =
      (followed (evaluateValue δ r x) fun v =>
       followed (coercion δ (toPrimitive r.options v .number)) fun p =>
       followed (coercion δ (numberOf r.options p)) fun n => success (.number n)) ∧
    ∀ complement : Bool, run δ (unary r (if complement then .complement else .minus) x) =
      (followed (evaluateValue δ r x) fun v =>
       followed (coercion δ (toPrimitive r.options v .number)) fun p =>
       followed (coercion δ (numericOf r.options p)) fun
       | .number n => success (.number (if complement then n.bitwiseNOT else n.unaryMinus))
       | .bigint z => success (.bigint (if complement then -z - 1 else -z))) := by
  constructor
  · simp only [run_unary,unaryAction,evaluateValue,run_coercion,toNumber,Bind.bind,coercion_bind,followed_assoc]
  · intro complement
    cases complement <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,run_unary,unaryAction,evaluateValue,
        run_coercion,numeric_hint,followed_assoc]
    all_goals rfl

end Ecma262.Runtime.OperatorsAudit
