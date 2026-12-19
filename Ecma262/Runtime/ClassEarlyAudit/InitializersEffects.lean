module

public import Ecma262.Runtime.ClassEarlyAudit.InitializersPrefix
public import Ecma262.Runtime.ClassAudit.Closure
public import Ecma262.Runtime.AsyncFunctionAuditExecution
public import Ecma262.Runtime.JSONEvaluation
public import Ecma262.Runtime.SourceSuccess.Validation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassEarlyAudit.Initializers
open Runner
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h live final : Heap} {fn recv : ObjectId}

open JSON.LiteralEvaluation (operand read_operand bind_done)

variable {r : Realm} {slots : FunctionSlots} {ps : List Parameter} {name : Key ⊕ PrivateName}

/-- Absence of *normal*, uninterrupted completion. This does not rule
out abrupt completion during evaluation of an operand or conversion. -/
def Blocked (p : Program Value) :=
  ∀ {δ : Dispatch} {h f : Heap} {v : Value}, ¬ Runs δ h p f (.ok v)

theorem after {step : Value → Program Value} (a : Program Value)
    (b : ∀ x, Blocked (step x)) : Blocked (Program.bind a step) := by
  intro δ h f v run
  obtain ⟨_,x,_,rest⟩ := SourceSuccess.bind_ok run
  exact b x rest

theorem blocked_await (r : Realm) (e : Evaluation) :
    Blocked (do await r (← evalValue r e)) :=
  after _ (fun v => ArrayFromAsync.no_normal_await v)

private def direct : {α : Type} → Command α → Prop
  | _, .yieldValue _ | _, .suspendAt _ => False
  | _, _ => True

private theorem directCommand {cmd : Command α} {out : Outcome α}
    (run : Executes δ h cmd final out) : direct cmd := by
  cases run <;> exact True.intro

theorem blocked_yieldOp (r : Realm) (v : Value) : Blocked (yieldOp r v) := by
  intro δ h f w run
  obtain ⟨_,_,_,rest⟩ := SourceSuccess.bind_ok run
  unfold yieldForKind at rest
  split at rest
  · obtain ⟨_,_,bad,_⟩ := SourceSuccess.bind_ok rest
    exact ArrayFromAsync.no_normal_await v bad
  · obtain ⟨_,_,_,bad⟩ := SourceSuccess.bind_ok rest
    cases bad with | step cmd => exact directCommand cmd

theorem blocked_yield (r : Realm) (e : Option Evaluation) :
    Blocked (evaluateYield r e false) := by
  cases e with
  | none => exact blocked_yieldOp r .undefined
  | some arg => exact after (evalValue r arg) (blocked_yieldOp r)

/-- Only NamedEvaluation and the evaluation of the initializer enter the
field code: an initializer without NamedEvaluation that evaluates as the
value `p` makes the field function return `p`. -/
theorem fieldBody (field : slots.fieldInitializerName = some name) {rhs : Syntax.Expr}
    (unnamed : rhs.named r = none) {p : Program Value} (same : rhs.eval r = operand p)
    (args : List Value) :
    evaluateFunctionBody r fn slots (ClassAudit.fieldCode r ps name rhs) args = p := by
  have read : evaluateClassFieldInitializer r name rhs = p := by
    rw [evaluateClassFieldInitializer,unnamed]
    change evalValue r (rhs.eval r) = p
    rw [same,read_operand]
  simp only [evaluateFunctionBody,field,Option.isSome_some,ite_true,ClassAudit.fieldCode,
    read,Bind.bind,pure,Program.bind_assoc]
  exact bind_done p

theorem fieldCall (field : slots.fieldInitializerName = some name)
    (ordinary : slots.classConstructor = false) {rhs : Syntax.Expr} (unnamed : rhs.named r = none)
    {p : Program Value} (same : rhs.eval r = operand p) (no : Blocked p)
    (receiver : Value) (args : List Value) :
    Blocked (ordinaryCall r fn slots (ClassAudit.fieldCode r ps name rhs) receiver args) := by
  intro δ h f v run
  simp only [ordinaryCall,ordinary,Bool.false_eq_true,ite_false,fieldBody field unnamed same] at run
  obtain ⟨_,_,_,inside⟩ := SourceSuccess.bind_ok run
  obtain ⟨_,start,_⟩ := AsyncFunctionAudit.entered_iff.mp inside
  obtain ⟨_,_,_,bad⟩ := SourceSuccess.bind_ok start
  exact no bad

end Ecma262.Runtime.ClassEarlyAudit.Initializers
