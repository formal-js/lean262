module

public import Ecma262.Runtime.SimpleAudit.Suspension
public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ReferenceRecords
open Interfaces (prepareAwait split_await)

/-- A simple statement's children carry just an expression translation
or the actual StringValue of the optional label. -/
inductive Code where
  | empty
  | expression (e : Syntax.Expr)
  | debugger
  | jump (cont : Bool) (target : Option JSString)
  | returning (e : Option Syntax.Expr)

def asyncMode (ρ : Env) := ρ .Yield && ρ .Await

def Code.program (ρ : Env) : Code → ScriptBody
  | .empty => {code := .empty}
  | .expression e => {code := .expression e.code}
  | .debugger => {code := .debugger}
  | .jump true target => {code := .continue target, freeContinue := target.isNone}
  | .jump false target => {code := .break target, freeBreak := target.isNone}
  | .returning none => {code := .returnEmpty}
  | .returning (some e) => {code := if asyncMode ρ then .returnAwait e.code else .return e.code}

def debug (δ : Dispatch) : Effect Completion := fun h final out =>
  ∃ c, Runs δ h δ.host.debugAction final (.ok c) ∧ out = .ok c

def returning (δ : Dispatch) (r : Realm) (asyncMode : Bool) (v : Value) : Effect Completion :=
  if asyncMode then followed (run δ (await r v)) (fun x => success (.returnValue x))
  else success (.returnValue v)

def Code.effect (δ : Dispatch) (r : Realm) (ρ : Env) : Code → Effect Completion
  | .empty => success (.normal none)
  | .expression e => followed (evaluateValue δ r (e.eval r)) fun v => success (.normal (some v))
  | .debugger => debug δ
  | .jump true target => success (.continueLoop none target)
  | .jump false target => success (.breakLoop none target)
  | .returning none => success (.returnValue .undefined)
  | .returning (some e) => followed (evaluateValue δ r (e.eval r)) (SimpleAudit.returning δ r (asyncMode ρ))

variable {δ : Dispatch} {r : Realm} {ρ : Env} {h mid final : Heap} {out : Outcome Completion}
    {e : Syntax.Expr} {v : Value} {point : SuspensionPoint}
    {resume : Outcome Value → Statement}

private def DebugResult (δ : Dispatch) : {α : Type} → Command α → Effect α
  | _, .debugAction => debug δ
  | _, _ => fun _ _ _ => True

private theorem debug_result (act : Executes δ h cmd final result) :
    DebugResult δ cmd h final result := by
  cases act <;> try exact True.intro
  case debugAction action => exact ⟨_,action,rfl⟩

theorem run_debug : run δ (Program.issue .debugAction) = debug δ := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact debug_result cmd
  · rintro ⟨_,run,rfl⟩
    exact .step (.debugAction run) .done

theorem inactive (disabled : δ.host.debugAction = .done (.normal none)) :
    debug δ = success (.normal none) := by
  funext h final out
  simp [debug,disabled,EnvironmentRecords.finish_iff,success,Program.done]; grind

theorem run_code (code : Code) :
    run δ ((code.program ρ).run r) = code.effect δ r ρ := by
  rcases code with _|e|_|(_|_)|(_|e)
  · exact run_done _
  · simp only [Code.program,ScriptBody.run,IR.Stmt.denote,IR.Expr.denote_code,Code.effect,
      expressionStatement,Bind.bind,pure,run_bind,run_eval,run_done]
  · exact run_debug
  · exact run_done _
  · exact run_done _
  · exact run_done _
  · cases flag : asyncMode ρ <;>
      simp only [Code.program,ScriptBody.run,IR.Stmt.denote,Code.effect,returnStatement,Bind.bind,
        pure,run_bind,IR.Expr.denote_code,run_eval,run_done,flag,Bool.false_eq_true,ite_false,
        ite_true] <;> rfl

theorem run_iff (code : Code) :
    Runs δ h ((code.program ρ).run r) final out ↔ code.effect δ r ρ h final out := by
  rw [← run_code]
  rfl

theorem expression_iff :
    Runs δ h (expressionStatement r (e.eval r)) final out ↔
      (∃ v, evaluateValue δ r (e.eval r) h final (.ok v) ∧ out = .ok (.normal (some v))) ∨
      (∃ error, evaluateValue δ r (e.eval r) h final (.error error) ∧ out = .error error) := by
  rw [show expressionStatement r (e.eval r) = ((Code.expression e).program (fun _ => false)).run r from rfl,
    run_iff]
  simp only [Code.effect,followed,success]
  apply or_congr_left
  constructor
  · rintro ⟨_,_,first,rfl,last⟩
    exact ⟨_,first,last⟩
  · rintro ⟨_,first,last⟩
    exact ⟨_,_,first,rfl,last⟩

private def NotSuspension : {α : Type} → Command α → Prop
  | _, .suspendAt _ => False
  | _, _ => True

private theorem not_suspension (exec : Executes δ h op final result) : NotSuspension op := by
  cases exec <;> exact True.intro

private theorem no_step {i : Nat} : ¬ Runs δ h (Program.issue (.suspendAt i)) final answer := by
  intro proof
  cases proof with | step cmd _ => exact False.elim (not_suspension cmd)

theorem await_run :
    Runs δ h (await r v) final result ↔
      ∃ error, Runs δ h (prepareAwait r v) final (.error error) ∧ result = .error error := by
  rw [split_await,Conventions.question_iff]
  simp only [no_step,and_false,exists_false,false_or]

/-- A valued return from an async generator can finish immediately
only by an abrupt evaluation, GetValue or preparation for Await. -/
theorem async_run :
    Runs δ h (returnStatement r (some (e.eval r)) (some (await r))) final out ↔
      (∃ error, evaluateValue δ r (e.eval r) h final (.error error) ∧ out = .error error) ∨
      ∃ mid v error, evaluateValue δ r (e.eval r) h mid (.ok v) ∧
        Runs δ mid (prepareAwait r v) final (.error error) ∧ out = .error error := by
  simp only [returnStatement,Bind.bind,Conventions.question_iff,await_run]
  constructor
  · rintro (⟨mid,v,first,(⟨_,_,⟨_,_,bad⟩,_⟩|⟨_,⟨_,prep,eq⟩,last⟩)⟩|failed)
    · contradiction
    · cases eq
      rw [← run_eval]
      exact .inr ⟨mid,v,_,first,prep,last⟩
    · left
      rw [← run_eval]
      exact failed
  · rw [← run_eval]
    rintro (failed|⟨_,_,_,first,prep,last⟩)
    · exact .inr failed
    · exact .inl ⟨_,_,first,.inr ⟨_,⟨_,prep,rfl⟩,last⟩⟩

def returnValue (v : Value) : Statement := .done (.returnValue v)

def resumed (answer : Outcome Value) : Statement :=
  Program.bind (.endWith answer) returnValue

theorem resume_ok (v : Value) : resumed (.ok v) = .done (.returnValue v) := rfl

theorem resume_error (error : Abrupt) : resumed (.error error) = .fail error := rfl

private theorem await_point {i : Nat} :
    Suspends δ h (Program.bind (Program.issue (.suspendAt i)) returnValue) final point resume ↔
      final = h ∧ point = .awaitAt i ∧ resume = resumed := by
  constructor
  · intro proof
    cases proof with
    | here => exact ⟨rfl,rfl,rfl⟩
    | step cmd _ => exact False.elim (not_suspension cmd)
  · rintro ⟨rfl,rfl,rfl⟩
    exact .here

def awaitReturn (r : Realm) (v : Value) : Statement := Program.bind (await r v) returnValue

/-- Every possible first suspension, separating a suspension of the
operand, a suspension while obtaining the promise, and the newly
installed await reaction. The continuation is part of each conclusion. -/
theorem async_suspend :
    Suspends δ h (returnStatement r (some (e.eval r)) (some (await r))) final point resume ↔
    (∃ next, Suspends δ h (evalValue r (e.eval r)) final point next ∧
      resume = extend (awaitReturn r) next) ∨
    (∃ mid v, evaluateValue δ r (e.eval r) h mid (.ok v) ∧
      ((∃ next, Suspends δ mid (prepareAwait r v) final point next ∧
        resume = extend (fun i => Program.bind (Program.issue (.suspendAt i)) returnValue) next) ∨
       (∃ i, Runs δ mid (prepareAwait r v) final (.ok i) ∧ point = .awaitAt i ∧ resume = resumed))) := by
  change Suspends δ h (Program.bind (evalValue r (e.eval r)) (awaitReturn r)) final point resume ↔ _
  rw [suspension_iff]
  apply or_congr_right
  apply exists_congr
  intro mid
  apply exists_congr
  intro v
  rw [← run_eval,awaitReturn,split_await,Program.bind_assoc,suspension_iff]
  simp only [await_point]
  constructor
  · rintro ⟨first,(sleep|⟨_,_,prep,rfl,last⟩)⟩
    · exact ⟨first,.inl sleep⟩
    · exact ⟨first,.inr ⟨_,prep,last⟩⟩
  · rintro ⟨first,(sleep|⟨_,prep,last⟩)⟩
    · exact ⟨first,.inl sleep⟩
    · exact ⟨first,.inr ⟨_,_,prep,rfl,last⟩⟩

end Ecma262.Runtime.SimpleAudit
