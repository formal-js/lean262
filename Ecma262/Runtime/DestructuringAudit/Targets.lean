module

public import Ecma262.Runtime.Destructuring.Evaluation
public import Ecma262.Runtime.ArgumentAudit.Spread
public import Ecma262.Runtime.ReferenceRecords

@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit

open ReferenceRecords ArgumentAudit

variable {δ : Dispatch} {r : Realm} {strict : Bool} {env : Option EnvId}

def lookup (δ : Dispatch) (strict : Bool) (start : Option EnvId) (name : JSString) :
    Effect Reference := fun h final out =>
  ∃ ctx id, h.contexts.head? = some ctx ∧ (start <|> ctx.lexical) = some id ∧
    EnvironmentRecords.Lookup δ ctx.realm name strict h (some id) final out

theorem run_resolve (name : JSString) :
    run δ (resolveBinding name strict env) = lookup δ strict env name := by
  funext h final out
  exact propext EnvironmentRecords.resolve_iff

/-- InitializeBoundName operates directly on a supplied Environment.
For the undefined-environment branch it instead resolves the name in
the running context and performs PutValue. -/
theorem initialize_name (name : JSString) (value : Value) :
    run δ (initializeBoundName r strict name value env) =
      match env with
      | some id => run δ (initializeBinding id name value)
      | none => followed (lookup δ strict none name) fun ref => put δ r (.ref ref) value := by
  cases env
  · simp only [initializeBoundName,Bind.bind,run_bind,run_resolve,run_put]
  · rfl

def target (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId) :
    PatternTarget → Effect (Option Operand)
  | .bindingName n => followed (lookup δ strict env n) fun ref => success (some (.ref ref))
  | .expression x _ => followed (run δ x) fun lhs => success (some lhs)
  | .binding _ | .assignment _ => success none

/-- Nested patterns do not resolve an LHS until the value is ready.
For a simple target the reference computed earlier is used unchanged. -/
def assign (δ : Dispatch) (r : Realm) (env : Option EnvId) (t : PatternTarget)
    (lhs : Option Operand) (value : Value) : Effect Unit :=
  match t, lhs with
  | .binding p, _ => run δ (p.initialize value env)
  | .assignment p, _ => run δ (p.assign value)
  | .expression _ _, some ref => put δ r ref value
  | .bindingName _, some (.ref ref) =>
    if env.isSome then initBinding δ ref value else put δ r (.ref ref) value
  | _, _ => unavailable

def initial (δ : Dispatch) (r : Realm) (e : PatternElement) (value : Value) : Effect Value :=
  if value = .undefined then
    match e.init, e.target.assignedName with
    | some (.anonymous _ named), some n => run δ (named n)
    | some (.anonymous x _), none | some (.expression x), _ => evaluateValue δ r x
    | none, _ => success value
  else success value

theorem run_prepare (t : PatternTarget) :
    run δ (Destructuring.prepare r strict env t) = target δ r strict env t := by
  cases t <;> simp only [Destructuring.prepare,target,Bind.bind,pure,run_bind,run_resolve,run_done]

theorem run_store (t : PatternTarget) (lhs : Option Operand) (v : Value) :
    run δ (Destructuring.store r env t lhs v) = assign δ r env t lhs v := by
  rcases lhs with _|(_|_) <;> cases t <;>
    first | rfl | exact run_missing | exact run_put _ _ | skip
  all_goals simp only [Destructuring.store,assign,run_if,run_put,run_initialize]

theorem run_default (e : PatternElement) (value : Value) :
    run δ (Destructuring.defaultValue r e value) = initial δ r e value := by
  unfold Destructuring.defaultValue initial
  split
  · rcases e.init with _|(_|_) <;> cases e.target.assignedName <;>
      first | exact run_done _ | rfl | exact run_eval _
  · exact run_done _

def receive (δ : Dispatch) (r : Realm) (env : Option EnvId) (e : PatternElement)
    (lhs : Option Operand) (v : Value) : Effect Unit :=
  followed (initial δ r e v) fun value => assign δ r env e.target lhs value

theorem run_receive (e : PatternElement) (lhs : Option Operand) (v : Value) :
    run δ (do Destructuring.store r env e.target lhs (← Destructuring.defaultValue r e v)) =
      receive δ r env e lhs v := by
  simp only [receive,Bind.bind,run_bind,run_default,run_store]

theorem assignment_expression (p : AssignmentPatternCode) (rhs : Evaluation) :
    run δ (Destructuring.assignmentEvaluation r p rhs) =
      followed (evaluateValue δ r rhs) fun v =>
        followed (run δ (p.assign v)) fun _ => success (.value v) := by
  simp only [Destructuring.assignmentEvaluation,Bind.bind,pure,run_bind,run_done,run_eval]

end Ecma262.Runtime.DestructuringAudit
