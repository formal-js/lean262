module

public import Ecma262.Runtime.CallableAuditConcise

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {slots : FunctionSlots} {args : List Value} {id : EnvId} {body : Statement}
  {result : Outcome Value}

/-- EvaluateBody's handling of the completion is performed before
unwinding the callee's context. -/
def finish (body : Statement) : Program Value := do
  match ← body with
  | .normal _ => return .undefined
  | .returnValue v => return v
  | .throw v => .fail (.thrown v)
  | _ => required none

private theorem concise (shape : Concise slots) (home : Realm) (fn : ObjectId)
    (body : Statement) (args : List Value) :
    evaluateFunctionBody home fn slots (code body) args =
      Program.bind (functionDeclarationInstantiation home fn slots (code body) args)
        (fun _ => finish body) := by
  simp only [evaluateFunctionBody,shape.field,shape.sync,shape.symbol,shape.width]
  rfl

private theorem inner {out : Outcome Value} (shape : Concise slots) :
    Runs δ (frame h home fn slots id) (evaluateFunctionBody home fn slots (code body) args) f out ↔
      ∃ it, h.objects it = none ∧ h.generators it = none ∧
        Runs δ (afterSetup h home fn slots args id it) (finish body) f out := by
  rw [concise shape,Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,work,last⟩
    obtain ⟨it,free,fresh,rfl,rfl⟩ := (instantiate shape).mp work
    exact ⟨it,free,fresh,last⟩
  rintro ⟨it,free,fresh,last⟩
  exact ⟨_,_,(instantiate shape).mpr ⟨it,free,fresh,rfl,rfl⟩,last⟩

private theorem guarded (shape : Concise slots) :
    Runs δ (frame h home fn slots id)
      (exposeThrow home (evaluateFunctionBody home fn slots (code body) args)) f result ↔
      ∃ it, h.objects it = none ∧ h.generators it = none ∧
        Runs δ (afterSetup h home fn slots args id it) (exposeThrow home (finish body)) f result := by
  cases result with
  | ok => simp only [BufferConstructors.exposed_ok,inner shape]
  | error err =>
    simp only [CollectionAbrupt.expose_error,inner shape]
    constructor
    · rintro ⟨last,raw,⟨it,free,fresh,ran⟩,post⟩
      exact ⟨it,free,fresh,last,raw,ran,post⟩
    rintro ⟨it,free,fresh,last,raw,ran,post⟩
    exact ⟨last,raw,⟨it,free,fresh,ran⟩,post⟩

/-- Complete invocation semantics for arbitrary compiled, synchronous,
strict, parameterless concise arrows. The user-supplied body is run in
its callee environment and can have arbitrary effects, including throws.
There is no effect-bound hypothesis in this statement. -/
def ExecutesBody (δ : Dispatch) (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (body : Statement) (f : Heap) (out : Outcome Value) : Prop :=
  ∃ id it last, h.envs id = none ∧ h.objects it = none ∧ h.generators it = none ∧
    Runs δ (afterSetup h home fn slots args id it) (exposeThrow home (finish body)) last out ∧
    f = {last with contexts := h.contexts}

theorem ordinary_call (shape : Concise slots) :
    Runs δ h (ordinaryCall home fn slots (code body) recv args) f result ↔
      ExecutesBody δ h home fn slots args body f result := by
  have nobind (ctx : ExecutionContext) : ordinaryCallBindThis ctx slots.thisMode recv = .done () := by
    rw [shape.lexical];rfl
  constructor
  · intro exec
    cases exec with
    | step newEnv rest =>
      obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence newEnv
      simp only [Program.bind,shape.ordinary,Bool.false_eq_true,↓reduceIte,
        nobind] at rest
      obtain ⟨last,doBody,back⟩ := GlobalAudit.restored.mp rest
      obtain ⟨it,unused,free,actual⟩ :=
        (guarded (h := h) (id := id) (args := args) (body := body) (home := home) (fn := fn) shape).mp doBody
      exact ⟨id,it,last,fresh,unused,free,actual,back⟩
  rintro ⟨id,it,last,fresh,unused,free,actual,rfl⟩
  refine .step (.newEnv fresh) ?_
  simp only [Program.bind,shape.ordinary,Bool.false_eq_true,↓reduceIte,
    nobind]
  apply GlobalAudit.restored.mpr
  exact ⟨last,(guarded (h := h) (id := id) (args := args) (body := body) (home := home) (fn := fn) shape).mpr ⟨it,unused,free,actual⟩,rfl⟩

theorem invoked (shape : Concise slots) (found : h.objects fn = some c)
    (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code body)) :
    Runs D h (invoke fn (.call recv args)) f result ↔
      ExecutesBody D h home fn slots args body f result := by
  rw [StringInstances.invoke_iff found (Callable.call_dispatch tag realm compiled _ _ _)]
  exact ordinary_call shape

end Ecma262.Runtime.CallableAudit
