module

public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime

theorem last_function_wins (name : JSString) (first last : EnvId → Option PrivateEnv → Program ObjectId)
    (bindings : List JSString) :
    functionsToInitialize [.function name first,.binding bindings,.function name last] =
      [(name,last)] := by simp [functionsToInitialize]

theorem no_arguments_for_lexical (ns fs ls : List JSString) (defaults : Bool) :
    argumentsObjectNeeded .lexical ns defaults fs ls = false := rfl

theorem constructor_object_wins (obj : ObjectId) (initial : Option ObjectId) (eid : EnvId) :
    constructorResult initial eid (.object obj) = .done obj := rfl

theorem base_constructor_primitive (obj : ObjectId) (eid : EnvId) (v : Value)
    (primitive : ∀ o, v ≠ .object o) :
    constructorResult (some obj) eid v = .done obj := by
  cases v <;> first | rfl | exact False.elim (primitive _ rfl)

theorem class_call_throws {h : Heap} {cell : Cell} {slots : FunctionSlots} {r : Realm}
    {fn err : ObjectId} {eid : EnvId} {code : FunctionCode}
    (found : h.objects fn = some cell) (kind : cell.flavor = .function slots)
    (realm : cell.realm = some r) (isClass : slots.classConstructor = true)
    (compiled : compileFunction r slots {} = .ok code)
    (caller : Realm) (recv : Value) (args : List Value)
    (fresh : h.envs eid = none) (free : h.objects err = none) :
    let env := Environment.function (.create fn (slots.thisMode == .lexical) slots.scope none)
    let h₁ := {h with envs := fun i => if i = eid then some env else h.envs i, envsBounded := h.envsBounded.update eid env}
    Runs (ecmaDispatch caller) h (invoke fn (.call recv args))
      (h₁.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  intro env h₁
  let ctx : ExecutionContext :=
    {realm := r,function := some fn,origin := slots.origin,templateRoot := slots.site.root,
     lexical := some eid,variableEnv := some eid,privateEnv := slots.privateEnv}
  let start := {h₁ with contexts := ctx :: h.contexts}
  let finish := start.set err (errorCell (r.errorProto (.native .typeError)))
  refine .step (.invoke found (body := ordinaryCall r fn slots code recv args) ?_ ?_) .done
  · simp [ecmaDispatch,kind,functionBody,realm,compiled,Except.toOption]
  · refine .step (.newEnv fresh) ?_
    simp only [Program.bind,isClass,↓reduceIte]
    refine withContext_restores _ h₁ finish ctx _ _ ?_
    exact Runs.expose_fault r (h' := start) (kind := .typeError) (o := err) .done free

end Ecma262.Runtime
