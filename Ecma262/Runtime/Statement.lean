module

public import Ecma262.Runtime.Resources

@[expose] public section

namespace Ecma262.Runtime

def emptyStatement : Statement := return .normal none
def expressionStatement (r : Realm) (expr : Evaluation) : Statement := do
  return .normal (some (← evalValue r expr))

def carry (prior : Option Value) (current : Completion) : Completion :=
  match prior with | none => current | some v => current.updateEmpty v

def sequence (items : List Statement) : Statement := do
  let mut previous := none
  for item in items do
    let c := carry previous (← item)
    let .normal v := c | return c
    previous := v
  return .normal previous

def ifStatement (r : Realm) (test : Evaluation) (yes : Statement)
    (no : Statement := emptyStatement) : Statement := do
  let x ← evalValue r test
  let selected := if x.toBoolean r.options.web then yes else no
  return (← selected).updateEmpty .undefined

def continueStatement (label : Option JSString) : Statement := return .continueLoop none label
def breakStatement (label : Option JSString) : Statement := return .breakLoop none label

def returnStatement (r : Realm) (expr : Option Evaluation) (asyncGenerator : Option AwaitOp := none) :
    Statement := do
  let some e := expr | return .returnValue .undefined
  let v ← evalValue r e
  match asyncGenerator with
  | some waitFor => return .returnValue (← waitFor v)
  | none => return .returnValue v

def throwStatement (r : Realm) (expr : Evaluation) : Statement := do
  return .throw (← evalValue r expr)

def unlabelledBreak : Completion → Completion
  | .breakLoop v none => .normal (some (v.getD .undefined))
  | c => c

abbrev Labelled := List JSString → Statement
def breakable (body : Labelled) (labels : List JSString) : Statement := do
  return unlabelledBreak (← body labels)

def labelled (label : JSString) (item : Labelled) (labels : List JSString) : Statement := do
  let out ← item (labels ++ [label])
  if let .breakLoop value (some target) := out then
    if target = label then return .normal value
  return out

def setLexicalEnvironment (env : Option EnvId) : Program Unit := do
  let ctx :: _ ← Program.issue .contexts | required none
  Program.issue (.replaceTop {ctx with lexical := env})

def finishLexicalScope (previous : ExecutionContext) (answer : Outcome α) : Program α := do
  -- Await may have resumed on a different Promise job's stack. Only
  -- restore the environment of the original frame if it is still live.
  if let ctx :: _ ← Program.issue .contexts then
    if ctx.variableEnv == previous.variableEnv then
      Program.issue (.replaceTop {ctx with lexical := previous.lexical})
  Program.endWith answer

def withLexicalEnvironment (env : EnvId) (p : Program α) : Program α := do
  let previous ← currentContext
  setLexicalEnvironment (some env)
  let answer ← p.capture
  finishLexicalScope previous answer

def withStatement (r : Realm) (expr : Evaluation) (body : Statement) : Statement := do
  let obj ← toObject r (← evalValue r expr)
  let env ← newEnv (.object ⟨obj,true,(← currentContext).lexical⟩)
  return (← withLexicalEnvironment env body).updateEmpty .undefined

abbrev InitializePattern := Value → Option EnvId → Program Unit
structure CatchParameter where
  boundNames : List JSString
  bindPattern : InitializePattern

def catchClause (param : Option CatchParameter) (body : Statement) (v : Value) : Statement := do
  let some binding := param | body
  let env ← newEnv (.declarative {Declarative.create (← currentContext).lexical with isCatch := true})
  for n in binding.boundNames do createBinding env n (.mutableBinding false)
  withLexicalEnvironment env do
    binding.bindPattern v (some env)
    body

def finallyResult (pending cleanup : Completion) :=
  match cleanup with | .normal _ => pending | _ => cleanup

def tryStatement (r : Realm) (body : Statement) (handler : Option (Value → Statement))
    (cleanup : Option Statement) : Statement := do
  let block ← completed r body
  let pending ← match block,handler with
    | .throw v,some catchBody => completed r (catchBody v)
    | _,_ => pure block
  if let some finish := cleanup then
    let out ← completed r finish
    return (finallyResult pending out).updateEmpty .undefined
  return pending.updateEmpty .undefined

inductive BlockDeclaration where
  | lexical (names : List JSString) (constant : Bool)
  | function (name : JSString) (instantiate : EnvId → Option PrivateEnv → Program ObjectId)

def blockDeclarationInstantiation (env : EnvId) (decls : List BlockDeclaration)
    (webCompat : Bool) : Program Unit := do
  let privateEnv := (← currentContext).privateEnv
  for decl in decls do
    let (names,constant) := match decl with
      | .lexical ns c => (ns,c)
      | .function name _ => ([name],false)
    for n in names do
      if constant then createBinding env n (.immutableBinding true)
      else
        let .declarative d ← readEnv env | required none
        unless webCompat && d.hasBinding n do createBinding env n (.mutableBinding false)
    if let .function name instantiate := decl then
      let fn ← instantiate env privateEnv
      let .declarative d ← readEnv env | required none
      if webCompat && ((d.bindings name).bind Binding.value).isSome then
        setMutableBinding env name (.object fn) false
      else initializeBinding env name (.object fn)

def scopeWithDisposal (r : Realm) (env : EnvId) (body : Statement)
    (waitFor : Option AwaitOp := none) : Statement :=
  withLexicalEnvironment env do
    let out ← completed r body
    disposeResources r (← resourcesOf env) out waitFor

def blockStatement (r : Realm) (decls : List BlockDeclaration) (items : List Statement)
    (legacyFunctions : Bool) (waitFor : Option AwaitOp := none) : Statement := do
  if items.isEmpty then return .normal none
  let env ← newEnv (.declarative (.create (← currentContext).lexical))
  blockDeclarationInstantiation env decls (r.browser || legacyFunctions)
  scopeWithDisposal r env (sequence items) waitFor

inductive BindingItem where
  | identifier (name : JSString) (init : Option AssignmentRhs)
  | pattern (init : Evaluation) (bindPattern : InitializePattern)

def bindingEvaluation (r : Realm) (strict : Bool) (kind : Option DisposeKind)
    (items : List BindingItem) : Program Unit := do
  for item in items do
    match item with
    | .identifier name init =>
      let ref ← resolveBinding name strict
      let value ← match init with
        | some rhs => rhs.evaluate r (some name)
        | none => pure Value.undefined
      if let some dispose := kind then
        let .binding env _ := ref.base | required none
        addDisposableResource r env value dispose
      initializeReferencedBinding ref value
    | .pattern init bindPattern =>
      let value ← evalValue r init
      bindPattern value (← currentContext).lexical

def lexicalDeclaration (r : Realm) (strict : Bool) (kind : Option DisposeKind)
    (items : List BindingItem) : Statement := do
  bindingEvaluation r strict kind items
  emptyStatement

def variableStatement (r : Realm) (strict : Bool) (items : List BindingItem) : Statement := do
  for item in items do
    match item with
    | .identifier _ none => pure ()
    | .identifier name (some init) =>
      let ref ← resolveBinding name strict
      putValue r (.ref ref) (← init.evaluate r (some name))
    | .pattern init bindPattern => bindPattern (← evalValue r init) none
  emptyStatement

theorem finally_return_overrides (r : Realm) (exception value : Value) :
    tryStatement r (.done (.throw exception)) none (some (.done (.returnValue value))) =
      .done (.returnValue value) := rfl

theorem finally_normal_preserves (r : Realm) (exception : Value) (v : Option Value) :
    tryStatement r (.done (.throw exception)) none (some (.done (.normal v))) =
      .done (.throw exception) := rfl

theorem break_carries_value (v : Value) (label : Option JSString) :
    sequence [.done (.normal (some v)),emptyStatement,breakStatement label] =
      .done (.breakLoop (some v) label) := rfl

def initializeBoundName (r : Realm) (strict : Bool) (name : JSString) (value : Value)
    (env : Option EnvId) : Program Unit := do
  if let some id := env then return ← initializeBinding id name value
  putValue r (.ref (← resolveBinding name strict)) value

end Ecma262.Runtime
