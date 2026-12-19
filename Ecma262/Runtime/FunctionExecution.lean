module

public import Ecma262.Runtime.Script
public import Ecma262.Runtime.Builtins

@[expose] public section

namespace Ecma262.Runtime

/-- The code of a function as the runtime uses it. -/
structure FunctionCode where
  params : List Parameter
  body : BodyCode

/-- The lowered code of a function: its parameters and its body as data. -/
structure FunctionCodeData where
  params : List Parameter
  body : ScriptBody

def FunctionCodeData.denote (code : FunctionCodeData) (r : Realm) : FunctionCode :=
  ⟨code.params,code.body.denote r⟩

def FunctionSlots.config (slots : FunctionSlots) (r : Realm) : Grammar.Config :=
  {strict := slots.strict, annexB := r.browser || slots.sourceFlags.annexB,
   moduleGoal := slots.sourceFlags.moduleGoal}

/-- The data lowering of a function's parameters and body. -/
def compileFunctionData (r : Realm) (slots : FunctionSlots) (opts : ScriptSyntax.Options) :
    Syntax.Translation FunctionCodeData := do
  let cfg := slots.config r
  let .params parsed ← ScriptSyntax.translateBody r cfg opts slots.params (0::slots.site.path) |
    throw (.unsupported slots.params.symbol)
  if let some name := slots.fieldInitializerName then
    let .expr rhs ← ScriptSyntax.translateBody r cfg opts slots.code (1::slots.site.path) |
      throw (.unsupported slots.code.symbol)
    return ⟨parsed,{code := .fieldInitializer name rhs}⟩
  let goals := if slots.asynchronous then [Grammar.NT.AsyncFunctionBody,.AsyncConciseBody,.AsyncGeneratorBody]
    else [.FunctionBody,.ConciseBody,.GeneratorBody,.ClassStaticBlockBody]
  unless slots.code.symbol.any goals.contains do throw (.unsupported slots.code.symbol)
  let .body body ← ScriptSyntax.translateBody r cfg opts slots.code (1::slots.site.path) |
    throw (.unsupported slots.code.symbol)
  return ⟨parsed,← ScriptSyntax.withLegacySites cfg opts slots.code (1::slots.site.path) body⟩

/-- The lowering reads a function object's slots only through its parameter
and body nodes, its configuration, its site path, its async flag and the
field name of a field initializer. The IR of nested code is therefore the
lowering of any slots that carry its nodes and these fields. -/
theorem compileFunctionData_congr (r : Realm) (opts : ScriptSyntax.Options) {s s' : FunctionSlots}
    (params : s.params = s'.params) (code : s.code = s'.code) (config : s.config r = s'.config r)
    (path : s.site.path = s'.site.path) (async : s.asynchronous = s'.asynchronous)
    (field : s.fieldInitializerName = s'.fieldInitializerName) :
    compileFunctionData r s opts = compileFunctionData r s' opts := by
  unfold compileFunctionData
  rw [params,code,config,path,async,field]

/-- The code of a function is the denotation of its data lowering. -/
def compileFunction (r : Realm) (slots : FunctionSlots) (opts : ScriptSyntax.Options) :
    Syntax.Translation FunctionCode :=
  (compileFunctionData r slots opts).map (·.denote r)

def setVariableEnvironment (env : EnvId) : Program Unit := do
  let ctx :: _ ← Program.issue .contexts | required none
  Program.issue (.replaceTop {ctx with variableEnv := some env})

def functionsToInitialize (vars : List VarScoped) : List (JSString ×
    (EnvId → Option PrivateEnv → Program ObjectId)) :=
  vars.foldr (fun d selected => match d with
    | .binding .. => selected
    | .function n make =>
      if selected.any (fun x => x.1 == n) then selected else (n,make) :: selected) []

def argumentsObjectNeeded (mode : ThisMode) (paramNames : List JSString) (expressions : Bool)
    (funcNames lexNames : List JSString) : Bool :=
  let name := lit "arguments"
  mode != .lexical && !paramNames.contains name &&
    (expressions || !(funcNames.contains name || lexNames.contains name))

def functionDeclarationInstantiation (r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (code : FunctionCode) (args : List Value) : Program Unit := do
  let names := parameterNames code.params
  let duplicates := !decide names.Nodup
  let expressions := containsExpression code.params
  let selected := functionsToInitialize code.body.variables
  let fnNames := selected.map Prod.fst
  let needsArgs := argumentsObjectNeeded slots.thisMode names expressions fnNames
    (code.body.lexical.map LexicalName.name)
  let calleeEnv ← required (← currentContext).lexical
  let env ← if slots.strict || !expressions then pure calleeEnv else do
    let e ← newEnv (.declarative (.create (some calleeEnv)))
    setLexicalEnvironment (some e)
    pure e
  for n in names do
    unless ← hasBinding r (← readEnv env) n do
      createBinding env n (.mutableBinding false)
      if duplicates then initializeBinding env n .undefined
  if needsArgs then
    let obj ← if slots.strict || !simpleParameters code.params then
        createUnmappedArgumentsObject r args
      else createMappedArgumentsObject r fn names args env
    createBinding env (lit "arguments")
      (if slots.strict then .immutableBinding false else .mutableBinding false)
    initializeBinding env (lit "arguments") (.object obj)
  let paramBindings := if needsArgs then names ++ [lit "arguments"] else names
  bindParameters r code.params args env duplicates slots.strict
  let vars ← if expressions then do
    let e ← newEnv (.declarative (.create (some env)))
    setVariableEnvironment e
    pure e
    else pure env
  let mut instantiated := if expressions then [] else paramBindings
  for n in code.body.variables.flatMap VarScoped.names do
    unless instantiated.contains n do
      instantiated := n :: instantiated
      createBinding vars n (.mutableBinding false)
      let initial ← if expressions && paramBindings.contains n && !fnNames.contains n
        then getBindingValue env n false else pure Value.undefined
      initializeBinding vars n initial
  LegacyFunctions.functionInstantiation vars names instantiated code.body.legacySites
  let lex ← if slots.strict then pure vars else newEnv (.declarative (.create (some vars)))
  setLexicalEnvironment (some lex)
  for decl in code.body.lexical do
    createBinding lex decl.name (if decl.constant then .immutableBinding true else .mutableBinding false)
  for (n,make) in selected do
    let closure ← make lex slots.privateEnv
    setMutableBinding vars n (.object closure) false

def prepareForOrdinaryCall (r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (target : Option ObjectId) : Program ExecutionContext := do
  let env ← newEnv (.function (.create fn (slots.thisMode == .lexical) slots.scope target))
  return {realm := r,function := some fn,origin := slots.origin,lexical := some env,
          templateRoot := slots.site.root,
          variableEnv := some env,privateEnv := slots.privateEnv}

def ordinaryCallBindThis (ctx : ExecutionContext) (mode : ThisMode) (thisArg : Value) :
    Program Unit := do
  if mode == .lexical then return
  let env ← required ctx.lexical
  let thisValue ← match mode,thisArg with
    | .strict,_ => pure thisArg
    | _,.undefined | _,.null => do pure (← globalRecord ctx.realm.globalEnv).getThis
    | _,_ => do pure (.object (← toObject ctx.realm thisArg))
  let _ ← bindThisValue env thisValue
  return

def evaluateFunctionStatementList (r : Realm) (body : BodyCode)
    (waitFor : Option AwaitOp := none) : Statement := do
  -- A tail call may release this frame’s execution state. Retain its own environment for disposal.
  let env ← required (← currentContext).lexical
  let result ← completed r body.run
  disposeResources r (← resourcesOf env) result waitFor

def startAsyncBody (r : Realm) (cap : PromiseCapability) (instantiate : Program Unit)
    (body : Statement) : Program Value := do
  match ← instantiate.capture with
  | .error e =>
    let _ ← call (.object cap.reject) .undefined [← thrownValue r e]
  | .ok () => asyncFunctionStart cap (completed r body)
  return .object cap.promise

def evaluateAsyncFunctionBody (r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (code : FunctionCode) (args : List Value) : Program Value := do
  let cap ← newIntrinsicCapability r
  let expression := slots.code.symbol == some .AsyncConciseBody && slots.code.children.length == 1
  let run := if expression then code.body.run
    else evaluateFunctionStatementList r code.body (some (await r))
  startAsyncBody r cap (functionDeclarationInstantiation r fn slots code args) run

def evaluateFunctionBody (r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (code : FunctionCode) (args : List Value) : Program Value := do
  if slots.fieldInitializerName.isSome then
    let .returnValue v ← code.body.run | required none
    return v
  if slots.code.symbol == some .ClassStaticBlockBody then
    return ← evaluateClassStaticBlockBody r (functionDeclarationInstantiation r fn slots code []) code.body.run
  if slots.code.symbol == some .GeneratorBody || slots.code.symbol == some .AsyncGeneratorBody then
    let waiter := if slots.asynchronous then some (await r) else none
    return ← evaluateGeneratorBody r fn slots.asynchronous (functionDeclarationInstantiation r fn slots code args)
      (evaluateFunctionStatementList r code.body waiter)
  if slots.asynchronous then return ← evaluateAsyncFunctionBody r fn slots code args
  functionDeclarationInstantiation r fn slots code args
  let result ← if slots.code.symbol == some .ConciseBody && slots.code.children.length == 1
    then code.body.run else evaluateFunctionStatementList r code.body
  match result with
  | .normal _ => return .undefined
  | .returnValue v => return v
  | .throw v => .fail (.thrown v)
  | _ => required none

def ordinaryCall (r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (code : FunctionCode) (recv : Value) (args : List Value) : Program Value := do
  let ctx ← prepareForOrdinaryCall r fn slots none
  withContext ctx <| exposeThrow r do
    if slots.classConstructor then return ← .raise .typeError
    ordinaryCallBindThis ctx slots.thisMode recv
    evaluateFunctionBody r fn slots code args

def constructorResult (initial : Option ObjectId) (env : EnvId) (value : Value) :
    Program ObjectId := do
  if let .object obj := value then return obj
  if let some obj := initial then return obj
  unless value = .undefined do return ← .raise .typeError
  let .object obj ← getThisBinding (← readEnv env) | required none
  return obj

def ordinaryConstruct (caller r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (kind : ConstructorKind) (code : FunctionCode) (args : List Value) (nt : ObjectId) :
    Program ObjectId := exposeThrow caller do
  let initial ← if kind == .base then do
    pure (some (← ordinaryCreateFromConstructor caller nt Realm.objectProto))
    else pure none
  let ctx ← prepareForOrdinaryCall r fn slots (some nt)
  let env ← required ctx.lexical
  let result ← withContext ctx <| exposeThrow r do
    if let some obj := initial then
      ordinaryCallBindThis ctx slots.thisMode (.object obj)
      initializeInstanceElements r obj fn
    evaluateFunctionBody r fn slots code args
  constructorResult initial env result

def functionBody (caller : Realm) (opts : ScriptSyntax.Options) (fn : ObjectId)
    (cell : Cell) (slots : FunctionSlots) : Method α → Option (Program α)
  | .call recv args => do
    let some r := cell.realm | none
    let code ← (compileFunction r slots opts).toOption
    return ordinaryCall r fn slots code recv args
  | .construct args nt => do
    unless cell.constructor do return ← none
    let some r := cell.realm | none
    let code ← (compileFunction r slots opts).toOption
    return ordinaryConstruct caller r fn slots cell.constructorKind code args nt
  | m => ordinaryBody fn cell m

def ecmaDispatch (initial : Realm) (opts : ScriptSyntax.Options := {}) (host : Host := {})
    (sortPolicy : Option Sort.Policy := none) : Dispatch where
  sortPolicy := sortPolicy
  eval := fun r v strict => some (performEval r v strict true opts)
  host := host
  body := fun stack o c m =>
    match c.flavor with
    | .function slots =>
      let caller := (stack.head?.map ExecutionContext.realm).getD initial
      functionBody caller opts o c slots m
    | _ => (runtimeDispatch initial host sortPolicy opts).body stack o c m

end Ecma262.Runtime
