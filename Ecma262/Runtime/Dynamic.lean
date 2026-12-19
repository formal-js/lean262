module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Runtime.Script

@[expose] public section

namespace Ecma262.Runtime
open Grammar

def functionToString (recv : Value) : Program Value := do
  let .object o := recv | .raise .typeError
  let c ← read o
  let source := match c.flavor with
    | .function f => some f.sourceText
    | .builtin .defaultClassConstructor => c.builtinSourceText
    | _ => none
  if let some text := source then
    if ← Program.issue (.sourceAvailable o) then
      return .string (← buildString (text.flatMap UTF16.encode))
  unless c.callable do return ← .raise .typeError
  let initial := match c.flavor with
    | .builtin .. | .revoker .. => c.initialName
    | _ => none
  return .string (← Program.issue (.nativeText o initial))

def codeForEval : Value → Program (Option JSString)
  | .object o => Program.issue (.codeForEval o)
  | .string s => pure (some s)
  | _ => pure none

def dynamicString (r : Realm) (v : Value) : Program JSString := do
  let some s ← codeForEval v | interpret (toJSString r.options v)
  return s

def parseGoal (cfg : Config) (goal : NT) (params : List Grammar.Argument) (s : JSString) :
    Program Node := do
  let some node ← Program.issue (.parse cfg goal params (UTF16.stringToCodePoints s)) |
    .raise .syntaxError
  unless runtimeCoversReady node do return ← .issue (.outsideFragment node.symbol)
  validateLiterals cfg.annexB node
  return node

def syntaxFailure (e : Syntax.Gap) : Program α :=
  match e with
  | .syntaxError => .raise .syntaxError
  | .unsupported nt => .issue (.outsideFragment nt)
  | .stringLimit => .issue (.outsideFragment none)

def sourceFeatures (r : Realm) (opts : ScriptSyntax.Options) : SourceCode.Features :=
  {annexB := r.browser, callTargets := r.browser || opts.legacyCallTargets,
   catchVariables := r.browser || opts.legacyCatchVar}

def checkSourceResult (out : ModuleResult Unit) : Program Unit :=
  match out with
  | .ok () => .done ()
  | .error .syntaxError => .raise .syntaxError
  | .error .stringLimit => .issue (.outsideFragment none)
  | .error (.invalidTree nt) => .issue (.outsideFragment nt)

/-- A definite early error is sufficient to reject a source even if
a different early-error test is outside its mathematical domain. -/
def sourceLiterals (annexB : Bool) (tree : Node) (errors : ModuleResult Unit) : Program Unit :=
  match errors with
  | .error .syntaxError => .raise .syntaxError
  | _ => validateLiterals annexB tree

def checkSource (r : Realm) (opts : ScriptSyntax.Options) (entry : SourceCode.Entry) (tree : Node) :
    Program Unit := checkSourceResult (SourceCode.check entry (sourceFeatures r opts) tree)

def checkTranslation (t : Syntax.Translation ScriptSyntax.Piece) : Program Unit :=
  match t with
  | .ok _ => .done ()
  | .error e => syntaxFailure e

/-- AsyncFunctionBody is an unparameterized wrapper around
FunctionBody[~Yield, +Await]. Only the formal parameter goal takes the
Await flag directly in the async constructor. -/
structure DynamicGrammar where
  head : JSString
  parameterFlags : List Grammar.Argument
  bodyGoal : NT
  bodyFlags : List Grammar.Argument
  expressionGoal : NT
  fallback : Realm → ObjectId

def dynamicGrammar (asynchronous : Bool) : DynamicGrammar :=
  if asynchronous then
    ⟨lit "async function", [.off .Yield,.on .Await], .AsyncFunctionBody,
      [], .AsyncFunctionExpression, Realm.asyncFunctionProto⟩
  else
    ⟨lit "function", [.off .Yield,.off .Await], .FunctionBody,
      [.off .Yield,.off .Await], .FunctionExpression, Realm.functionProto⟩

def DynamicGrammar.source (g : DynamicGrammar) (params body : JSString) : Units :=
  g.head.val ++ (lit " anonymous(").val ++ params.val ++ [10,41,32,123] ++ body.val ++ [125]

def dynamicSource (params body : JSString) : Units :=
  (dynamicGrammar false).source params body

/-- Normal and async forms of CreateDynamicFunction. Parameter list, body,
and whole expression have independent parse goals. The final parse checks
early errors spanning both the parameters and body. -/
def createDynamicFunctionOfKind (r : Realm) (ctor : ObjectId) (newTarget : Option ObjectId)
    (asynchronous : Bool) (paramArgs : List Value) (bodyArg : Value)
    (opts : ScriptSyntax.Options := {}) : Program ObjectId := do
  let grammar := dynamicGrammar asynchronous
  let paramStrings ← paramArgs.mapM (dynamicString r)
  let bodyString ← dynamicString r bodyArg
  let joined ← buildString (List.intercalate [44] (paramStrings.map Subtype.val))
  let bodyParse ← buildString ([10] ++ bodyString.val ++ [10])
  let source ← buildString (grammar.source joined bodyParse)
  Program.issue (.ensureCompile ⟨r,paramStrings,bodyString,source,.function,paramArgs,bodyArg⟩)
  let cfg : Config := {annexB := r.browser}
  let params ← parseGoal cfg .FormalParameters grammar.parameterFlags joined
  checkSourceResult (SourceCode.checkParameterFragment (sourceFeatures r opts) params)
  checkTranslation (ScriptSyntax.translateBody r cfg opts params)
  let body ← parseGoal cfg grammar.bodyGoal grammar.bodyFlags bodyParse
  let strict := scriptIsStrict body
  checkSourceResult (SourceCode.checkTree {cfg with strict} (sourceFeatures r opts) body)
  checkTranslation (ScriptSyntax.translateBody r {cfg with strict} opts body)
  let expr ← parseGoal cfg grammar.expressionGoal [] source
  checkSourceResult (SourceCode.checkTree cfg (sourceFeatures r opts) expr)
  checkTranslation (ScriptSyntax.translateBody r cfg opts expr)
  unless allPrivateIdentifiersValid expr [] do return ← .raise .syntaxError
  let proto ← getPrototypeFromConstructor r (newTarget.getD ctor) grammar.fallback
  let fn ← ordinaryFunctionCreate proto (UTF16.stringToCodePoints source) params body
    strict false r.globalEnv none asynchronous
  setFunctionName fn (.inl (key "anonymous"))
  unless asynchronous do makeConstructor r fn
  return fn

def createDynamicFunction (r : Realm) (ctor : ObjectId) (newTarget : Option ObjectId)
    (paramArgs : List Value) (bodyArg : Value)
    (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  createDynamicFunctionOfKind r ctor newTarget false paramArgs bodyArg opts

def functionConstructor (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (args : List Value) (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  createDynamicFunction r ctor nt args.dropLast (args.getLast?.getD (.string JSString.empty)) opts

def asyncFunctionConstructor (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (args : List Value) (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  createDynamicFunctionOfKind r ctor nt true args.dropLast (args.getLast?.getD (.string JSString.empty)) opts

def privateDescriptions : PrivateEnv → List JSString
  | .root => []
  | .scope outer names => names.map PrivateName.description ++ privateDescriptions outer

def privateIdentifiersValid (tree : Node) (env : Option PrivateEnv) : Bool :=
  Grammar.allPrivateIdentifiersValid tree (privateDescriptions (env.getD .root))


def checkEvalConflicts (r : Realm) (vars lex : EnvId) (names : List JSString)
    (legacyCatch : Bool) : Program Unit := do
  if let .global g ← readEnv vars then
    if names.any (hasLexicalDeclaration g) then return ← .raise .syntaxError
  Program.repeatFrom lex fun eid => do
    if eid = vars then return .inr ()
    let e ← readEnv eid
    let skip := match e with
      | .object _ => true
      | .declarative d => d.isCatch && (r.browser || legacyCatch)
      | _ => false
    unless skip do
      for n in names do
        if ← hasBinding r e n then return ← .raise .syntaxError
    return .inl (← required e.outer)

def evalDeclarationInstantiation (r : Realm) (tree : Node) (body : BodyCode)
    (vars lex : EnvId) (privateEnv : Option PrivateEnv) (strict legacyCatch : Bool) :
    Program Unit := do
  unless strict do
    checkEvalConflicts r vars lex (body.variables.flatMap VarScoped.names) legacyCatch
  unless privateIdentifiersValid tree privateEnv do return ← .raise .syntaxError
  let mut funcs : List Nat := []
  let mut fnNames := []
  for (decl,i) in body.variables.zipIdx.reverse do
    if let .function n _ := decl then
      unless fnNames.contains n do
        if let .global g ← readEnv vars then
          unless ← canDeclareGlobalFunction g n do return ← .raise .typeError
        fnNames := n :: fnNames
        funcs := i :: funcs
  let mut declared := []
  for decl in body.variables do
    if let .binding names := decl then
      for n in names do
        unless fnNames.contains n do
          if let .global g ← readEnv vars then
            unless ← canDeclareGlobalVar g n do return ← .raise .typeError
          unless declared.contains n do declared := declared ++ [n]
  Runtime.LegacyFunctions.evalInstantiation r vars lex (fnNames ++ declared) body.legacySites (r.browser || legacyCatch)
  for binding in body.lexical do
    createBinding lex binding.name (if binding.constant then .immutableBinding true
                                   else .mutableBinding false)
  for i in funcs do
    if let some (.function n instantiate) := body.variables[i]? then
      let fn ← instantiate lex privateEnv
      let v := Value.object fn
      let env ← readEnv vars
      if let .global g := env then createGlobalFunctionBinding g n v true
      else if ← hasBinding r env n then setMutableBinding vars n v false
      else
        createBinding vars n (.mutableBinding true)
        initializeBinding vars n v
  for n in declared do
    let env ← readEnv vars
    if let .global g := env then createGlobalVarBinding g n true
    else unless ← hasBinding r env n do
      createBinding vars n (.mutableBinding true)
      initializeBinding vars n .undefined

structure EvalLocation where
  inFunction : Bool := false
  inMethod : Bool := false
  derived : Bool := false
  field : Bool := false

def evalLocation (direct : Bool) : Program EvalLocation := do
  unless direct do return {}
  let .function f := (← getThisEnvironment).2 | return {}
  let c ← read f.functionObject
  let .function slots := c.flavor | required none
  return {inFunction := true,inMethod := c.homeObject.isSome,
          derived := c.constructorKind == .derived,field := slots.fieldInitializerName.isSome}

def evalScript (r : Realm) (tree : Node) (body : BodyCode) (strict direct legacyCatch : Bool) :
    Program Value := do
  let ctx ← currentContext
  let outer := if direct then ctx.lexical else some r.globalEnv
  let lex ← newEnv (.declarative (.create outer))
  let vars ← if strict then pure lex else if direct then required ctx.variableEnv else pure r.globalEnv
  let priv := if direct then ctx.privateEnv else none
  let templateRoot ← if tree.contains .TemplateLiteral then freshTemplateRoot else pure 0
  let frame : ExecutionContext :=
    {realm := r,origin := ctx.origin,lexical := some lex,variableEnv := some vars,
     privateEnv := priv,templateRoot}
  withContext frame <| exposeThrow r do
    evalDeclarationInstantiation r tree body vars lex priv strict legacyCatch
    match ← body.run with
    | .normal result => return result.getD .undefined
    | .throw v => .fail (.thrown v)
    | _ => required none

def performEval (r : Realm) (source : Value) (strictCaller direct : Bool)
    (opts : ScriptSyntax.Options := {}) : Program Value := do
  let some text ← codeForEval source | return source
  let kind := if direct then CompilationKind.direct else .indirect
  Program.issue (.ensureCompile ⟨r,[],text,text,kind,[],source⟩)
  let loc ← evalLocation direct
  let cfg : Config := {annexB := r.browser,strict := strictCaller}
  let tree ← parseGoal cfg .Script [] text
  if tree.children.isEmpty then return .undefined
  let directContext : Option SourceCode.EvalContext :=
    if direct then some ⟨strictCaller,loc.inFunction,loc.inMethod,loc.derived,loc.field⟩ else none
  checkSource r opts (.eval directContext) tree
  let strict := strictCaller || scriptIsStrict tree
  unless validLabelsFor {cfg with strict} tree do return ← .raise .syntaxError
  match ScriptSyntax.translateBody r {cfg with strict} opts tree with
  | .error err => syntaxFailure err
  | .ok (.body body) =>
    if body.freeBreak || body.freeContinue || body.usingDecl || !body.namesValid then
      return ← .raise .syntaxError
    match ScriptSyntax.withLegacySites {cfg with strict} opts tree [] body with
    | .error err => syntaxFailure err
    | .ok code => evalScript r tree (code.denote r) strict direct opts.legacyCatchVar
  | .ok _ => Program.issue (.outsideFragment (some .Script))

end Ecma262.Runtime
