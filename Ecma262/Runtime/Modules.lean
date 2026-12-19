module

public import Ecma262.Grammar.ModuleSyntax
public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.JSONParse
public import Ecma262.Runtime.ModuleNamespace
public import Ecma262.Runtime.ModuleLink
public import Ecma262.Runtime.ModuleEval

@[expose] public section

namespace Ecma262.Runtime
open Grammar

namespace ModuleBody
open ScriptSyntax

def cfg (r : Realm) : Config := {strict := true, moduleGoal := true, annexB := r.browser}

def containsAwait (tree : Node) : Bool := containsSymbol tree (.terminal "await")

def items (tree : Node) : List Node :=
  tree.fold fun n children => match n.symbol with
    | some .Module | some .ModuleBody | some .ModuleItemList => children.flatten
    | some .ModuleItem => n.children
    | _ => []

def item (r : Realm) (index : Nat) (node : Node) (opts : Options := {}) :
    Syntax.Translation ScriptBody := do
  let statement := fun tree => do
    let .body body ← translateBody r (cfg r) opts tree [index] | throw (.unsupported tree.symbol)
    pure body
  match node with
  | .production .ImportDeclaration .. => return {code := .empty}
  | .production .StatementListItem .. => statement node
  | .production .ExportDeclaration _ _ [_,decl@(.production .VariableStatement ..)]
  | .production .ExportDeclaration _ _ [_,decl@(.production .Declaration ..)]
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .HoistableDeclaration ..)]
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .ClassDeclaration ..)] => statement decl
  | .production .ExportDeclaration _ _ [_,_,rhs@(.production .AssignmentExpression ..),_] =>
    let .expr expr ← translateBody r (cfg r) opts rhs [index] | throw (.unsupported rhs.symbol)
    return {code := .exportDefault expr, lexical := [⟨syntheticDefault,false⟩]}
  | .production .ExportDeclaration _ _ [_,.production .NamedExports ..,_]
  | .production .ExportDeclaration _ _ (_ :: .production .ExportFromClause .. :: _) =>
    return {code := .empty}
  | _ => throw (.unsupported node.symbol)

structure Code where
  entries : ModuleSyntax
  declarations : List BlockDeclaration
  variables : List JSString
  run : Statement

def evaluation (r : Realm) (body : ScriptBody) : Statement := do
  match ← completed r (body.run r) with
  | .normal none => return .normal (some .undefined)
  | c => return c

/-- Module early errors use the grammar's declared names. A named
default export has two BoundNames but creates only one binding. -/
def validateNames (entries : ModuleSyntax) (tree : Node) : Syntax.Translation PUnit.{2} :=
  match (do
    let lexical ← lexicallyDeclaredNames tree
    let variables ← varDeclaredNames tree
    pure (entries.validNames lexical variables) : ModuleResult Bool) with
  | .ok true => .ok .unit
  | .ok false | .error .syntaxError => .error .syntaxError
  | .error .stringLimit => .error .stringLimit
  | .error (.invalidTree nt) => .error (.unsupported nt)

def compile (r : Realm) (tree : Node) (opts : Options := {}) : Syntax.Translation Code := do
  match moduleSyntax tree with
  | .error .syntaxError => throw .syntaxError
  | .error .stringLimit => throw .stringLimit
  | .error (.invalidTree nt) => throw (.unsupported nt)
  | .ok entries =>
    unless validLabelsFor (cfg r) tree do throw (labelError tree)
    let parts ← (items tree).zipIdx.mapM fun (n,i) => item r i n opts
    let body := ScriptBody.list parts
    let variables := (blockVars body).flatMap IR.VarDecl.names
    validateNames entries tree
    if body.freeBreak || body.freeContinue || containsOutsideFunction tree .SuperCall ||
        containsOutsideFunction tree .SuperProperty || containsOutsideFunction tree .NewTarget ||
        !allPrivateIdentifiersValid tree [] then throw .syntaxError
    return ⟨entries,(parts.flatMap blockDecls).map IR.BlockDecl.denote,variables,evaluation r body⟩

end ModuleBody

def parseModule (r : Realm) (source : Source) (hostDefined : Option Nat := none)
    (opts : ScriptSyntax.Options := {}) : Program ModuleId := do
  let some tree ← Program.issue (.parse (ModuleBody.cfg r) .Module [] source) | .raise .syntaxError
  unless runtimeCoversReady tree do return ← .issue (.outsideFragment tree.symbol)
  sourceLiterals r.browser tree (SourceCode.check .module (sourceFeatures r opts) tree)
  checkSource r opts .module tree
  match ModuleBody.compile r tree opts with
  | .error e => syntaxFailure e
  | .ok code =>
    Program.issue (.newModule {realm := r,hostDefined,code := .source tree code.entries (ModuleBody.containsAwait tree)})

def resolveModuleBinding (m : ModuleId) (name : JSString) : Program ResolvedBinding := do
  let .binding binding ← Program.issue (.resolveExport m name) | .raise .syntaxError
  return binding

def instantiateImport (r : Realm) (env : EnvId) (loaded : List LoadedModuleRequest)
    (entry : ImportEntry) : Program Unit := do
  let target ← required (getImportedModule loaded entry.request)
  let resolved ← match entry.importName with
    | .namespaceObject => pure (ResolvedBinding.mk target .namespaceObject)
    | .named name => resolveModuleBinding target name
  match resolved.bindingName with
  | .namespaceObject =>
    let ns ← getModuleNamespace r resolved.target
    createBinding env entry.localName (.immutableBinding true)
    initializeBinding env entry.localName (.object ns)
  | .named name => createImportBinding env entry.localName resolved.target name

def moduleDeclarations (env : EnvId) (body : ModuleBody.Code) : Program Unit := do
  let mut declared := []
  for name in body.variables do
    unless declared.contains name do
      createBinding env name (.mutableBinding false)
      initializeBinding env name .undefined
      declared := name :: declared
  for decl in body.declarations do
    match decl with
    | .lexical names constant =>
      for name in names do
        createBinding env name (if constant then .immutableBinding true else .mutableBinding false)
    | .function name make =>
      createBinding env name (.mutableBinding false)
      initializeBinding env name (.object (← make env none))

def moduleContext (r : Realm) (m : ModuleId) (env : EnvId) (templateRoot : Nat) : ExecutionContext :=
  {realm := r,origin := some (.module m),variableEnv := some env,lexical := some env,templateRoot}

/-- A failed cyclic linking attempt can leave this module's context
installed while resetting its status to unlinked. Initialization creates
a fresh environment on retry, but the parse nodes retain their identity. -/
def moduleTemplateRoot (tree : Node) (prior : Option ExecutionContext) : Program Nat :=
  if tree.contains .TemplateLiteral then
    match prior with
    | some ctx => pure ctx.templateRoot
    | none => freshTemplateRoot
  else pure 0

def initializeModuleEnvironment (m : ModuleId) (opts : ScriptSyntax.Options := {}) : Program Unit := do
  let x ← readModule m
  let .source tree entries _ := x.code | required none
  let r := x.realm
  for entry in (partitionExports entries.imports entries.exports).indirectEntries do
    let _ ← resolveModuleBinding m (← required entry.exportName)
  let env ← newEnv (.module (.create r.globalEnv))
  writeModule m {x with environment := some env}
  for imp in entries.imports do instantiateImport r env x.loaded imp
  let root ← moduleTemplateRoot tree x.context
  let ctx := moduleContext r m env root
  -- Resolving an import can create this very module's namespace.
  writeModule m {← readModule m with context := some ctx}
  match ModuleBody.compile r tree opts with
  | .error e => syntaxFailure e
  | .ok code => withContext ctx (moduleDeclarations env code)

def executeModule (m : ModuleId) (capability : Option PromiseCapability)
    (opts : ScriptSyntax.Options := {}) : Program Unit := do
  let x ← readModule m
  let .source tree _ async := x.code | required none
  let ctx ← required x.context
  let env ← required x.environment
  match ModuleBody.compile x.realm tree opts with
  | .error e => syntaxFailure e
  | .ok code =>
    match async,capability with
    | true,some cap => asyncBlockStart ctx cap code.run
    | false,none =>
      let result ← withContext ctx do
        let out ← code.run
        disposeResources x.realm (← resourcesOf env) out
      match result with
      | .normal _ => return ()
      | .throw e => .fail (.thrown e)
      | _ => required none
    | _,_ => required none

def createDefaultExportSyntheticModule (r : Realm) (value : Value) : Program ModuleId :=
  .issue (.newModule {realm := r,code := .defaultExport value})

def parseJSONModule (r : Realm) (source : JSString) : Program ModuleId := do
  let parsed ← JSON.parseJSON r source
  let m ← createDefaultExportSyntheticModule r parsed.value
  writeModule m {← readModule m with jsonSource := some source}
  return m

def syntheticNames (x : ModuleRecord) : Program (List JSString) :=
  match x.code with
  | .defaultExport _ => pure [moduleDefault]
  | .synthetic names _ => pure names
  | _ => required none

def setSyntheticModuleExport (m : ModuleId) (name : JSString) (v : Value) : Program Unit := do
  let x ← readModule m
  unless (← syntheticNames x).contains name do return ← required none
  setMutableBinding (← required x.environment) name v true

def syntheticLink (m : ModuleId) : Program Unit := do
  let x ← readModule m
  let env ← newEnv (.module (.create x.realm.globalEnv))
  writeModule m {x with environment := some env}
  for name in (← syntheticNames x) do
    createBinding env name (.mutableBinding false)
    initializeBinding env name .undefined

/-- EvaluationSteps runs in the synthetic module's realm. The caller
has been restored by the time NewPromiseCapability looks up %Promise%. -/
def syntheticEvaluate (caller : Realm) (m : ModuleId) : Program ObjectId := do
  let x ← readModule m
  let env ← required x.environment
  let task : Program Unit := match x.code with
    | .defaultExport v => setSyntheticModuleExport m moduleDefault v
    | .synthetic _ steps => Program.issue (.syntheticSteps steps m)
    | _ => required none
  let outcome ← (withContext (moduleContext x.realm m env 0) (exposeThrow x.realm task)).capture
  let cap ← newIntrinsicCapability caller
  match outcome with
  | .error e => ModuleEval.reject cap (← thrownValue x.realm e)
  | .ok () => ModuleEval.resolve cap
  return cap.promise

def linkModule (m : ModuleId) (opts : ScriptSyntax.Options := {}) : Program Unit := do
  if (← readModule m).cyclic then
    moduleLink (fun id => initializeModuleEnvironment id opts) syntheticLink m
  else syntheticLink m

def evaluateModule (r : Realm) (m : ModuleId) (opts : ScriptSyntax.Options := {}) : Program ObjectId := do
  if (← readModule m).cyclic then
    evaluateCyclicModule r (fun id cap => executeModule id cap opts) (syntheticEvaluate r) m
  else syntheticEvaluate r m

end Ecma262.Runtime
