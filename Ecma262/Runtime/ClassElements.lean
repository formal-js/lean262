module

public import Ecma262.Runtime.Methods
public import Ecma262.Runtime.Resources

@[expose] public section

namespace Ecma262.Runtime

structure ClassStaticBlockDefinition where
  bodyFunction : ObjectId

/-- Both kinds of synthetic class function have empty source text and an
empty parameter list. They are strict, bind their own this, capture the
class environments and use the declaring element's template site. -/
def classElementClosure (home : ObjectId) (body : Grammar.Node) (path : List Nat)
    (sourceFlags : SourceFlags := {}) :
    Program ObjectId := do
  let ctx ← currentContext
  let env ← required ctx.lexical
  let closure ← ordinaryFunctionCreate ctx.realm.functionProto [] emptyMethodParams body
    true false env ctx.privateEnv false (some path) sourceFlags
  makeMethod closure home
  return closure

def setClassFieldInitializerName (fn : ObjectId) (name : Key ⊕ PrivateName) : Program Unit := do
  let cell ← read fn
  let .function slots := cell.flavor | required none
  write fn {cell with flavor := .function {slots with fieldInitializerName := some name}}

/-- A computed field name is evaluated exactly once at definition time.
The initializer remains unevaluated until DefineField calls its closure. -/
def classFieldDefinitionEvaluation (home : ObjectId) (name : Program (Key ⊕ PrivateName))
    (initializer : Option Grammar.Node) (path : List Nat)
    (sourceFlags : SourceFlags := {}) : Program ClassFieldDefinition := do
  let key ← name
  let some body := initializer | return ⟨key,none⟩
  let fn ← classElementClosure home body path sourceFlags
  setClassFieldInitializerName fn key
  return ⟨key,some fn⟩

def classStaticBlockDefinitionEvaluation (home : ObjectId) (body : Grammar.Node)
    (path : List Nat)
    (sourceFlags : SourceFlags := {}) : Program ClassStaticBlockDefinition := do
  return ⟨← classElementClosure home body path sourceFlags⟩

/-- The caller supplies FunctionDeclarationInstantiation for the synthetic
function with the empty argument list. Disposal receives the body's actual
completion, including any throw requiring suppression. -/
def evaluateClassStaticBlockBody (r : Realm) (instantiate : Program Unit) (body : Statement) :
    Program Value := do
  instantiate
  let result ← completed r body
  let env ← required (← currentContext).lexical
  match ← disposeResources r (← resourcesOf env) result with
  | .normal _ => return .undefined
  | .throw err => .fail (.thrown err)
  | _ => required none

/-- The class definition sets SourceText and performs MakeConstructor on
the returned built-in, just as it does for an explicit constructor. -/
def createDefaultClassConstructor (r : Realm) (name : Key ⊕ PrivateName)
    (parent : ObjectId) : Program ObjectId :=
  let key := match name with
    | .inl k => k
    | .inr p => Key.str p.description
  createBuiltinFunction r .defaultClassConstructor 0 key (proto := some (some parent))

/-- The default constructor uses the active function's current prototype.
A derived constructor forwards the original argument List directly, so
neither array creation nor iteration is observable here. -/
def defaultClassConstructor (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (args : List Value) : Program ObjectId := do
  let some newTarget := nt | .raise .typeError
  let result ← match (← read ctor).constructorKind with
    | .derived => do
      let some parent ← invoke ctor .getProto | .raise .typeError
      unless ← isConstructor (.object parent) do return ← .raise .typeError
      construct parent args (some newTarget)
    | .base => ordinaryCreateFromConstructor r newTarget Realm.objectProto
  initializeInstanceElements r result ctor
  return result

end Ecma262.Runtime
