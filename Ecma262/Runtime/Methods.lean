module

public import Ecma262.Runtime.FunctionCreate
public import Ecma262.Runtime.LiteralTypes

@[expose] public section

namespace Ecma262.Runtime

/-- Non-generator method productions. The async production has its own
function prototype, whereas both accessor productions are synchronous. -/
inductive MethodKind where
  | ordinary | asynchronous | getter | setter
  deriving DecidableEq

inductive MethodName where
  | property (name : LiteralName)
  | privateIdentifier (description : JSString)

/-- A private declaration selects the unique name of this class. A
reference inside the method body instead searches the enclosing scopes. -/
def MethodName.evaluate : MethodName → Program (Key ⊕ PrivateName)
  | .property name => do return .inl (← name.eval)
  | .privateIdentifier description => do
    let some (.scope _ names) := (← currentContext).privateEnv | required none
    let [name] := names.filter (·.description == description) | required none
    return .inr name

def emptyMethodParams : Grammar.Node :=
  .production .FormalParameters [] (fun _ => false) []

structure DefinedMethod where
  key : Key ⊕ PrivateName
  closure : ObjectId

/-- Computed keys may execute arbitrary code. Capture the environments
after evaluating the key, then install [[HomeObject]] before naming or
publishing the function. Methods never use MakeConstructor here. -/
def createMethodClosure (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home : ObjectId) (asynchronous : Bool) (proto : Option ObjectId) :
    Program DefinedMethod := do
  let propertyKey ← name.evaluate
  let ctx ← currentContext
  let env ← required ctx.lexical
  let defaultProto := if asynchronous then ctx.realm.asyncFunctionProto else ctx.realm.functionProto
  let closure ← ordinaryFunctionCreate (proto.getD defaultProto) tree.source tree.params tree.body
    tree.strict false env ctx.privateEnv asynchronous (some tree.path) tree.sourceFlags
  makeMethod closure home
  return ⟨propertyKey,closure⟩

/-- DefineMethod also supplies the class constructor closure, for which
the caller supplies the constructor parent as the explicit prototype. -/
def defineMethod (tree : OrdinaryFunctionSyntax) (name : MethodName) (home : ObjectId)
    (proto : Option ObjectId := none) : Program DefinedMethod :=
  createMethodClosure tree name home false proto

/-- Omitting the opposite field preserves a previous accessor of the
same key. Setting that field to undefined would incorrectly erase it. -/
def accessorMethodDescriptor (closure : ObjectId) (setter enumerable : Bool) : Descriptor :=
  let field := some (some closure)
  let change := if setter then Changes.accessor none field else .accessor field none
  ⟨change,some enumerable,some true⟩

abbrev MethodResult := Option (PrivateName × PrivateMethod)

def installAccessorMethod (home : ObjectId) (method : DefinedMethod)
    (setter enumerable : Bool) : Program MethodResult := do
  setFunctionName method.closure method.key (some (if setter then lit "set" else lit "get"))
  match method.key with
  | .inr n =>
    let fn := some method.closure
    let fields := if setter then PrivateMethod.accessor none fn else .accessor fn none
    return some (n,fields)
  | .inl k =>
    definePropertyOrThrow home k (accessorMethodDescriptor method.closure setter enumerable)
    return none

def installDataMethod (home : ObjectId) (method : DefinedMethod) (enumerable : Bool) :
    Program MethodResult := do
  setFunctionName method.closure method.key
  defineMethodProperty home method.key method.closure enumerable

def methodDefinitionEvaluation (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (kind : MethodKind) (home : ObjectId) (enumerable : Bool) : Program MethodResult := do
  match kind with
  | .ordinary =>
    let method ← defineMethod tree name home
    installDataMethod home method enumerable
  | .asynchronous =>
    let method ← createMethodClosure tree name home true none
    installDataMethod home method enumerable
  | .getter =>
    let method ← createMethodClosure {tree with params := emptyMethodParams} name home false none
    installAccessorMethod home method false enumerable
  | .setter =>
    let method ← createMethodClosure tree name home false none
    installAccessorMethod home method true enumerable

def defineObjectLiteralMethod (tree : OrdinaryFunctionSyntax) (name : LiteralName)
    (kind : MethodKind) (home : ObjectId) : Program Unit := do
  let .none ← methodDefinitionEvaluation tree (.property name) kind home true | required none
  return ()

end Ecma262.Runtime
