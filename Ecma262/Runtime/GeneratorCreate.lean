module

public import Ecma262.Runtime.Methods

@[expose] public section

namespace Ecma262.Runtime

/-- Every generator function has its own fresh prototype object. The
new object has no own constructor property and the function remains
non-constructible. The two function kinds differ in the intrinsic
object from which the new prototype inherits. -/
def setGeneratorPrototype (r : Realm) (fn : ObjectId) (asynchronous : Bool) :
    Program Unit := do
  let proto ← ordinaryObjectCreate (some (r.generatorProto asynchronous))
  definePropertyOrThrow fn (key "prototype")
    ⟨.data (some (.object proto)) (some true),some false,some false⟩

def createGeneratorClosure (r : Realm) (tree : OrdinaryFunctionSyntax)
    (env : EnvId) (privateEnv : Option PrivateEnv) : Program ObjectId :=
  ordinaryFunctionCreate (r.generatorFunctionProto tree.asynchronous)
    tree.source tree.params tree.body tree.strict false env privateEnv
    tree.asynchronous (some tree.path) tree.sourceFlags

def nameGeneratorClosure (r : Realm) (fn : ObjectId) (name : Key ⊕ PrivateName)
    (asynchronous : Bool) : Program Unit := do
  setFunctionName fn name
  setGeneratorPrototype r fn asynchronous

/-- InstantiateGeneratorDeclaration and InstantiateAsyncGeneratorDeclaration.
The synthetic export binding *default* is distinct from the function's
observable name "default". -/
def instantiateGeneratorDeclaration (tree : OrdinaryFunctionSyntax) (binding : Option JSString)
    (env : EnvId) (privateEnv : Option PrivateEnv) : Program ObjectId := do
  let r := (← currentContext).realm
  let fn ← createGeneratorClosure r tree env privateEnv
  nameGeneratorClosure r fn (.inl (.str (binding.getD (lit "default")))) tree.asynchronous
  return fn

/-- InstantiateGeneratorFunctionExpression and its async variant. Only an
explicitly named expression gets a private declarative scope for recursion.
The binding is initialized after creating the prototype object. -/
def instantiateGeneratorFunctionExpression (tree : OrdinaryFunctionSyntax)
    (binding : Option JSString) (inferred : Option (Key ⊕ PrivateName) := none) :
    Program Value := do
  if binding.isSome && inferred.isSome then return ← required none
  let ctx ← currentContext
  let outer ← required ctx.lexical
  let (scope,name) ← match binding with
    | none => pure (outer,inferred.getD (.inl (.str JSString.empty)))
    | some id => do
      let env ← newEnv (.declarative (.create (some outer)))
      createBinding env id (.immutableBinding false)
      pure (env,.inl (.str id))
  let fn ← createGeneratorClosure ctx.realm tree scope ctx.privateEnv
  nameGeneratorClosure ctx.realm fn name tree.asynchronous
  if let some id := binding then initializeBinding scope id (.object fn)
  return .object fn

/-- Evaluation of a computed key can run arbitrary user code. Capture
the active environments after that evaluation. The closure receives its
home object before its name and prototype, and is published last. -/
def generatorMethodDefinitionEvaluation (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home : ObjectId) (enumerable : Bool) : Program MethodResult := do
  let propertyKey ← name.evaluate
  let ctx ← currentContext
  let env ← required ctx.lexical
  let fn ← createGeneratorClosure ctx.realm tree env ctx.privateEnv
  makeMethod fn home
  nameGeneratorClosure ctx.realm fn propertyKey tree.asynchronous
  defineMethodProperty home propertyKey fn enumerable

def defineObjectLiteralGeneratorMethod (tree : OrdinaryFunctionSyntax) (name : LiteralName)
    (home : ObjectId) : Program Unit := do
  let .none ← generatorMethodDefinitionEvaluation tree (.property name) home true | required none
  return ()

end Ecma262.Runtime
