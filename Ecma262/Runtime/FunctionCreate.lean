module

public import Ecma262.Runtime.Errors
public import Ecma262.Runtime.Bindings

@[expose] public section

namespace Ecma262.Runtime

def setFunctionLength (fn : ObjectId) (len : Number) : Program Unit :=
  definePropertyOrThrow fn lengthKey ⟨.data (some (.number len)) (some false),some false,some true⟩

def functionName : Key ⊕ PrivateName → Program JSString
  | .inr p => return p.description
  | .inl (.str s) => return s
  | .inl (.sym sym) => do
    let some desc ← Program.issue (.description sym) | return JSString.empty
    buildString ([91] ++ desc.val ++ [93])

def setFunctionName (fn : ObjectId) (name : Key ⊕ PrivateName)
    (pre : Option JSString := none) (legacyUnprefixed : Bool := false) : Program Unit := do
  let raw ← functionName name
  let visible ← match pre with
    | some s => buildString (s.val ++ [32] ++ raw.val)
    | none => pure raw
  let c ← read fn
  match c.flavor with
  | .builtin _ | .revoker _ =>
    write fn {c with initialName := some (if legacyUnprefixed then raw else visible)}
  | _ => pure ()
  definePropertyOrThrow fn (key "name")
    ⟨.data (some (.string visible)) (some false),some false,some true⟩

def Builtin.constructible : Builtin → Bool
  | .generatorFunctionCtor _ | .regExpCtor | .dateCtor | .asyncFunctionCtor | .functionCtor | .numberCtor | .bigintCtor | .booleanCtor | .symbolCtor
  | .promiseCtor | .weakCtor _ | .iteratorCtor | .disposableCtor _ => true
  | .arrayBufferCtor _ | .dataViewCtor | .typedArrayCtor _ => true
  | .arrayCtor | .stringCtor | .errorCtor _ | .mapCtor | .setCtor | .objectCtor | .proxyCtor => true
  | _ => false

def builtinCell (r : Realm) (code : Builtin) (proto : Option ObjectId) : Cell :=
  {base := Ordinary.create proto, flavor := .builtin code, realm := some r,
   callable := true, constructor := code.constructible}

def createBuiltinFunction (r : Realm) (code : Builtin) (len : Nat) (name : Key)
    (pre : Option JSString := none) (proto : Option (Option ObjectId) := none)
    (legacyUnprefixed : Bool := false) : Program ObjectId := do
  let obj ← alloc (builtinCell r code (proto.getD (some r.functionProto)))
  setFunctionLength obj (Number.ofInt len)
  setFunctionName obj (.inl name) pre legacyUnprefixed
  return obj

open Grammar

def formalItems (params : Node) : List Node :=
  params.fold fun node below =>
    match node with
    | .production .FormalParameter .. | .production .FunctionRestParameter .. => [node]
    | .production .AsyncArrowHead .. | .production .ArrowParameters .. | .production .FormalParameterList .. | .production .FormalParameters ..
    | .production .PropertySetParameterList .. | .production .UniqueFormalParameters .. | .production .ArrowFormalParameters .. =>
      below.flatten
    | _ => []

def formalHasInitializer (param : Node) : Bool :=
  match param.children with
  | [.production .BindingElement _ _ [.production .SingleNameBinding _ _ children]] =>
    children.any (fun n => n.symbol == some .Initializer)
  | [.production .BindingElement _ _ children] =>
    children.any (fun n => n.symbol == some .Initializer)
  | _ => false

def expectedArgumentCount (params : Node) : Nat :=
  if params.symbol == some .AsyncArrowBindingIdentifier then 1
  else if params.symbol == some .ArrowParameters &&
      params.children.any (fun n => n.symbol == some .BindingIdentifier) then 1
  else ((formalItems params).takeWhile fun n =>
    n.symbol == some .FormalParameter && !formalHasInitializer n).length

def freshTemplateRoot : Program Nat := .issue .newTemplateRoot

def ordinaryFunctionCreate (proto : ObjectId) (source : Source) (params body : Node)
    (strict lexicalThis : Bool) (env : EnvId) (privateEnv : Option PrivateEnv)
    (asynchronous : Bool := false) (path : Option (List Nat) := none)
    (sourceFlags : SourceFlags := {}) : Program ObjectId := do
  let ctx ← currentContext
  let r := ctx.realm
  let site ← match path with
    | some p => pure (TemplateSite.mk ctx.templateRoot p)
    | none => do
      let root ← if params.contains .TemplateLiteral || body.contains .TemplateLiteral then
        freshTemplateRoot else pure 0
      pure (TemplateSite.mk root [])
  let mode := if lexicalThis then ThisMode.lexical else if strict then .strict else .global
  let origin := getActiveScriptOrModule (← Program.issue .contexts)
  let slots : FunctionSlots := {sourceFlags,sourceText := source, params, code := body, strict,
                                 thisMode := mode, scope := env, privateEnv, origin, asynchronous, site}
  let fn ← alloc {base := Ordinary.create (some proto), realm := some r, callable := true,
                  flavor := .function slots}
  setFunctionLength fn (Number.ofInt (expectedArgumentCount params))
  return fn

def makeConstructor (r : Realm) (fn : ObjectId) (writable : Bool := true)
    (prototype : Option ObjectId := none) : Program Unit := do
  write fn {← read fn with constructor := true, constructorKind := .base}
  let proto ← match prototype with
    | some obj => pure obj
    | none => do
      let p ← ordinaryObjectCreate (some r.objectProto)
      definePropertyOrThrow p (key "constructor")
        ⟨.data (some (.object fn)) (some writable),some false,some true⟩
      pure p
  definePropertyOrThrow fn (key "prototype")
    ⟨.data (some (.object proto)) (some writable),some false,some false⟩

def makeClassConstructor (fn : ObjectId) : Program Unit := do
  let c ← read fn
  let .function slots := c.flavor | required none
  write fn {c with flavor := .function {slots with classConstructor := true}}

def makeMethod (fn home : ObjectId) : Program Unit := do
  write fn {← read fn with homeObject := some home}

def defineMethodProperty (home : ObjectId) (name : Key ⊕ PrivateName)
    (closure : ObjectId) (enumerable : Bool) : Program (Option (PrivateName × PrivateMethod)) := do
  match name with
  | .inr n => return some (n,.method (.object closure))
  | .inl k =>
    definePropertyOrThrow home k (dataDescriptor (.object closure) enumerable)
    return none

structure OrdinaryFunctionSyntax where
  source : Source
  params : Node
  body : Node
  strict : Bool
  asynchronous : Bool := false
  path : List Nat := []
  sourceFlags : SourceFlags := {}

def instantiateOrdinaryFunctionDeclaration (syntaxTree : OrdinaryFunctionSyntax)
    (name : Key ⊕ PrivateName) (env : EnvId) (privateEnv : Option PrivateEnv) :
    Program ObjectId := do
  let r := (← currentContext).realm
  let proto := if syntaxTree.asynchronous then r.asyncFunctionProto else r.functionProto
  let fn ← ordinaryFunctionCreate proto syntaxTree.source syntaxTree.params
    syntaxTree.body syntaxTree.strict false env privateEnv syntaxTree.asynchronous (some syntaxTree.path) syntaxTree.sourceFlags
  setFunctionName fn name
  unless syntaxTree.asynchronous do makeConstructor r fn
  return fn

def instantiateOrdinaryFunctionExpression (tree : OrdinaryFunctionSyntax)
    (binding : Option JSString) (inferred : Option (Key ⊕ PrivateName) := none) :
    Program Value := do
  let ctx ← currentContext
  let outer ← required ctx.lexical
  match binding with
  | none =>
    let name := inferred.getD (.inl (.str JSString.empty))
    return .object (← instantiateOrdinaryFunctionDeclaration tree name outer ctx.privateEnv)
  | some s =>
    let env ← newEnv (.declarative (.create (some outer)))
    createBinding env s (.immutableBinding false)
    let fn ← instantiateOrdinaryFunctionDeclaration tree (.inl (.str s)) env ctx.privateEnv
    initializeBinding env s (.object fn)
    return .object fn

def instantiateArrowFunctionExpression (tree : OrdinaryFunctionSyntax)
    (name : Option (Key ⊕ PrivateName) := none) : Program Value := do
  let ctx ← currentContext
  let env ← required ctx.lexical
  let proto := if tree.asynchronous then ctx.realm.asyncFunctionProto else ctx.realm.functionProto
  let fn ← ordinaryFunctionCreate proto tree.source tree.params tree.body
    tree.strict true env ctx.privateEnv tree.asynchronous (some tree.path) tree.sourceFlags
  setFunctionName fn (name.getD (.inl (.str JSString.empty)))
  return .object fn

end Ecma262.Runtime
