module

public import Ecma262.Grammar.Classes
public import Ecma262.Runtime.ClassElements
public import Ecma262.Runtime.GeneratorCreate
public import Ecma262.Runtime.Statement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime

/-- The syntax translator supplies an unevaluated key, code and template
site. The ClassElement parse node is retained for the static operations. -/
inductive ClassMember where
  | method (tree : OrdinaryFunctionSyntax) (name : MethodName) (kind : MethodKind)
  | generatorMethod (tree : OrdinaryFunctionSyntax) (name : MethodName)
  | field (name : MethodName) (initializer : Option Grammar.Node) (path : List Nat)
  | block (body : Grammar.Node) (path : List Nat)
  | empty

structure ClassElementSyntax where
  node : Grammar.Node
  member : ClassMember

structure ClassSyntax where
  source : Grammar.Source
  heritage : Option Evaluation
  elements : List ClassElementSyntax
  sourceFlags : SourceFlags := {}

inductive ClassElementResult where
  | field (record : ClassFieldDefinition)
  | block (record : ClassStaticBlockDefinition)
  | privateElement (key : PrivateName) (method : PrivateMethod)
  | empty

def ClassElementResult.ofMethod : MethodResult → ClassElementResult
  | none => .empty
  | some (key,method) => .privateElement key method

def classElementEvaluation (element : ClassMember) (home : ObjectId)
    (sourceFlags : SourceFlags := {}) :
    Program ClassElementResult := do
  match element with
  | .method tree name kind =>
    return .ofMethod (← methodDefinitionEvaluation tree name kind home false)
  | .generatorMethod tree name =>
    return .ofMethod (← generatorMethodDefinitionEvaluation tree name home false)
  | .field name initializer path =>
    return .field (← classFieldDefinitionEvaluation home name.evaluate initializer path sourceFlags)
  | .block body path => return .block (← classStaticBlockDefinitionEvaluation home body path sourceFlags)
  | .empty => return .empty

namespace ClassDefinition

abbrev Methods := List (PrivateName × PrivateMethod)

/-- Replace an existing accessor in place, preserving the order of all
other entries. A collision of any other kind violates the early errors. -/
def addMethod (key : PrivateName) (method : PrivateMethod) : Methods → Option Methods
  | [] => some [(key,method)]
  | (n,old) :: rest => do
    if n != key then return (n,old) :: (← addMethod key method rest)
    match old,method with
    | .accessor (some get) none,.accessor none (some set)
    | .accessor none (some set),.accessor (some get) none =>
      return (key,.accessor (some get) (some set)) :: rest
    | _,_ => none

theorem addMethod_order {key : PrivateName} {method : PrivateMethod} {old result : Methods}
    (ok : addMethod key method old = some result) :
    result.map Prod.fst = if key ∈ old.map Prod.fst then old.map Prod.fst
                          else old.map Prod.fst ++ [key] := by
  induction old generalizing result with
  | nil => simp [addMethod] at ok; subst result; simp
  | cons head rest ih =>
    obtain ⟨n,m⟩ := head
    by_cases eq : n = key
    · subst n
      simp only [addMethod,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ok
      split at ok <;> simp_all <;> subst result <;> rfl
    · cases step : addMethod key method rest with
      | none => simp [addMethod,eq,step] at ok
      | some more =>
        simp [addMethod,eq,step] at ok
        subst result
        simp only [List.map_cons, List.mem_cons, Ne.symm eq, false_or, ih step]
        split <;> rfl

inductive StaticElement where
  | field (record : ClassFieldDefinition)
  | block (record : ClassStaticBlockDefinition)

structure Elements where
  instanceMethods : Methods := []
  staticMethods : Methods := []
  instanceFields : List ClassFieldDefinition := []
  staticElements : List StaticElement := []

def Elements.add (acc : Elements) (static : Bool) (result : ClassElementResult) :
    Option Elements := do
  match result with
  | .privateElement key method =>
    if static then return {acc with staticMethods := ← addMethod key method acc.staticMethods}
    return {acc with instanceMethods := ← addMethod key method acc.instanceMethods}
  | .field record =>
    if static then return {acc with staticElements := acc.staticElements ++ [.field record]}
    return {acc with instanceFields := acc.instanceFields ++ [record]}
  | .block record => return {acc with staticElements := acc.staticElements ++ [.block record]}
  | .empty => return acc

def constructor (tree : ClassSyntax) : Option ClassElementSyntax :=
  tree.elements.find? fun e => Grammar.classElementKind e.node == .constructorMethod

def nonConstructors (tree : ClassSyntax) : List ClassElementSyntax :=
  tree.elements.filter fun e => Grammar.classElementKind e.node == .nonConstructorMethod

theorem constructor_agrees (tree : ClassSyntax) (body : Grammar.Node)
    (compiled : tree.elements.map ClassElementSyntax.node = Grammar.classElements body) :
    (constructor tree).map ClassElementSyntax.node = Grammar.constructorMethod body := by
  rw [Grammar.constructorMethod, ← compiled, List.find?_map]
  rfl

theorem nonConstructors_agree (tree : ClassSyntax) (body : Grammar.Node)
    (compiled : tree.elements.map ClassElementSyntax.node = Grammar.classElements body) :
    (nonConstructors tree).map ClassElementSyntax.node = Grammar.nonConstructorElements body := by
  rw [Grammar.nonConstructorElements, ← compiled, List.filter_map]
  rfl

def evaluateElements (tree : ClassSyntax) (proto ctor : ObjectId) : Program Elements := do
  let mut acc : Elements := {}
  for element in nonConstructors tree do
    let static := Grammar.isStatic element.node
    let result ← classElementEvaluation element.member (if static then ctor else proto) tree.sourceFlags
    let some updated := acc.add static result | return ← required none
    acc := updated
  return acc

/-- The two halves of a private accessor share one newly allocated name.
Only names in this class, never the enclosing environment, participate
in this check. -/
def privateScope (outer : Option PrivateEnv) (tree : ClassSyntax) : Program PrivateEnv := do
  let mut names : List PrivateName := []
  for element in tree.elements do
    for description in Grammar.privateBoundIdentifiers element.node do
      unless names.any (·.description == description) do
        let name ← Program.issue (.newPrivateName description)
        names := names ++ [name]
  return .scope (outer.getD .root) names

structure Parents where
  prototype : Option ObjectId
  constructor : ObjectId

def superclassParents (r : Realm) (superclass : Value) : Program Parents := do
  if let .null := superclass then return ⟨none,r.functionProto⟩
  unless ← isConstructor superclass do return ← .raise .typeError
  let .object ctor := superclass | required none
  match ← get ctor (key "prototype") with
  | .null => return ⟨none,ctor⟩
  | .object parent => return ⟨some parent,ctor⟩
  | _ => .raise .typeError

/-- ClassHeritage sees the uninitialized class binding but the *outer*
private environment. GetValue follows lexical environment restoration. -/
def evaluateParents (r : Realm) (env : EnvId) (heritage : Option Evaluation) :
    Program Parents := do
  let some expression := heritage | return ⟨some r.objectProto,r.functionProto⟩
  let operand ← withLexicalEnvironment env expression
  superclassParents r (← getValue r operand)

def setSourceText (ctor : ObjectId) (source : Grammar.Source) : Program Unit := do
  let cell ← read ctor
  match cell.flavor with
  | .function slots => write ctor {cell with flavor := .function {slots with sourceText := source}}
  | .builtin .defaultClassConstructor => write ctor {cell with builtinSourceText := some source}
  | _ => required none

def createConstructor (r : Realm) (tree : ClassSyntax) (name : Key ⊕ PrivateName)
    (proto parent : ObjectId) : Program ObjectId := do
  let ctor ← match constructor tree with
    | none => createDefaultClassConstructor r name parent
    | some element => do
      let .method syntaxTree methodName .ordinary := element.member | required none
      let info ← defineMethod syntaxTree methodName proto (some parent)
      makeClassConstructor info.closure
      setFunctionName info.closure name
      pure info.closure
  setSourceText ctor tree.source
  makeConstructor r ctor false (some proto)
  if tree.heritage.isSome then
    write ctor {← read ctor with constructorKind := .derived}
  let .none ← defineMethodProperty proto (.inl (key "constructor")) ctor false | required none
  return ctor

/-- Methods are all installed before any static field initializer or
block runs. Static fields and blocks share one source-ordered list. -/
def initializeElements (r : Realm) (ctor : ObjectId) (elements : Elements) : Program Unit := do
  write ctor {← read ctor with
    privateMethods := elements.instanceMethods
    fields := elements.instanceFields}
  for (name,method) in elements.staticMethods do
    privateMethodOrAccessorAdd r ctor name method
  for element in elements.staticElements do
    match element with
    | .field field => defineField r ctor field
    | .block block =>
      let _ ← call (.object block.bodyFunction) (.object ctor)
      pure ()

def setPrivateEnvironment (env : Option PrivateEnv) : Program Unit := do
  let ctx :: _ ← Program.issue .contexts | required none
  Program.issue (.replaceTop {ctx with privateEnv := env})

/-- Keep the class private scope installed through static initialization,
even though lexical scope has already been restored by that point. -/
def withPrivateEnvironment (env : PrivateEnv) (p : Program α) : Program α := do
  let previous ← currentContext
  setPrivateEnvironment (some env)
  let result ← p.capture
  setPrivateEnvironment previous.privateEnv
  Program.endWith result

end ClassDefinition

open ClassDefinition

def classDefinitionEvaluation (tree : ClassSyntax) (binding : Option JSString)
    (name : Key ⊕ PrivateName) : Program ObjectId := do
  let outer ← currentContext
  let r := outer.realm
  let env ← newEnv (.declarative (.create outer.lexical))
  if let some id := binding then createBinding env id (.immutableBinding true)
  let privateEnv ← privateScope outer.privateEnv tree
  let parents ← evaluateParents r env tree.heritage
  let proto ← ordinaryObjectCreate parents.prototype
  withPrivateEnvironment privateEnv do
    let (ctor,elements) ← withLexicalEnvironment env do
      let ctor ← createConstructor r tree name proto parents.constructor
      let elements ← evaluateElements tree proto ctor
      return (ctor,elements)
    if let some id := binding then initializeBinding env id (.object ctor)
    initializeElements r ctor elements
    return ctor

def bindingClassDeclarationEvaluation (tree : ClassSyntax) (binding : Option JSString) :
    Program ObjectId := do
  let name := binding.getD Grammar.moduleDefault
  let value ← classDefinitionEvaluation tree binding (.inl (.str name))
  if let some id := binding then
    let ctx ← currentContext
    initializeBoundName ctx.realm true id (.object value) ctx.lexical
  return value

/-- The anonymous branch occurs exclusively under export default. The
export declaration initializes *default*, with no inner class binding. -/
def classDeclarationEvaluation (r : Realm) (tree : ClassSyntax) (binding : Option JSString) :
    Statement := completed r do
  let value ← bindingClassDeclarationEvaluation tree binding
  if binding.isNone then
    initializeBoundName r true Grammar.syntheticDefault (.object value) (← currentContext).lexical
  return .normal none

def classExpressionEvaluation (tree : ClassSyntax) (binding : Option JSString)
    (inferred : Option (Key ⊕ PrivateName) := none) : Program Value := do
  let name := match binding with
    | some id => .inl (.str id)
    | none => inferred.getD (.inl (.str JSString.empty))
  return .object (← classDefinitionEvaluation tree binding name)

end Ecma262.Runtime
