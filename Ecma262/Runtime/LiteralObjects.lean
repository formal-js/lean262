module

public import Ecma262.Runtime.LiteralObjects.Evaluation
public import Ecma262.Runtime.Syntax

@[expose] public section

namespace Ecma262.Runtime.LiteralObjects
open Grammar Syntax

/-- Static semantics on parse nodes. A computed name contributes no
PropName, even if its expression is a literal. Numeric names use the
same ToString operation (including its permitted choices) as evaluation. -/
def propName (r : Realm) (root : Node) : Program (Option JSString) :=
  root.fold fun node below =>
    let child := fun (choices : List NT) =>
      match (node.children.zip below).find? (fun (n,_) => n.symbol.any choices.contains) with
      | some (_,p) => p
      | none => Program.done none
    match node with
    | .production .IdentifierReference .. | .token .IdentifierName .. => do
      let some s := identifierStringValue node | required none
      return some s
    | .token .StringLiteral .. => do
      let some s := stringSV node | required none
      return some s
    | .token .NumericLiteral _ [tree] => do
      let some v := numericValue r.options.roundUp tree | required none
      return some (← interpret (toJSString r.options v))
    | .production .LiteralPropertyName .. | .production .AttributeKey .. =>
      child [.IdentifierName,.StringLiteral,.NumericLiteral]
    | .production .PropertyDefinition .. => child [.IdentifierReference,.PropertyName,.MethodDefinition]
    | .production .PropertyName .. => child [.LiteralPropertyName]
    | .production .MethodDefinition .. =>
      child [.ClassElementName,.GeneratorMethod,.AsyncMethod,.AsyncGeneratorMethod]
    | .production .GeneratorMethod .. | .production .AsyncMethod ..
    | .production .AsyncGeneratorMethod .. | .production .FieldDefinition .. =>
      child [.ClassElementName]
    | .production .ClassElement .. => child [.MethodDefinition,.FieldDefinition]
    | .production .ClassElementName .. => child [.PropertyName]
    | _ => .done none

def isComputedPropertyKey (name : Node) : Bool :=
  name.children.any (fun child => child.symbol == some .ComputedPropertyName)

def propertyDefinitionNodes (root : Node) : List Node :=
  root.fold fun node below =>
    match node.symbol with
    | some .ObjectLiteral | some .PropertyDefinitionList => below.flatten
    | some .PropertyDefinition => [node]
    | _ => []

def propertyNameList (r : Realm) (root : Node) : Program (List JSString) := do
  return (← (propertyDefinitionNodes root).mapM (propName r)).filterMap id

/-- Only a colon property can be a setter. Identifier and string names
are decoded into `text` names before this test. Numeric names can never
spell __proto__, and a computed name is never a setter. -/
def staticProtoSetter : IR.Property → Bool
  | .pair (.text s) _ => Key.str s == key "__proto__"
  | _ => false

def duplicateProto (items : List IR.Property) (parseJSON : Bool) : Bool :=
  !parseJSON && (items.filter staticProtoSetter).length > 1

def handles : NT → Bool
  | .ArrayLiteral | .ElementList | .Elision | .SpreadElement
  | .ObjectLiteral | .PropertyDefinitionList | .PropertyDefinition
  | .PropertyName | .LiteralPropertyName | .ComputedPropertyName | .CoverInitializedName => true
  | _ => false

def arrayParts : List Part → Translation (List IR.Element)
  | [.word [91],.word [93]] => return []
  | [.word [91],.literal (.elision n),.word [93]] => return [.elision n]
  | [.word [91],.literal (.elements xs),.word [93]]
  | [.word [91],.literal (.elements xs),.word [44],.word [93]] => return xs
  | [.word [91],.literal (.elements xs),.word [44],.literal (.elision n),.word [93]] =>
    return xs ++ [.elision n]
  | _ => throw (.unsupported (some .ArrayLiteral))

def elementList (parts : List Part) : Translation Part := do
  let (prior,remaining) := match parts with
    | .literal (.elements xs) :: .word [44] :: rest => (xs,rest)
    | _ => ([],parts)
  let (prior,remaining) := match remaining with
    | .literal (.elision n) :: rest => (prior ++ [IR.Element.elision n],rest)
    | _ => (prior,remaining)
  match remaining with
  | [.expression x] => return .literal (.elements (prior ++ [IR.Element.single x.code]))
  | [.literal (.spread x)] => return .literal (.elements (prior ++ [IR.Element.spread x]))
  | _ => throw (Gap.unsupported (some .ElementList))

def objectParts (parts : List Part) (parseJSON : Bool := false) : Translation Part := do
  let items ← match parts with
    | [.word [123],.word [125]] => pure []
    | [.word [123],.literal (.definitions xs),.word [125]]
    | [.word [123],.literal (.definitions xs),.word [44],.word [125]] => pure xs
    | _ => throw (.unsupported (some .ObjectLiteral))
  if duplicateProto items parseJSON then throw .syntaxError
  return result (.object items parseJSON)

/-- The name of a LiteralPropertyName, read off the lowered token. -/
def literalPropertyName (parts : List Part) : Translation IR.PropName := do
  match parts with
  | [.name s false] => return .text s
  | [.oversizedName ..] => return .unavailable
  | [.expression x] =>
    match x.code with
    | .literal (.string s) => return .text s
    | .literal (.number n) => return .numeric (.number n)
    | .literal (.bigint n) => return .numeric (.bigint n)
    | .decimal ds => return .decimal ds
    | .missingString => return .unavailable
    | _ => throw (.unsupported (some .LiteralPropertyName))
  | _ => throw (.unsupported (some .LiteralPropertyName))

def production (_cfg : Config) (nt : NT) (parts : List Part) : Translation Part := do
  match nt,parts with
  | .ArrayLiteral,_ => return result (.array (← arrayParts parts))
  | .ElementList,_ => elementList parts
  | .Elision,[.word [44]] => return .literal (.elision 1)
  | .Elision,[.literal (.elision n),.word [44]] => return .literal (.elision (n+1))
  | .SpreadElement,[.word [46,46,46],.expression x] => return .literal (.spread x.code)
  | .ObjectLiteral,_ => objectParts parts
  | .PropertyName,[.literal (.propertyName name)] => return .literal (.propertyName name)
  | .LiteralPropertyName,_ => return .literal (.propertyName (← literalPropertyName parts))
  | .ComputedPropertyName,[.word [91],.expression x,.word [93]] =>
    return .literal (.propertyName (.computed x.code))
  | .CoverInitializedName,_ => throw .syntaxError
  | .PropertyDefinition,[.expression x] =>
    if let some name := x.oversizedIdentifier then return .literal (.definition (.oversizedShorthand name))
    let some s := x.identifier | throw (.unsupported (some nt))
    return .literal (.definition (.shorthand s x.code))
  | .PropertyDefinition,[.literal (.propertyName name),.word [58],.expression x] =>
    return .literal (.definition (.pair name x.code))
  | .PropertyDefinition,[.word [46,46,46],.expression x] =>
    return .literal (.definition (.spread x.code))
  | .PropertyDefinitionList,[.literal (.definition x)] =>
    return .literal (.definitions [x])
  | .PropertyDefinitionList,[.literal (.definitions xs),.word [44],.literal (.definition x)] =>
    return .literal (.definitions (xs ++ [x]))
  | _,_ => throw (.unsupported (some nt))

end Ecma262.Runtime.LiteralObjects
