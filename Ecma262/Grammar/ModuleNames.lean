module

public import Ecma262.Grammar.ModuleRecords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

inductive ModuleSyntaxError where
  | syntaxError
  | invalidTree (nt : Option NT)
  | stringLimit
  deriving DecidableEq

abbrev ModuleResult := Except ModuleSyntaxError

def moduleDefault : JSString := ⟨[100,101,102,97,117,108,116],by decide⟩
def syntheticDefault : JSString := ⟨[42,100,101,102,97,117,108,116,42],by decide⟩

namespace ModuleNames

def invalid (node : Node) : ModuleResult α := .error (.invalidTree node.symbol)

def string (token : Node) : ModuleResult JSString := do
  let .token .StringLiteral _ [tree@(.production .StringLiteral _ _ (_ :: _))] := token |
    invalid token
  unless validString true tree do throw .syntaxError
  let some s := stringSV tree | throw .stringLimit
  return s

def identifier (token : Node) : ModuleResult JSString := do
  let .token .IdentifierName _ [.production .IdentifierName _ _ (_ :: _)] := token | invalid token
  let some points := identifierCodePoints token | throw .syntaxError
  if points.isEmpty then return ← invalid token
  let some s := fromUnits (points.flatMap UTF16.encode) | throw .stringLimit
  return s

def binding (node : Node) : ModuleResult JSString := do
  let .production .BindingIdentifier _ _ [_] := node | invalid node
  unless validIdentifier true true node do throw .syntaxError
  let some s := identifierStringValue node | throw .stringLimit
  if s.val.isEmpty then return ← invalid node
  return s

def importedBinding (node : Node) : ModuleResult JSString := do
  let .production .ImportedBinding _ _ [b] := node | invalid node
  binding b

def attributeKey (node : Node) : ModuleResult JSString := do
  match node with
  | .production .AttributeKey _ _ [t@(.token .StringLiteral ..)] => string t
  | .production .AttributeKey _ _ [t@(.token .IdentifierName ..)] => identifier t
  | _ => invalid node

/-- String-valued module export names must be well-formed Unicode. This
restriction does not apply to module specifiers or attribute strings. -/
def exportName (node : Node) : ModuleResult JSString := do
  match node with
  | .production .ModuleExportName _ _ [t@(.token .IdentifierName ..)] => identifier t
  | .production .ModuleExportName _ _ [t@(.token .StringLiteral ..)] =>
    let s ← string t
    unless UTF16.wellFormed s do throw .syntaxError
    return s
  | _ => invalid node

def localReference (token : Node) : ModuleResult Unit := do
  match token with
  | .token .StringLiteral .. => throw .syntaxError
  | .token .IdentifierName .. =>
    let s ← identifier token
    let name := (UTF16.stringToCodePoints s).map Fin.val
    if ReservedWord.contains name || strictReserved.contains name then throw .syntaxError
  | _ => invalid token

def specifier (node : Node) : ModuleResult JSString := do
  match node with
  | .production .ModuleSpecifier _ _ [t]
  | .production .FromClause _ _ [_,.production .ModuleSpecifier _ _ [t]] => string t
  | _ => invalid node

private def declared (node : Node) (env : Env) (children : List Node)
    (arity : Nat) : ModuleResult (List JSString) := do
  match children.filter (fun n => n.symbol == some .BindingIdentifier) with
  | [b] =>
    unless children.length == arity do return ← invalid node
    return [← binding b]
  | [] =>
    unless env .Default && children.length + 1 == arity do return ← invalid node
    return [syntheticDefault]
  | _ => invalid node

/-- BoundNames for declarations exported by a module. Initializers and
computed property names are deliberately not traversed for bindings. -/
def names (tree : Node) : ModuleResult (List JSString) :=
  tree.fold (α := ModuleResult (List JSString)) fun n below => do
    match n with
    | .production .BindingIdentifier .. => return [← binding n]
    | .production .FunctionDeclaration _ env cs => declared n env cs 8
    | .production .GeneratorDeclaration _ env cs
    | .production .AsyncFunctionDeclaration _ env cs => declared n env cs 9
    | .production .AsyncGeneratorDeclaration _ env cs => declared n env cs 10
    | .production .ClassDeclaration _ env cs => declared n env cs 3
    | .terminal _ | .production .Initializer .. | .production .PropertyName ..
    | .production .LetOrConst .. | .production .Elision ..
    | .production .CoverAwaitExpressionAndAwaitUsingDeclarationHead ..
    | .production .AwaitUsingDeclarationHead .. => return []
    | .production .Declaration _ _ [_] | .production .HoistableDeclaration _ _ [_]
    | .production .VariableStatement _ _ [_,_,_] | .production .LexicalDeclaration _ _ [_]
    | .production .LexicalDeclaration _ _ [_,_,_] | .production .UsingDeclaration _ _ [_,_,_]
    | .production .AwaitUsingDeclaration _ _ [_,_,_]
    | .production .BindingList _ _ (_ :: _) | .production .LexicalBinding _ _ (_ :: _)
    | .production .VariableDeclarationList _ _ (_ :: _)
    | .production .VariableDeclaration _ _ (_ :: _)
    | .production .BindingPattern _ _ [_]
    | .production .ObjectBindingPattern _ _ (_ :: _ :: _)
    | .production .ArrayBindingPattern _ _ (_ :: _ :: _)
    | .production .BindingRestProperty _ _ [_,_] | .production .BindingRestElement _ _ [_,_]
    | .production .BindingPropertyList _ _ (_ :: _) | .production .BindingElementList _ _ (_ :: _)
    | .production .BindingElisionElement _ _ (_ :: _) | .production .BindingProperty _ _ (_ :: _)
    | .production .BindingElement _ _ (_ :: _) | .production .SingleNameBinding _ _ (_ :: _) =>
      return (← below.mapM id).flatten
    | _ => invalid n

end ModuleNames

def declarationBoundNames (tree : Node) : ModuleResult (List JSString) :=
  match tree with
  | .production .VariableStatement .. | .production .Declaration ..
  | .production .ClassDeclaration .. | .production .HoistableDeclaration .. =>
    ModuleNames.names tree
  | _ => ModuleNames.invalid tree

def addSyntheticDefault (names : List JSString) : List JSString :=
  if names.contains syntheticDefault then names else names ++ [syntheticDefault]

def exportBoundNames (tree : Node) : ModuleResult (List JSString) := do
  match tree with
  | .production .ExportDeclaration _ _ [_,.production .NamedExports ..,_]
  | .production .ExportDeclaration _ _ [_,.production .ExportFromClause ..,_,_]
  | .production .ExportDeclaration _ _ [_,.production .ExportFromClause ..,_,_,_] => return []
  | .production .ExportDeclaration _ _ [_,decl@(.production .VariableStatement ..)]
  | .production .ExportDeclaration _ _ [_,decl@(.production .Declaration ..)] =>
    declarationBoundNames decl
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .HoistableDeclaration ..)]
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .ClassDeclaration ..)] =>
    return addSyntheticDefault (← declarationBoundNames decl)
  | .production .ExportDeclaration _ _ [_,_,.production .AssignmentExpression ..,_] =>
    return [syntheticDefault]
  | _ => ModuleNames.invalid tree

end Ecma262.Grammar
