module

public import Ecma262.Grammar.Declarations.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar
open ModuleNames

private def hoistablePart (tree : Node) : ModuleResult Node :=
  match tree with
  | .production .HoistableDeclaration _ _ [decl@(.production .FunctionDeclaration ..)]
  | .production .HoistableDeclaration _ _ [decl@(.production .GeneratorDeclaration ..)]
  | .production .HoistableDeclaration _ _ [decl@(.production .AsyncFunctionDeclaration ..)]
  | .production .HoistableDeclaration _ _ [decl@(.production .AsyncGeneratorDeclaration ..)] =>
    .ok decl
  | _ => invalid tree

def declarationPart (tree : Node) : ModuleResult Node :=
  match tree with
  | .production .Declaration _ _ [decl@(.production .ClassDeclaration ..)]
  | .production .Declaration _ _ [decl@(.production .LexicalDeclaration ..)] => .ok decl
  | .production .Declaration _ _ [decl@(.production .HoistableDeclaration ..)] => hoistablePart decl
  | .production .HoistableDeclaration .. => hoistablePart tree
  | _ => invalid tree

namespace Declarations

inductive Kind where
  | mutable | constant | resource | asyncResource
  deriving DecidableEq

private def lexicalKeyword (tree : Node) : ModuleResult Kind := do
  let .production .LetOrConst _ _ [word@(.terminal _)] := tree | invalid tree
  match word.text with
  | [108,101,116] => return .mutable
  | [99,111,110,115,116] => return .constant
  | _ => invalid tree

private def kindStep (n : Node) (below : List (ModuleResult Kind)) : ModuleResult Kind := do
  match n with
  | .production .LexicalDeclaration _ _ [head,.production .BindingList ..,_] =>
    lexicalKeyword head
  | .production .LetOrConst .. => lexicalKeyword n
  | .production .UsingDeclaration _ _ [_,.production .BindingList ..,_] => return .resource
  | .production .AwaitUsingDeclaration _ _ [_,.production .BindingList ..,_] => return .asyncResource
  | .production .ForDeclaration _ _ [head@(.production .LetOrConst ..),.production .ForBinding ..] =>
    lexicalKeyword head
  | .production .ForDeclaration _ _ [.terminal _,.production .ForBinding ..] => return .resource
  | .production .ForDeclaration _ _ [.terminal _,.terminal _,.production .ForBinding ..] =>
    return .asyncResource
  | .production .FunctionDeclaration .. | .production .GeneratorDeclaration ..
  | .production .AsyncFunctionDeclaration .. | .production .AsyncGeneratorDeclaration ..
  | .production .ClassDeclaration .. => return .mutable
  | .production .Declaration .. | .production .HoistableDeclaration ..
  | .production .LexicalDeclaration .. =>
    let [result] := below | invalid n
    result
  | .production .ExportDeclaration .. =>
    match operands n below with
    | [(.NamedExports,_,_)] | [(.ExportFromClause,_,_),(.FromClause,_,_)]
    | [(.ExportFromClause,_,_),(.FromClause,_,_),(.WithClause,_,_)]
    | [(.AssignmentExpression,_,_)] => return .mutable
    | [(.Declaration,_,k)] | [(.HoistableDeclaration,_,k)] | [(.ClassDeclaration,_,k)] => k
    | _ => invalid n
  | _ => invalid n

def declarationKind (tree : Node) := tree.fold kindStep

end Declarations

def isConstantDeclaration (tree : Node) : ModuleResult Bool := do
  return (← Declarations.declarationKind tree) != .mutable

def isUsingDeclaration (tree : Node) : ModuleResult Bool := do
  return (← Declarations.declarationKind tree) == .resource

def isAwaitUsingDeclaration (tree : Node) : ModuleResult Bool := do
  return (← Declarations.declarationKind tree) == .asyncResource

end Ecma262.Grammar
