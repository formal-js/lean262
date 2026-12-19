module

public import Ecma262.Grammar.ModuleNames
public import Ecma262.Grammar.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar
namespace Declarations
open ModuleNames

/-- Nonterminal operands and their synthesized attributes in source order.
No punctuation, lookahead or omitted optional symbol contributes an operand. -/
def operands (tree : Node) (below : List α) : List (NT × Node × α) :=
  (tree.children.zip below).filterMap fun (child,attr) =>
    child.symbol.map fun nt => (nt,child,attr)

abbrev Names := ModuleResult (List JSString)

def identifierNames (node : Node) : Names := do
  match node with
  | .production .BindingIdentifier _ _ [.production .Identifier _ _ [token]] =>
    return [← identifier token]
  | .production .BindingIdentifier _ _ [word@(.terminal _)] =>
    match word.text with
    | [121,105,101,108,100] => return [⟨[121,105,101,108,100],by decide⟩]
    | [97,119,97,105,116] => return [⟨[97,119,97,105,116],by decide⟩]
    | _ => invalid node
  | _ => invalid node

def namedDeclaration (node : Node) (params : Env) (args : List (NT × Node × Names))
    (body : NT) : Names := do
  let tail := if body == .ClassTail then [body] else [.FormalParameters,body]
  match args with
  | (.BindingIdentifier,_,names) :: rest =>
    unless rest.map Prod.fst == tail do return ← invalid node
    names
  | _ =>
    unless params .Default && args.map Prod.fst == tail do return ← invalid node
    return [syntheticDefault]

private def joined (xs ys : Names) : Names := do return (← xs) ++ (← ys)

private def commaList (n : Node) (list item : NT) (args : List (NT × Node × Names)) : Names :=
  match args with
  | [(x,_,names)] => if x == item then names else invalid n
  | [(x,_,before),(y,_,last)] =>
    if x == list && y == item then joined before last else invalid n
  | _ => invalid n

private def chain (n : Node) (args : List (NT × Node × Names)) (allowed : List NT) : Names :=
  match args with
  | [(kind,_,xs)] => if allowed.contains kind then xs else invalid n
  | _ => invalid n

def bindingStep (n : Node) (below : List Names) : Names := do
  let .production kind _ params children := n | invalid n
  let args := operands n below
  match kind with
  | .BindingIdentifier => identifierNames n
  | .FunctionDeclaration => namedDeclaration n params args .FunctionBody
  | .GeneratorDeclaration => namedDeclaration n params args .GeneratorBody
  | .AsyncFunctionDeclaration => namedDeclaration n params args .AsyncFunctionBody
  | .AsyncGeneratorDeclaration => namedDeclaration n params args .AsyncGeneratorBody
  | .ClassDeclaration => namedDeclaration n params args .ClassTail
  | .BindingList => commaList n kind .LexicalBinding args
  | .VariableDeclarationList => commaList n kind .VariableDeclaration args
  | .BindingPropertyList => commaList n kind .BindingProperty args
  | .BindingElementList => commaList n kind .BindingElisionElement args
  | .FormalParameterList => commaList n kind .FormalParameter args
  | .ImportsList => commaList n kind .ImportSpecifier args
  | .FormalParameters =>
    match args with
    | [] => if children.isEmpty then return [] else invalid n
    | [(.FunctionRestParameter,_,xs)] | [(.FormalParameterList,_,xs)] => xs
    | [(.FormalParameterList,_,xs),(.FunctionRestParameter,_,ys)] => joined xs ys
    | _ => invalid n
  | .LexicalDeclaration | .UsingDeclaration | .AwaitUsingDeclaration =>
    match args with
    | [(.LetOrConst,_,_),(.BindingList,_,xs)] =>
      if kind == .LexicalDeclaration then xs else invalid n
    | [(.UsingDeclaration,_,xs)] | [(.AwaitUsingDeclaration,_,xs)] =>
      if kind == .LexicalDeclaration then xs else invalid n
    | [(.BindingList,_,xs)] => if kind == .UsingDeclaration then xs else invalid n
    | [(.AwaitUsingDeclarationHead,_,_),(.BindingList,_,xs)]
    | [(.CoverAwaitExpressionAndAwaitUsingDeclarationHead,_,_),(.BindingList,_,xs)] =>
      if kind == .AwaitUsingDeclaration then xs else invalid n
    | _ => invalid n
  | .LexicalBinding | .VariableDeclaration | .SingleNameBinding | .BindingElement =>
    match args with
    | [(.BindingIdentifier,_,xs)] | [(.BindingIdentifier,_,xs),(.Initializer,_,_)] =>
      if kind != .BindingElement then xs else invalid n
    | [(.BindingPattern,_,xs),(.Initializer,_,_)] =>
      if kind != .SingleNameBinding then xs else invalid n
    | [(.SingleNameBinding,_,xs)] | [(.BindingPattern,_,xs)] =>
      if kind == .BindingElement then xs else invalid n
    | _ => invalid n
  | .ObjectBindingPattern =>
    match args with
    | [] => if children.length == 2 then return [] else invalid n
    | [(.BindingPropertyList,_,xs)] | [(.BindingRestProperty,_,xs)] => xs
    | [(.BindingPropertyList,_,xs),(.BindingRestProperty,_,ys)] => joined xs ys
    | _ => invalid n
  | .ArrayBindingPattern =>
    match args with
    | [] => if children.length == 2 then return [] else invalid n
    | [(.Elision,_,_)] => return []
    | [(.BindingRestElement,_,xs)] | [(.Elision,_,_),(.BindingRestElement,_,xs)]
    | [(.BindingElementList,_,xs)] | [(.BindingElementList,_,xs),(.Elision,_,_)] => xs
    | [(.BindingElementList,_,xs),(.BindingRestElement,_,ys)]
    | [(.BindingElementList,_,xs),(.Elision,_,_),(.BindingRestElement,_,ys)] => joined xs ys
    | _ => invalid n
  | .BindingElisionElement | .BindingProperty =>
    match args with
    | [(.BindingElement,_,xs)] | [(.Elision,_,_),(.BindingElement,_,xs)] =>
      if kind == .BindingElisionElement then xs else invalid n
    | [(.SingleNameBinding,_,xs)] | [(.PropertyName,_,_),(.BindingElement,_,xs)] =>
      if kind == .BindingProperty then xs else invalid n
    | _ => invalid n
  | .ForDeclaration =>
    match args with
    | [(.LetOrConst,_,_),(.ForBinding,_,xs)] | [(.ForBinding,_,xs)] => xs
    | _ => invalid n
  | .ImportDeclaration =>
    match args with
    | [(.ModuleSpecifier,_,_)] | [(.ModuleSpecifier,_,_),(.WithClause,_,_)] => return []
    | [(.ImportClause,_,xs),(.FromClause,_,_)]
    | [(.ImportClause,_,xs),(.FromClause,_,_),(.WithClause,_,_)] => xs
    | _ => invalid n
  | .ImportClause =>
    match args with
    | [(.ImportedDefaultBinding,_,xs)] | [(.NameSpaceImport,_,xs)]
    | [(.NamedImports,_,xs)] => xs
    | [(.ImportedDefaultBinding,_,xs),(.NameSpaceImport,_,ys)]
    | [(.ImportedDefaultBinding,_,xs),(.NamedImports,_,ys)] => joined xs ys
    | _ => invalid n
  | .NamedImports =>
    match args with
    | [] => if children.length == 2 then return [] else invalid n
    | [(.ImportsList,_,xs)] => xs
    | _ => invalid n
  | .ImportSpecifier =>
    match args with
    | [(.ImportedBinding,_,xs)] | [(.ModuleExportName,_,_),(.ImportedBinding,_,xs)] => xs
    | _ => invalid n
  | .ExportDeclaration =>
    match args with
    | [(.NamedExports,_,_)] | [(.ExportFromClause,_,_),(.FromClause,_,_)]
    | [(.ExportFromClause,_,_),(.FromClause,_,_),(.WithClause,_,_)] => return []
    | [(.VariableStatement,_,xs)] | [(.Declaration,_,xs)] => xs
    | [(.HoistableDeclaration,_,xs)] | [(.ClassDeclaration,_,xs)] =>
      return addSyntheticDefault (← xs)
    | [(.AssignmentExpression,_,_)] => return [syntheticDefault]
    | _ => invalid n
  | .Declaration => chain n args [.HoistableDeclaration,.ClassDeclaration,.LexicalDeclaration]
  | .HoistableDeclaration =>
    chain n args
      [.FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,.AsyncGeneratorDeclaration]
  | .VariableStatement => chain n args [.VariableDeclarationList]
  | .BindingPattern => chain n args [.ArrayBindingPattern,.ObjectBindingPattern]
  | .BindingRestProperty | .AsyncArrowBindingIdentifier | .ImportedBinding =>
    chain n args [.BindingIdentifier]
  | .BindingRestElement | .ForBinding | .CatchParameter =>
    chain n args [.BindingIdentifier,.BindingPattern]
  | .FormalParameter => chain n args [.BindingElement]
  | .UniqueFormalParameters => chain n args [.FormalParameters]
  | .FunctionRestParameter => chain n args [.BindingRestElement]
  | .PropertySetParameterList => chain n args [.FormalParameter]
  | .ArrowParameters => chain n args [.BindingIdentifier,.ArrowFormalParameters]
  | .ArrowFormalParameters => chain n args [.UniqueFormalParameters]
  | .AsyncArrowHead => chain n args [.ArrowFormalParameters]
  | .ImportedDefaultBinding | .NameSpaceImport => chain n args [.ImportedBinding]
  | _ => invalid n

end Declarations

/-- BoundNames on refined Parse Nodes. StringValue is independent of the
strict-mode and module early errors on the binding identifier itself. -/
def boundNames (tree : Node) : ModuleResult (List JSString) :=
  tree.fold Declarations.bindingStep

/-- The unrefined arrow cases require a derivation of the supplemental
grammar on the exact covered token span. A cover's expression children
cannot serve as a substitute for the parameter grammar. -/
inductive BoundNames (c : Config) : Node → List JSString → Prop where
  | direct (computed : boundNames tree = .ok names) : BoundNames c tree names
  | arrow (cover : Node) (kind : cover.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
      (parse : Parse c .ArrowFormalParameters (arrowArgs env) cover.span)
      (computed : boundNames (root parse) = .ok names) :
      BoundNames c (.production .ArrowParameters ts env [cover]) names
  | asyncArrow (cover : Node) (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
      (parse : Parse c .AsyncArrowHead [] cover.span)
      (computed : boundNames (root parse) = .ok names) :
      BoundNames c cover names

end Ecma262.Grammar
