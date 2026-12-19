module

public import Ecma262.Grammar.Declarations.Kind

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

namespace Declarations
open ModuleNames

/-- The node contributing a lexical name can differ from the declaration
instantiated in this scope. An import contributes names only. A named
default export contributes both its binding name and *default*, while
only the underlying declaration is instantiated. -/
structure Scope where
  lexicalSources : List Node := []
  lexical : List Node := []
  variables : List Node := []

def Scope.append (a b : Scope) : Scope where
  lexicalSources := a.lexicalSources ++ b.lexicalSources
  lexical := a.lexical ++ b.lexical
  variables := a.variables ++ b.variables

def Scope.onlyVars (s : Scope) : Scope := {variables := s.variables}

def Scope.decl (source part : Node) : Scope := {lexicalSources := [source],lexical := [part]}

/-- The top-level operations switch hoistable declarations to var scope.
They also retain the Declaration wrapper for lexical entries. -/
structure Scopes where
  normal : Scope
  top : Scope

def Scopes.same (s : Scope) : Scopes := ⟨s,s⟩
def Scopes.append (a b : Scopes) : Scopes :=
  ⟨a.normal.append b.normal,a.top.append b.top⟩

abbrev Result := ModuleResult Scopes
abbrev Children := List (NT × Node × Result)

private def empty : Result := .ok (.same {})
private def variables (xs : List Node) : Result := .ok (.same {variables := xs})

private def combine (a b : Result) : Result := do return (← a).append (← b)

private def statementItem (tree : Node) (children : Children) : Result := do
  match children with
  | [(.Statement,_,scope)] => scope
  | [(.Declaration,d,_)] =>
    let part ← declarationPart d
    let top : Scope := match d.children with
      | [.production .HoistableDeclaration ..] => {variables := [part]}
      | _ => .decl d d
    return ⟨.decl d part,top⟩
  | _ => invalid tree

private def exportScope (tree : Node) (children : Children) : Result := do
  match children with
  | [(.NamedExports,_,_)] | [(.ExportFromClause,_,_),(.FromClause,_,_)]
  | [(.ExportFromClause,_,_),(.FromClause,_,_),(.WithClause,_,_)] => empty
  | [(.VariableStatement,_,scope)] => scope
  | [(.Declaration,d,_)] | [(.HoistableDeclaration,d,_)] =>
    return .same (.decl tree (← declarationPart d))
  | [(.ClassDeclaration,d,_)] => return .same (.decl tree d)
  | [(.AssignmentExpression,_,_)] => return .same (.decl tree tree)
  | _ => invalid tree

private def labelItem (n : Node) (children : Children) : Result := do
  match children with
  | [(.FunctionDeclaration,decl,_)] =>
    return ⟨.decl decl decl,{variables := [decl]}⟩
  | [(.Statement,_,scope)] =>
    let s ← scope
    return ⟨s.normal.onlyVars,s.top.onlyVars⟩
  | _ => invalid n

/-- Crossing a statement boundary preserves only var-scoped entries.
For labels, StatementListItem and LabelledItem instead have explicit
rules, including the different treatment of a chain of nested labels. -/
private def statement (n : Node) (children : Children) : Result := do
  match children with
  | [(.EmptyStatement,_,_)] | [(.ExpressionStatement,_,_)] | [(.ContinueStatement,_,_)]
  | [(.BreakStatement,_,_)] | [(.ReturnStatement,_,_)] | [(.ThrowStatement,_,_)]
  | [(.DebuggerStatement,_,_)] => empty
  | [(.LabelledStatement,_,scope)] => scope
  | [(.BlockStatement,_,scope)] | [(.VariableStatement,_,scope)]
  | [(.IfStatement,_,scope)] | [(.BreakableStatement,_,scope)] | [(.WithStatement,_,scope)]
  | [(.TryStatement,_,scope)] => return .same (← scope).normal.onlyVars
  | _ => invalid n

private def bodyVars (s : Result) : Result := do variables (← s).normal.variables

/-- In the Annex B IfStatement productions each direct function arm is
processed as a block containing the declaration. No var entry escapes
from that block in VarScopedDeclarations. -/
private def ifArm (n : Node) : NT × Node × Result → Result
  | (.Statement,_,scope) => bodyVars scope
  | (.FunctionDeclaration,_,_) => empty
  | _ => invalid n

private def loopScope (n : Node) (children : Children) : Result := do
  let (.Statement,_,body) :: revHead := children.reverse | invalid n
  let head := revHead.reverse
  let rest := bodyVars body
  match n.symbol,head with
  | some .ForStatement,(.VariableDeclarationList,_,decls) :: _ => combine decls rest
  | some .ForStatement,[] | some .ForStatement,(.Expression,_,_) :: _
  | some .ForStatement,(.LexicalDeclaration,_,_) :: _ => rest
  | some .ForInOfStatement,[(.ForBinding,b,_),(_,_,_)] => combine (variables [b]) rest
  | some .ForInOfStatement,[(.BindingIdentifier,b,_),(.Initializer,_,_),(.Expression,_,_)] =>
    -- The Annex B initialized for-in head contributes the identifier itself.
    combine (variables [b]) rest
  | some .ForInOfStatement,[(.LeftHandSideExpression,_,_),(_,_,_)]
  | some .ForInOfStatement,[(.AssignmentPattern,_,_),(_,_,_)]
  | some .ForInOfStatement,[(.ForDeclaration,_,_),(_,_,_)] => rest
  | _,_ => invalid n

private def chain (n : Node) (args : Children) (allowed : List NT) : Result :=
  match args with
  | [(kind,_,s)] => if allowed.contains kind then s else invalid n
  | _ => invalid n

private def scopeList (n : Node) (args : Children) (kind item : NT) : Result :=
  match args with
  | [(x,_,s)] => if x == item then s else invalid n
  | [(x,_,a),(y,_,b)] => if x == kind && y == item then combine a b else invalid n
  | _ => invalid n

private def scopeStep (n : Node) (below : List Result) : Result := do
  let .production kind _ _ _ := n | invalid n
  let args := operands n below
  match kind with
  | .StatementList => scopeList n args kind .StatementListItem
  | .CaseClauses => scopeList n args kind .CaseClause
  | .ModuleItemList => scopeList n args kind .ModuleItem
  | .StatementListItem => statementItem n args
  | .Statement => statement n args
  | .VariableDeclarationList =>
    match args with
    | [(.VariableDeclaration,d,_)] => variables [d]
    | [(.VariableDeclarationList,_,ds),(.VariableDeclaration,d,_)] => combine ds (variables [d])
    | _ => invalid n
  | .VariableStatement =>
    let [(.VariableDeclarationList,_,s)] := args | invalid n
    s
  | .LabelledStatement =>
    let [(.LabelIdentifier,_,_),(.LabelledItem,_,s)] := args | invalid n
    s
  | .LabelledItem => labelItem n args
  | .Script => if n.children.isEmpty then empty else chain n args [.ScriptBody]
  | .Module => if n.children.isEmpty then empty else chain n args [.ModuleBody]
  | .Block | .DefaultClause =>
    match args with
    | [] => if n.children.length == 2 then empty else invalid n
    | [(.StatementList,_,s)] => return .same (← s).normal
    | _ => invalid n
  | .CaseBlock =>
    match args with
    | [] => if n.children.length == 2 then empty else invalid n
    | [(.CaseClauses,_,s)] | [(.DefaultClause,_,s)] => return .same (← s).normal
    | [(.CaseClauses,_,a),(.DefaultClause,_,b)] | [(.DefaultClause,_,a),(.CaseClauses,_,b)] =>
      return .same (← combine a b).normal
    | [(.CaseClauses,_,a),(.DefaultClause,_,b),(.CaseClauses,_,c)] =>
      return .same (← combine (combine a b) c).normal
    | _ => invalid n
  | .CaseClause =>
    match args with
    | [(.Expression,_,_)] => empty
    | [(.Expression,_,_),(.StatementList,_,s)] => return .same (← s).normal
    | _ => invalid n
  | .IfStatement =>
    match args with
    | [(.Expression,_,_),yes] => ifArm n yes
    | [(.Expression,_,_),yes,no] => combine (ifArm n yes) (ifArm n no)
    | _ => invalid n
  | .DoWhileStatement =>
    let [(.Statement,_,s),(.Expression,_,_)] := args | invalid n
    bodyVars s
  | .WhileStatement | .WithStatement =>
    let [(.Expression,_,_),(.Statement,_,s)] := args | invalid n
    bodyVars s
  | .ForStatement | .ForInOfStatement => loopScope n args
  | .SwitchStatement =>
    let [(.Expression,_,_),(.CaseBlock,_,s)] := args | invalid n
    bodyVars s
  | .TryStatement =>
    match args with
    | [(.Block,_,a),(.Catch,_,b)] | [(.Block,_,a),(.Finally,_,b)] =>
      bodyVars (combine a b)
    | [(.Block,_,a),(.Catch,_,b),(.Finally,_,c)] => bodyVars (combine (combine a b) c)
    | _ => invalid n
  | .Catch | .Finally =>
    match args with
    | [(.Block,_,s)] | [(.CatchParameter,_,_),(.Block,_,s)] => bodyVars s
    | _ => invalid n
  | .ScriptBody | .FunctionStatementList | .ClassStaticBlockStatementList =>
    match args with
    | [] => if kind == .ScriptBody then invalid n else empty
    | [(.StatementList,_,s)] => return .same (← s).top
    | _ => invalid n
  | .ConciseBody | .AsyncConciseBody =>
    match args with
    | [(.ExpressionBody,_,_)] => empty
    | [(.FunctionBody,_,s)] | [(.AsyncFunctionBody,_,s)] => s
    | _ => invalid n
  | .ModuleItem =>
    match args with
    | [(.ImportDeclaration,d,_)] => return .same {lexicalSources := [d]}
    | [(.StatementListItem,_,s)] | [(.ExportDeclaration,_,s)] => return .same (← s).normal
    | _ => invalid n
  | .ExportDeclaration => exportScope n args
  | .ModuleBody => chain n args [.ModuleItemList]
  | .FunctionBody => chain n args [.FunctionStatementList]
  | .ClassStaticBlockBody => chain n args [.ClassStaticBlockStatementList]
  | .ClassStaticBlock => chain n args [.ClassStaticBlockBody]
  | .GeneratorBody | .AsyncFunctionBody | .AsyncGeneratorBody => chain n args [.FunctionBody]
  | .BlockStatement => chain n args [.Block]
  | .BreakableStatement => chain n args [.IterationStatement,.SwitchStatement]
  | .IterationStatement =>
    chain n args [.DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement]
  | _ => invalid n

def scopes (tree : Node) : Result := tree.fold scopeStep

def namesOf (sources : List Node) : Names := do
  return (← sources.mapM boundNames).flatten

end Declarations

open Declarations

def lexicallyDeclaredNames (tree : Node) : ModuleResult (List JSString) := do
  namesOf (← scopes tree).normal.lexicalSources

def lexicallyScopedDeclarations (tree : Node) : ModuleResult (List Node) := do
  return (← scopes tree).normal.lexical

def varDeclaredNames (tree : Node) : ModuleResult (List JSString) := do
  namesOf (← scopes tree).normal.variables

def varScopedDeclarations (tree : Node) : ModuleResult (List Node) := do
  return (← scopes tree).normal.variables

def topLevelLexicallyDeclaredNames (tree : Node) : ModuleResult (List JSString) := do
  namesOf (← scopes tree).top.lexicalSources

def topLevelLexicallyScopedDeclarations (tree : Node) : ModuleResult (List Node) := do
  return (← scopes tree).top.lexical

def topLevelVarDeclaredNames (tree : Node) : ModuleResult (List JSString) := do
  namesOf (← scopes tree).top.variables

def topLevelVarScopedDeclarations (tree : Node) : ModuleResult (List Node) := do
  return (← scopes tree).top.variables

end Ecma262.Grammar
