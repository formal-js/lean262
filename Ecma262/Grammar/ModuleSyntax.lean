module

public import Ecma262.Grammar.ModuleNames
public import Ecma262.Grammar.ParseText

@[expose] public section

namespace Ecma262.Grammar
open ModuleNames

/-- WithEntries is right recursive and retains source order. Only the
enclosing WithClause sorts the result. Duplicate keys are an early error
checked separately after escape decoding. -/
def withClauseToAttributes (tree : Node) : ModuleResult (List ImportAttribute) :=
  tree.fold (α := ModuleResult (List ImportAttribute)) fun n below => do
    match n,below with
    | .production .WithClause _ _ [.terminal _,.terminal _,.terminal _],_ => return []
    | .production .WithClause _ _ [_,_,.production .WithEntries ..,_],[_,_,entries,_]
    | .production .WithClause _ _ [_,_,.production .WithEntries ..,_,_],[_,_,entries,_,_] =>
      return sortAttributes (← entries)
    | .production .WithEntries _ _ [key,_,value],_ =>
      return [⟨← attributeKey key,← string value⟩]
    | .production .WithEntries _ _ [key,_,value,_,.production .WithEntries ..],[_,_,_,_,rest] =>
      return ⟨← attributeKey key,← string value⟩ :: (← rest)
    | _,_ => invalid n

def validAttributeKeys (attributes : List ImportAttribute) : Bool :=
  decide (attributes.map ImportAttribute.key).Nodup

def requestFrom (source : Node) (clause : Option Node) : ModuleResult ModuleRequest := do
  let spec ← specifier source
  let attributes ← match clause with
    | none => pure []
    | some n@(.production .WithClause ..) => withClauseToAttributes n
    | some n => invalid n
  unless validAttributeKeys attributes do throw .syntaxError
  return ⟨spec,attributes⟩

def importEntriesForModule (tree : Node) (request : ModuleRequest) :
    ModuleResult (List ImportEntry) :=
  tree.fold (α := ModuleResult (List ImportEntry)) fun n below => do
    match n,below with
    | .production .ImportClause _ _ _,[clause]
    | .production .ImportsList _ _ _,[clause] => clause
    | .production .ImportClause _ _ _,[first,_,rest]
    | .production .ImportsList _ _ _,[first,_,rest] => return (← first) ++ (← rest)
    | .production .ImportedDefaultBinding _ _ [b],_ =>
      return [⟨request,.named moduleDefault,← importedBinding b⟩]
    | .production .NameSpaceImport _ _ [_,_,b],_ =>
      return [⟨request,.namespaceObject,← importedBinding b⟩]
    | .production .NamedImports _ _ [.terminal _,.terminal _],_ => return []
    | .production .NamedImports _ _ [_,.production .ImportsList ..,_],[_,entries,_]
    | .production .NamedImports _ _ [_,.production .ImportsList ..,_,_],[_,entries,_,_] => entries
    | .production .ImportSpecifier _ _ [b],_ =>
      let name ← importedBinding b
      return [⟨request,.named name,name⟩]
    | .production .ImportSpecifier _ _ [name,_,b],_ =>
      return [⟨request,.named (← exportName name),← importedBinding b⟩]
    | _,_ => invalid n

def validImportBindings (entries : List ImportEntry) : Bool :=
  decide (importedLocalNames entries).Nodup

def importDeclarationSyntax (tree : Node) : ModuleResult ModuleSyntax := do
  let (request,clause) ← match tree with
    | .production .ImportDeclaration _ _ [_,spec@(.production .ModuleSpecifier ..),_] =>
      pure (← requestFrom spec none,none)
    | .production .ImportDeclaration _ _ [_,spec@(.production .ModuleSpecifier ..),attrs,_] =>
      pure (← requestFrom spec (some attrs),none)
    | .production .ImportDeclaration _ _ [_,c@(.production .ImportClause ..),src,_] =>
      pure (← requestFrom src none,some c)
    | .production .ImportDeclaration _ _ [_,c@(.production .ImportClause ..),src,attrs,_] =>
      pure (← requestFrom src (some attrs),some c)
    | _ => invalid tree
  let imports ← match clause with
    | none => pure []
    | some c => importEntriesForModule c request
  unless validImportBindings imports do throw .syntaxError
  return {requests := [request],imports}

/-- Keep both parse nodes until local export references have been checked.
A quoted reference and an identifier can have the same StringValue. -/
def namedExportPairs (tree : Node) : ModuleResult (List (Node × Node)) :=
  tree.fold (α := ModuleResult (List (Node × Node))) fun n below => do
    match n,below with
    | .production .NamedExports _ _ [.terminal _,.terminal _],_ => return []
    | .production .NamedExports _ _ [_,.production .ExportsList ..,_],[_,entries,_]
    | .production .NamedExports _ _ [_,.production .ExportsList ..,_,_],[_,entries,_,_] => entries
    | .production .ExportFromClause _ _ [.production .NamedExports ..],[entries]
    | .production .ExportsList _ _ [.production .ExportSpecifier ..],[entries] => entries
    | .production .ExportsList _ _ [_,_,_],[first,_,next] => return (← first) ++ (← next)
    | .production .ExportSpecifier _ _ [src],_ => return [(src,src)]
    | .production .ExportSpecifier _ _ [src,_,dst],_ => return [(src,dst)]
    | _,_ => invalid n

def referencedBindings (tree : Node) : ModuleResult (List Node) := do
  let bindings ← match tree with
    | .production .ModuleExportName .. => pure [tree]
    | _ => List.map Prod.fst <$> namedExportPairs tree
  bindings.mapM fun n => do
    match n with
    | .production .ModuleExportName _ _ [t@(.token .IdentifierName ..)]
    | .production .ModuleExportName _ _ [t@(.token .StringLiteral ..)] => return t
    | _ => invalid n

def checkLocalReferences (tree : Node) : ModuleResult Unit := do
  for token in ← referencedBindings tree do localReference token

def exportEntriesForModule (tree : Node) (request : Option ModuleRequest) :
    ModuleResult (List ExportEntry) := do
  match tree with
  | .production .ExportFromClause _ _ [.terminal _] =>
    let some req := request | invalid tree
    return [.star req]
  | .production .ExportFromClause _ _ [.terminal _,.terminal _,name] =>
    let some req := request | invalid tree
    return [.indirect req .namespaceObject (← exportName name)]
  | _ =>
    (← namedExportPairs tree).mapM fun (src,dst) => do
      let original ← exportName src
      let exported ← exportName dst
      match request with
      | none => return .localBinding original exported
      | some req => return .indirect req (.named original) exported

def exportDeclarationSyntax (tree : Node) : ModuleResult ModuleSyntax := do
  let fromClause := fun clause src attrs => do
    let req ← requestFrom src attrs
    let entries ← exportEntriesForModule clause (some req)
    pure (ModuleSyntax.mk [req] [] entries [])
  match tree with
  | .production .ExportDeclaration _ _ [_,clause@(.production .ExportFromClause ..),src,_] =>
    fromClause clause src none
  | .production .ExportDeclaration _ _ [_,clause@(.production .ExportFromClause ..),src,attrs,_] =>
    fromClause clause src (some attrs)
  | .production .ExportDeclaration _ _ [_,names@(.production .NamedExports ..),_] =>
    checkLocalReferences names
    let entries ← exportEntriesForModule names none
    let exportedBindings ← (← namedExportPairs names).mapM (fun p => exportName p.1)
    return {exports := entries,exportedBindings}
  | .production .ExportDeclaration _ _ [_,decl@(.production .VariableStatement ..)]
  | .production .ExportDeclaration _ _ [_,decl@(.production .Declaration ..)] =>
    let names ← declarationBoundNames decl
    return {exports := names.map (fun s => .localBinding s s),exportedBindings := names}
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .HoistableDeclaration ..)]
  | .production .ExportDeclaration _ _ [_,_,decl@(.production .ClassDeclaration ..)] =>
    let [name] ← declarationBoundNames decl | invalid decl
    return {exports := [.localBinding name moduleDefault],exportedBindings := addSyntheticDefault [name]}
  | .production .ExportDeclaration _ _ [_,_,.production .AssignmentExpression ..,_] =>
    return {exports := [.localBinding syntheticDefault moduleDefault],exportedBindings := [syntheticDefault]}
  | _ => invalid tree

/-- The static operations on a parsed module share one traversal of its
item list. The first request wins. Import and export entries themselves
are concatenated without deduplication. Ordinary statement semantics are
separate from these operations. -/
def moduleSyntax (tree : Node) : ModuleResult ModuleSyntax :=
  tree.fold (α := ModuleResult ModuleSyntax) fun n below => do
    match n,below with
    | .production .Module _ _ [],_ => return {}
    | .production .Module _ _ [.production .ModuleBody ..],[m]
    | .production .ModuleBody _ _ [.production .ModuleItemList ..],[m]
    | .production .ModuleItemList _ _ [.production .ModuleItem ..],[m]
    | .production .ModuleItem _ _ [.production .ImportDeclaration ..],[m]
    | .production .ModuleItem _ _ [.production .ExportDeclaration ..],[m] => m
    | .production .ModuleItemList _ _ [.production .ModuleItemList ..,.production .ModuleItem ..],
      [prior,item] => return (← prior).append (← item)
    | .production .ModuleItem _ _ [.production .StatementListItem ..],_ => return {}
    | .production .ImportDeclaration ..,_ => importDeclarationSyntax n
    | .production .ExportDeclaration ..,_ => exportDeclarationSyntax n
    | _,_ => invalid n

def moduleRequests (tree : Node) : ModuleResult (List ModuleRequest) := do
  return (← moduleSyntax tree).requests

def importEntries (tree : Node) : ModuleResult (List ImportEntry) := do
  return (← moduleSyntax tree).imports

def exportEntries (tree : Node) : ModuleResult (List ExportEntry) := do
  return (← moduleSyntax tree).exports

def exportedNames (tree : Node) : ModuleResult (List JSString) := do
  match tree with
  | .production .ExportFromClause _ _ [.terminal _] => return []
  | .production .ExportFromClause _ _ [.terminal _,.terminal _,name] => return [← exportName name]
  | .production .ExportFromClause .. | .production .NamedExports ..
  | .production .ExportsList .. | .production .ExportSpecifier .. =>
    (← namedExportPairs tree).mapM (fun p => exportName p.2)
  | _ => return (← moduleSyntax tree).exportedNames

def exportedBindings (tree : Node) : ModuleResult (List JSString) := do
  match tree with
  | .production .NamedExports .. | .production .ExportsList .. | .production .ExportSpecifier .. =>
    (← namedExportPairs tree).mapM (fun p => exportName p.1)
  | _ => return (← moduleSyntax tree).exportedBindings

/-- This entry point retains the grammar and source provenance for the
module static semantics, including supplemental syntax refinements. -/
def moduleTextSyntax {c : Config} {source : Source} {tree : Node}
    (_ : TextDerivation c .Module [] source tree) : ModuleResult ModuleSyntax :=
  moduleSyntax tree

end Ecma262.Grammar
