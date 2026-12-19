module

public import Ecma262.Grammar.Literal
public import Ecma262.Environment

@[expose] public section

namespace Ecma262.Grammar

structure ImportAttribute where
  key : JSString
  value : JSString
  deriving DecidableEq

/-- The draft compares requests extensionally. Structural equality of two
records can distinguish the enumeration order of their attributes. -/
structure ModuleRequest where
  specifier : JSString
  attributes : List ImportAttribute := []
  deriving DecidableEq

structure LoadedModuleRequest extends ModuleRequest where
  target : ModuleId
  deriving DecidableEq

def moduleRequestsEqual (x y : ModuleRequest) : Bool :=
  x.specifier == y.specifier && x.attributes.length == y.attributes.length &&
    x.attributes.all (fun a => y.attributes.contains a)

def addModuleRequest (requests : List ModuleRequest) (request : ModuleRequest) : List ModuleRequest :=
  if requests.any (moduleRequestsEqual request) then requests else requests ++ [request]

def sortAttributes (attrs : List ImportAttribute) : List ImportAttribute :=
  attrs.mergeSort (fun a b => decide (a.key.val ≤ b.key.val))

/-- The host's list is a configuration value fixed across all requests. -/
structure ImportAttributeHost where
  supported : List JSString := []

def hostGetSupportedImportAttributes (host : ImportAttributeHost := {}) := host.supported

def allImportAttributesSupported (supported : List JSString) (attrs : List ImportAttribute) : Bool :=
  attrs.all fun a => supported.contains a.key

inductive ImportName where
  | named (name : JSString)
  | namespaceObject
  deriving DecidableEq

structure ImportEntry where
  request : ModuleRequest
  importName : ImportName
  localName : JSString
  deriving DecidableEq

def importedLocalNames (entries : List ImportEntry) : List JSString := entries.map (·.localName)

/-- For local exports the request and import name are null. Only a star
export has the all-but-default import name and a null export name. -/
inductive ExportEntry where
  | localBinding (localName exportName : JSString)
  | indirect (request : ModuleRequest) (importName : ImportName) (exportName : JSString)
  | star (request : ModuleRequest)
  deriving DecidableEq

def ExportEntry.exportName : ExportEntry → Option JSString
  | .localBinding _ name | .indirect _ _ name => some name
  | .star _ => none

structure ExportPartition where
  localEntries : List ExportEntry := []
  indirectEntries : List ExportEntry := []
  starEntries : List ExportEntry := []
  deriving DecidableEq

/-- ParseModule rewrites local re-exports of imported bindings, including
namespace imports, after collecting all import entries from the module. -/
def partitionExports (imports : List ImportEntry) (exports : List ExportEntry) : ExportPartition :=
  exports.foldl (fun acc entry =>
    match entry with
    | .star _ => {acc with starEntries := acc.starEntries ++ [entry]}
    | .indirect .. => {acc with indirectEntries := acc.indirectEntries ++ [entry]}
    | .localBinding name external =>
      match imports.find? (fun imp => imp.localName == name) with
      | none => {acc with localEntries := acc.localEntries ++ [entry]}
      | some i => {acc with indirectEntries :=
          acc.indirectEntries ++ [.indirect i.request i.importName external]}) {}

structure ModuleSyntax where
  requests : List ModuleRequest := []
  imports : List ImportEntry := []
  exports : List ExportEntry := []
  exportedBindings : List JSString := []
  deriving DecidableEq

def ModuleSyntax.append (a b : ModuleSyntax) : ModuleSyntax :=
  ⟨b.requests.foldl addModuleRequest a.requests, a.imports ++ b.imports,
    a.exports ++ b.exports, a.exportedBindings ++ b.exportedBindings⟩

def ModuleSyntax.exportedNames (m : ModuleSyntax) := m.exports.filterMap ExportEntry.exportName

/-- The caller supplies LexicallyDeclaredNames and VarDeclaredNames of the
whole module item list, including ordinary statement list items. -/
def ModuleSyntax.validNames (m : ModuleSyntax) (allLexical allVar : List JSString) : Bool :=
  decide allLexical.Nodup && !allLexical.any allVar.contains && decide m.exportedNames.Nodup &&
    m.exportedBindings.all (fun name => allLexical.contains name || allVar.contains name)

end Ecma262.Grammar
