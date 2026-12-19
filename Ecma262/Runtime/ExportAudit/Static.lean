module

public import Ecma262.Runtime.ExportAudit.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ModuleNames

set_option maxRecDepth 8192

def Pair.entry (request : Option ModuleRequest) (p : Pair) : ModuleResult ExportEntry := do
  let original ← p.source.read
  let external ← p.destination.read
  match request with
  | none => return .localBinding original external
  | some req => return .indirect req (.named original) external

def Remote.entries (req : ModuleRequest) : Remote → ModuleResult (List ExportEntry)
  | .star => .ok [.star req]
  | .namespaceObject name => do return [.indirect req .namespaceObject (← name.read)]
  | .named ps => ps.mapM (Pair.entry (some req))

def Remote.names : Remote → ModuleResult (List JSString)
  | .star => .ok []
  | .namespaceObject name => do return [← name.read]
  | .named ps => ps.mapM fun p => p.destination.read

variable {n : Node} {ps : List Pair} {kind : Remote} {form : Form}

private def nodeEntry (request : Option ModuleRequest) (nodes : Node × Node) :
    ModuleResult ExportEntry := do
  let original ← exportName nodes.1
  let external ← exportName nodes.2
  match request with
  | none => return .localBinding original external
  | some req => return .indirect req (.named original) external

private theorem map_entries (request : Option ModuleRequest) (ps : List Pair) :
    (ps.map Pair.nodes).mapM (nodeEntry request) = ps.mapM (Pair.entry request) := by
  rw [List.mapM_map]
  congr 1
  funext p
  simp only [Function.comp_apply,nodeEntry,Pair.nodes,Spelling.exportName,Pair.entry]

private theorem sources (ps : List Pair) :
    (ps.map Pair.nodes).mapM (fun p => exportName p.1) = ps.mapM (fun p => p.source.read) := by
  rw [List.mapM_map]
  congr 1
  funext p
  exact p.source.exportName

private theorem destinations (ps : List Pair) :
    (ps.map Pair.nodes).mapM (fun p => exportName p.2) = ps.mapM (fun p => p.destination.read) := by
  rw [List.mapM_map]
  congr 1
  funext p
  exact p.destination.exportName

theorem Named.entries (f : Named n ps) (request : Option ModuleRequest) :
    exportEntriesForModule n request = ps.mapM (Pair.entry request) := by
  have eq : exportEntriesForModule n request = (do
      (← namedExportPairs n).mapM (nodeEntry request) : ModuleResult _) := by cases f <;> rfl
  rw [eq,f.pairs]
  exact map_entries request ps

theorem Named.bindings (f : Named n ps) :
    exportedBindings n = ps.mapM (fun p => p.source.read) := by
  have eq : exportedBindings n = (do
      (← namedExportPairs n).mapM (fun p => exportName p.1) : ModuleResult _) := by cases f <;> rfl
  rw [eq,f.pairs]
  exact sources ps

theorem Named.names (f : Named n ps) :
    exportedNames n = ps.mapM (fun p => p.destination.read) := by
  have eq : exportedNames n = (do
      (← namedExportPairs n).mapM (fun p => exportName p.2) : ModuleResult _) := by cases f <;> rfl
  rw [eq,f.pairs]
  exact destinations ps

theorem From.entries (f : From n kind) (req : ModuleRequest) :
    exportEntriesForModule n (some req) = kind.entries req := by
  cases f with
  | star => rfl
  | namespaceObject x =>
    simp only [exportEntriesForModule,Remote.entries,Spelling.exportName]
  | named body =>
    have eq := body.entries (some req)
    cases body <;> exact eq

theorem From.names (f : From n kind) : exportedNames n = kind.names := by
  cases f with
  | star => rfl
  | namespaceObject x =>
    simp only [exportedNames,Remote.names,Spelling.exportName]
  | named body =>
    have eq := body.names
    cases body <;> exact eq

def localSyntax (ps : List Pair) : ModuleResult ModuleSyntax := do
  checkSources ps
  let entries ← ps.mapM (Pair.entry none)
  let bindings ← ps.mapM (fun p => p.source.read)
  return {exports := entries,exportedBindings := bindings}

def remoteSyntax (src : Node) (attrs : Option Node) (kind : Remote) :
    ModuleResult ModuleSyntax := do
  let req ← requestFrom src attrs
  let entries ← kind.entries req
  return {requests := [req],exports := entries}

def directSyntax (names : List JSString) : ModuleSyntax :=
  {exports := names.map (fun x => .localBinding x x),exportedBindings := names}

/-- Decode each source and destination separately. An invalid local source
precedes entry construction. A remote clause never applies that restriction. -/
def Form.analyze : Form → ModuleResult ModuleSyntax
  | .localList _ ps => localSyntax ps
  | .fromModule _ kind src attrs => remoteSyntax src attrs kind
  | .direct decl => do return directSyntax (← declarationBoundNames decl)
  | .defaultDeclaration decl => do
    let [name] ← declarationBoundNames decl | invalid decl
    return defaultSyntax name
  | .defaultExpression _ => .ok (defaultSyntax syntheticDefault)

private theorem local_eq (f : Named n ps) (a b ts : Stream) (ρ : Env) :
    exportDeclarationSyntax (.production .ExportDeclaration ts ρ [.terminal a,n,.terminal b]) =
      localSyntax ps := by
  have eq : exportDeclarationSyntax
      (.production .ExportDeclaration ts ρ [.terminal a,n,.terminal b]) = (do
        checkLocalReferences n
        let entries ← exportEntriesForModule n none
        let bindings ← (← namedExportPairs n).mapM (fun p => exportName p.1)
        return {exports := entries,exportedBindings := bindings} : ModuleResult ModuleSyntax) := by
    cases f <;> rfl
  rw [eq,f.check,f.entries,f.pairs]
  simp only [localSyntax,Bind.bind,Except.bind,sources]

private theorem remote_eq (f : From n kind) (src : Node) (attrs : Option Node) :
    (do
      let req ← requestFrom src attrs
      let entries ← exportEntriesForModule n (some req)
      return {requests := [req],exports := entries} : ModuleResult ModuleSyntax) =
    remoteSyntax src attrs kind := by simp only [remoteSyntax,f.entries]

theorem Declaration.analyze (h : Declaration n form) :
    exportDeclarationSyntax n = form.analyze := by
  cases h with
  | fromModule clause =>
    have eq := remote_eq clause
    cases clause <;> exact eq _ none
  | withAttributes clause =>
    have eq := remote_eq clause
    cases clause <;> exact eq _ (some _)
  | localList names => exact local_eq names _ _ _ _
  | direct tag | defaultDeclaration tag => rcases tag with rfl|rfl <;> rfl
  | defaultExpression => rfl

theorem Declaration.entries (h : Declaration n form) :
    moduleSyntax n = form.analyze := by
  rw [← h.analyze]
  cases h <;> rfl

theorem Declaration.operations (h : Declaration n form) {m : ModuleSyntax}
    (ok : form.analyze = .ok m) :
    exportEntries n = .ok m.exports ∧ exportedBindings n = .ok m.exportedBindings ∧
    exportedNames n = .ok m.exportedNames ∧ moduleRequests n = .ok m.requests := by
  have eq := h.entries.trans ok
  have general : exportedBindings n = (do return (← moduleSyntax n).exportedBindings) ∧
      exportedNames n = (do return (← moduleSyntax n).exportedNames) := by
    cases h <;> exact ⟨rfl,rfl⟩
  rw [general.1,general.2]
  unfold exportEntries moduleRequests
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem generated_semantics (d : Parse c .ExportDeclaration args ts) :
    ∃ form, Declaration (root d) form ∧ moduleSyntax (root d) = form.analyze := by
  obtain ⟨_,h⟩ := generated d
  exact ⟨_,h,h.entries⟩

end Ecma262.Runtime.ExportAudit
