import Ecma262.Grammar.ModuleSyntax

namespace Checks.ModuleSyntax
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem sorting_preserves_attributes (attrs : List ImportAttribute) :
    (sortAttributes attrs).Perm attrs := List.mergeSort_perm _ _

theorem permutation_same_request (name : JSString) {xs ys : List ImportAttribute}
    (perm : xs.Perm ys) : moduleRequestsEqual ⟨name,xs⟩ ⟨name,ys⟩ = true := by
  simp only [moduleRequestsEqual,beq_self_eq_true,perm.length_eq,Bool.true_and,List.all_eq_true,
    List.contains_iff_mem]
  exact fun _ mem => perm.mem_iff.mp mem

theorem request_first_wins (name : JSString) {xs ys : List ImportAttribute}
    (perm : xs.Perm ys) (before after : List ModuleRequest) :
    addModuleRequest (before ++ ⟨name,xs⟩ :: after) ⟨name,ys⟩ = before ++ ⟨name,xs⟩ :: after := by
  simp [addModuleRequest,permutation_same_request name perm.symm]

theorem check_supported (supported : List JSString) (attrs : List ImportAttribute) :
    allImportAttributesSupported supported attrs = true ↔ ∀ a ∈ attrs, a.key ∈ supported := by
  simp [allImportAttributesSupported]

theorem same_key_rejected (key x y : JSString) :
    validAttributeKeys [⟨key,x⟩,⟨key,y⟩] = false := by simp [validAttributeKeys]

theorem repeated_local_rejected (name : JSString) (a b : ImportName) (x y : ModuleRequest) :
    validImportBindings [⟨x,a,name⟩,⟨y,b,name⟩] = false := by
  simp [validImportBindings,importedLocalNames]

theorem imported_namespace_reexport (name external : JSString) (request : ModuleRequest) :
    partitionExports [⟨request,.namespaceObject,name⟩]
      [.localBinding name external,.star request] =
      {indirectEntries := [.indirect request .namespaceObject external],starEntries := [.star request]} := by
  simp [partitionExports]

theorem default_binding_distinct (name : JSString) (h : name ≠ syntheticDefault) :
    addSyntheticDefault [name] = [name,syntheticDefault] ∧
    addSyntheticDefault [syntheticDefault] = [syntheticDefault] := by
  simp [addSyntheticDefault,Ne.symm h]

theorem default_export_name_unique (x y : JSString) (lex vars : List JSString) :
    let m : Grammar.ModuleSyntax :=
      {exports := [.localBinding x moduleDefault, .localBinding y moduleDefault]}
    m.validNames lex vars = false := by
  simp [Grammar.ModuleSyntax.validNames,Grammar.ModuleSyntax.exportedNames,ExportEntry.exportName]

def cfg : Config := {strict := true,moduleGoal := true}
def kwImport : Token := ⟨[105,109,112,111,114,116],false,[]⟩
def kwExport : Token := ⟨[101,120,112,111,114,116],false,[]⟩
def star : Token := ⟨[42],false,[32]⟩
def kwAs : Token := ⟨[97,115],false,[32]⟩
def kwFrom : Token := ⟨[102,114,111,109],false,[32]⟩
def nameX : Token := ⟨[120],false,[32]⟩
def literal : Token := ⟨[34,112,34],false,[32]⟩
def semi : Token := ⟨[59],false,[]⟩
def p : JSString := ⟨[112],by decide⟩
def x : JSString := ⟨[120],by decide⟩

def stringToken (env : Env) :
    Derivation cfg (productions cfg) env [.call .StringLiteral []] (input literal.text) [] := by
  refine Derivation.call (part := input [34,112,34]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [34]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [112]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [34]) rfl .done)
  refine Derivation.call (part := input [112]) (ts := input [34]) (r := ⟨[],_,_⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact Derivation.call (part := input [112]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 112) rfl .done) rfl .done

def identifierToken (env : Env) :
    Derivation cfg (productions cfg) env [.call .IdentifierName []] (input nameX.text) [] := by
  refine Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 120) rfl .done) rfl .done

def sideEffect := [kwImport,literal,semi]
def namespaceImport := [kwImport,star,kwAs,nameX,kwFrom,literal,semi]

def sideEffectItem (env : Env) (rest : Stream) :
    Derivation cfg (productions cfg) env [.call .ModuleItem []] (sideEffect ++ rest) rest := by
  refine Derivation.call (part := sideEffect) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := sideEffect) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := kwImport) rfl ?_) rfl .done
  exact Derivation.call (part := [literal]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := literal) (stringToken _) .done)
    rfl (.skip (.word (t := semi) rfl .done))

def namespaceItem (env : Env) (rest : Stream) :
    Derivation cfg (productions cfg) env [.call .ModuleItem []] (namespaceImport ++ rest) rest := by
  refine Derivation.call (part := namespaceImport) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := namespaceImport) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kwImport) rfl ?_) rfl .done
  refine Derivation.call (part := [star,kwAs,nameX]) (ts := kwFrom :: literal :: semi :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [star,kwAs,nameX]) (ts := kwFrom :: literal :: semi :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (.word (t := star) rfl (.word (t := kwAs) rfl ?_)) rfl .done
    refine Derivation.call (part := [nameX]) (ts := kwFrom :: literal :: semi :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [nameX]) (ts := kwFrom :: literal :: semi :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := [nameX]) (ts := kwFrom :: literal :: semi :: rest)
      (r := ⟨[],_,_⟩) (.head _) (by simp) (.token (t := nameX) (identifierToken _) .done) rfl .done
  · refine Derivation.call (part := [kwFrom,literal]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := kwFrom) rfl ?_) rfl (.skip (.word (t := semi) rfl .done))
    exact Derivation.call (part := [literal]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.token (t := literal) (stringToken _) .done) rfl .done

def imports : Parse cfg .Module [] (sideEffect ++ namespaceImport) := by
  refine Derivation.call (part := sideEffect ++ namespaceImport) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := sideEffect ++ namespaceImport) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := sideEffect ++ namespaceImport) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := sideEffect) (ts := namespaceImport) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (sideEffectItem _ namespaceImport) rfl (namespaceItem _ [])

theorem repeated_request_one_import :
    moduleSyntax (root imports) =
      .ok {requests := [⟨p,[]⟩], imports := [⟨⟨p,[]⟩,.namespaceObject,x⟩]} := by rfl

def braceLeft : Token := ⟨[123],false,[]⟩
def braceRight : Token := ⟨[125],false,[]⟩
def comma : Token := ⟨[44],false,[]⟩
def colon : Token := ⟨[58],false,[]⟩
def kwWith : Token := ⟨[119,105,116,104],false,[32]⟩
def names := [braceLeft,literal,kwAs,nameX,comma,braceRight]

def namedExports : Parse cfg .NamedExports [] names := by
  refine Derivation.call (part := names) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := braceLeft) rfl ?_) rfl .done
  refine Derivation.call (part := [literal,kwAs,nameX]) (ts := [comma,braceRight]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.take (.word (t := comma) rfl (.word (t := braceRight) rfl .done)))
  refine Derivation.call (part := [literal,kwAs,nameX]) (ts := [comma,braceRight]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [literal]) (ts := [kwAs,nameX,comma,braceRight]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token (t := literal) (stringToken _) .done) rfl
    (.word (t := kwAs) rfl ?_)
  exact Derivation.call (part := [nameX]) (ts := [comma,braceRight]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := nameX) (identifierToken _) .done) rfl .done

theorem quoted_binding_only_reexport (request : ModuleRequest) :
    checkLocalReferences (root namedExports) = .error .syntaxError ∧
    exportEntriesForModule (root namedExports) (some request) =
      .ok [.indirect request (.named p) x] ∧
    exportedBindings (root namedExports) = .ok [p] ∧
    exportedNames (root namedExports) = .ok [x] := ⟨rfl,rfl,rfl,rfl⟩

def attributes := [kwWith,braceLeft,nameX,colon,literal,comma,literal,colon,literal,comma,braceRight]

def withClause : Parse cfg .WithClause [] attributes := by
  refine Derivation.call (part := attributes) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := kwWith) rfl (.word (t := braceLeft) rfl ?_)) rfl .done
  refine Derivation.call (part := [nameX,colon,literal,comma,literal,colon,literal])
    (ts := [comma,braceRight]) (r := ⟨[],_,.always⟩) (.tail _ (.head _))
    (by simp) ?_ rfl (.take (.word (t := comma) rfl (.word (t := braceRight) rfl .done)))
  refine Derivation.call (part := [nameX])
    (ts := [colon,literal,comma,literal,colon,literal,comma,braceRight]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := nameX) (identifierToken _) .done) rfl
    (.word (t := colon) rfl (.token (t := literal) (stringToken _) (.word (t := comma) rfl ?_)))
  refine Derivation.call (part := [literal,colon,literal]) (ts := [comma,braceRight])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [literal]) (ts := [colon,literal,comma,braceRight])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp)
    (.token (t := literal) (stringToken _) .done) rfl
    (.word (t := colon) rfl (.token (t := literal) (stringToken _) .done))

theorem sorted_with_clause :
    withClauseToAttributes (root withClause) = .ok [⟨p,p⟩,⟨x,p⟩] := by
  change Except.ok (sortAttributes [⟨x,p⟩,⟨p,p⟩]) = _
  simp [sortAttributes,p,x]
  decide

def surrogateToken : Token := ⟨[34,55296,34],false,[]⟩

def unpaired : Parse cfg .ModuleExportName [] [surrogateToken] := by
  refine Derivation.call (part := [surrogateToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token (t := surrogateToken) ?_ .done) rfl .done
  refine Derivation.call (part := input [34,55296,34]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [34]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [55296]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [34]) rfl .done)
  refine Derivation.call (part := input [55296]) (ts := input [34]) (r := ⟨[],_,_⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact Derivation.call (part := input [55296]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 55296) rfl .done) rfl .done

theorem unpaired_not_export_name :
    ModuleNames.exportName (root unpaired) = .error .syntaxError := by rfl

theorem invalid_tree_not_empty :
    moduleSyntax (.production .ModuleItem [] (fun _ => false) []) =
      .error (.invalidTree (some .ModuleItem)) := rfl

def kwDefault : Token := ⟨[100,101,102,97,117,108,116],false,[32]⟩
def kwClass : Token := ⟨[99,108,97,115,115],false,[32]⟩
def defaultClass := [kwExport,kwDefault,kwClass,nameX,braceLeft,braceRight]

def namedClass : Parse cfg .ExportDeclaration [] defaultClass := by
  refine Derivation.call (part := defaultClass) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp)
    (.word (t := kwExport) rfl (.word (t := kwDefault) rfl ?_)) rfl .done
  refine Derivation.call (part := [kwClass,nameX,braceLeft,braceRight]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := kwClass) rfl ?_) rfl .done
  refine Derivation.call (part := [nameX]) (ts := [braceLeft,braceRight])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl ?_
  · exact Derivation.call (part := [nameX]) (ts := [braceLeft,braceRight]) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.token (t := nameX) (identifierToken _) .done) rfl .done
  · exact Derivation.call (part := [braceLeft,braceRight]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.skip (.word (t := braceLeft) rfl (.skip (.word (t := braceRight) rfl .done))))
      rfl .done

theorem default_class_has_two_bindings_one_export :
    exportBoundNames (root namedClass) = .ok [x,syntheticDefault] ∧
    moduleSyntax (root namedClass) = .ok
      {exports := [.localBinding x moduleDefault],exportedBindings := [x,syntheticDefault]} := by
  exact ⟨rfl,rfl⟩

theorem request_distinct_attribute_value (name key a b : JSString) (ne : a ≠ b) :
    moduleRequestsEqual ⟨name,[⟨key,a⟩]⟩ ⟨name,[⟨key,b⟩]⟩ = false := by
  simp [moduleRequestsEqual,ne]

theorem missing_exported_local (name : JSString) (lex vars : List JSString)
    (noLex : name ∉ lex) (noVar : name ∉ vars) :
    let m : Grammar.ModuleSyntax := {exportedBindings := [name]}
    m.validNames lex vars = false := by
  simp [Grammar.ModuleSyntax.validNames,noLex,noVar]

end Checks.ModuleSyntax
