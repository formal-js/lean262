module

public import Ecma262.Runtime.ModuleCoverage.Parts
public import Ecma262.Runtime.StatementAudit.Evaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage
open Grammar SourceCode ScriptSyntax ExportAudit

/-- ImportDeclaration, export lists, star and named re-exports,
including namespace exports and arbitrary attributes. -/
def header : Node → Bool
  | .production .ImportDeclaration .. => true
  | .production .ExportDeclaration _ _ (_ :: next :: _) =>
    next.symbol == some .NamedExports || next.symbol == some .ExportFromClause
  | _ => false

def HeaderOnly (n : Node) : Prop := ∀ item ∈ ModuleBody.items n, header item = true

def empty : ScriptBody := {code := .empty}

variable {r : Realm} {opts : Options} {n : Node} {src : Source} {xs : List Article}

private theorem empty_item (item : Item n a) (ok : header a.node = true)
    (r : Realm) (opts : Options) (i : Nat) : a.compile r opts i = .ok empty := by
  cases item with
  | ordinary => contradiction
  | imported => rfl
  | exported decl =>
    cases decl with
    | direct kind => rcases kind with rfl|rfl <;> contradiction
    | defaultExpression | defaultDeclaration => contradiction
    | _ => rfl

private theorem article (doc : Document n xs) (m : a ∈ xs) : ∃ part, Item part a := by
  cases doc with
  | empty => cases m
  | body list =>
    induction list with
    | first item => cases List.mem_singleton.mp m; exact ⟨_,item⟩
    | more _ item ih =>
      rcases List.mem_append.mp m with old|new
      · exact ih old
      · cases List.mem_singleton.mp new; exact ⟨_,item⟩

theorem header_items (doc : Document n xs) (ok : HeaderOnly n) (r : Realm) (opts : Options) :
    translateItems r opts xs = .ok (List.replicate xs.length empty) := by
  have point (a : Article) (m : a ∈ xs) (i : Nat) : a.compile r opts i = .ok empty := by
    obtain ⟨_,item⟩ := article doc m
    exact empty_item item (ok _ (doc.items.symm ▸ List.mem_map_of_mem m)) _ _ _
  clear doc ok
  unfold translateItems
  generalize 0 = start
  induction xs generalizing start with
  | nil => rfl
  | cons a rest ih =>
    rw [List.zipIdx_cons,List.mapM_cons,List.length_cons,List.replicate_succ]
    simp only [point a (.head _),ih (fun x m => point x (.tail _ m))]
    rfl

theorem header_run (r : Realm) (m : ModuleSyntax) (k : Nat) :
    let code := assembleCode r m (List.replicate k empty)
    code.declarations = [] ∧ code.variables = [] ∧
      code.run = .done (.normal (some .undefined)) := by
  have shape : (List.replicate k empty).flatMap blockDecls = [] ∧
      (List.replicate k empty).flatMap ScriptBody.variables = [] ∧
      sequence ((List.replicate k empty).map (·.run r)) = .done (.normal none) := by
    induction k with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,List.flatMap_cons,List.map_cons]
      refine ⟨ih.1,ih.2.1,?_⟩
      rw [StatementAudit.start,StatementAudit.cons]
      rw [StatementAudit.start] at ih
      exact ih.2.2
  obtain ⟨decls,vars,exec⟩ := shape
  refine ⟨by simp only [assembleCode,decls,List.map_nil],?_,?_⟩
  · simp only [assembleCode,blockVars,ScriptBody.list,vars]; rfl
  · have same : (ScriptBody.list (List.replicate k empty)).run r =
        sequence ((List.replicate k empty).map (·.run r)) := by
      simp only [ScriptBody.list,ScriptBody.run,IR.Stmt.denote,IR.Stmt.denoteAll_eq,List.map_map,
        Function.comp_def]
    simp only [assembleCode,ModuleBody.evaluation,same,exec]; rfl

/-- A module with only imports and export lists has an empty local
execution even when dependency loading and resolution are nontrivial.
The returned record retains the actual module requests and entries. -/
theorem store_header (ok : Accepted .module (sourceFeatures r opts) src n)
    (only : HeaderOnly n) {h : Heap} {id : ModuleId} (fresh : h.modules id = none)
    (δ : Dispatch) (host : Option Nat) :
    ∃ code : ModuleBody.Code, ∃ final s, moduleSyntax n = .ok code.entries ∧
      ModuleBody.compile r n opts = .ok code ∧ code.declarations = [] ∧ code.variables = [] ∧
      code.run = .done (.normal (some .undefined)) ∧
      Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id)) ∧
      final.modules id = some (SourceSuccess.record r host n code) ∧
      SourceRecord r src host opts (SourceSuccess.record r host n code) s ∧
      (SourceSuccess.record r host n code).view = .source (encode s) [] ∧
      ModuleResolution.sourceEntries (encode s) = some s := by
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  have clean : ∀ b ∈ List.replicate xs.length empty, Good b := by
    intro b m
    cases (List.mem_replicate.mp m).2
    exact ⟨rfl,rfl⟩
  obtain ⟨m,stat,compiled⟩ := assemble ok doc (header_items doc only r opts) clean
  obtain ⟨decls,vars,exec⟩ := header_run r m xs.length
  obtain ⟨final,ran,stored⟩ := SourceRejection.moduleStored (δ := δ) (host := host) ok compiled fresh
  obtain ⟨_,record,s,saved,rest⟩ := source_success ran
  cases saved.symm.trans stored
  exact ⟨_,final,s,stat,compiled,decls,vars,exec,ran,stored,rest⟩

end Ecma262.Runtime.ModuleCoverage
