module

public import Ecma262.Runtime.ImportAudit.Retention

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar Declarations SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Import-only modules use precisely the imported locals as lexical
names. They contain no declarations instantiated by ordinary evaluation. -/
structure Isolated (tree : Node) (rs : List Raw) : Prop where
  entries : (do return (← moduleSyntax tree).imports : ModuleResult (List ImportEntry)) = records rs
  scope : ∀ m, moduleSyntax tree = .ok m →
    ∃ ds, scopes tree = .ok (.same {lexicalSources := ds}) ∧
      namesOf ds = .ok (importedLocalNames m.imports)

theorem Row.isolated (row : Row b rs) (only : Only (b.node .ModuleItem)) :
    Isolated (b.node .ModuleItem) rs := by
  cases row with
  | @declaration b raw _ _ d _ =>
    constructor
    · change (do return (← moduleSyntax (b.node .ImportDeclaration)).imports :
        ModuleResult (List ImportEntry)) = records [raw]
      rw [d.syntax]
      simp only [records,List.mapM_cons,List.mapM_nil,bind_assoc,pure_bind]
      cases check raw <;> simp [Bind.bind,pure,Except.bind,Except.pure]
    · intro m ok
      obtain ⟨_,_,_,decoded,_⟩ := d.valid ok
      refine ⟨[b.node .ImportDeclaration],rfl,?_⟩
      simp [namesOf,d.names decoded]
  | statement | exported =>
    obtain ⟨_,bad⟩ := only _ (.head _)
    cases bad

private theorem combined {a b : Branch} (left : Isolated (a.node .ModuleItemList) xs)
    (right : Isolated (b.node .ModuleItem) ys) (ts : Stream) (ρ : Env) :
    Isolated (.production .ModuleItemList ts ρ [a.node .ModuleItemList,b.node .ModuleItem])
      (xs ++ ys) := by
  let x := a.node .ModuleItemList
  let y := b.node .ModuleItem
  let tree := Node.production .ModuleItemList ts ρ [x,y]
  have syntax_eq : moduleSyntax tree =
      (do return (← moduleSyntax x).append (← moduleSyntax y)) := rfl
  have scope_eq : scopes tree = (do return (← scopes x).append (← scopes y)) := rfl
  change Isolated tree _
  constructor
  · have concat : records (xs ++ ys) = (do return (← records xs) ++ (← records ys)) := by
      simp only [records,List.mapM_append,bind_assoc,pure_bind,List.flatMap_append]
    rw [concat,← left.entries,← right.entries,syntax_eq]
    simp only [bind_assoc,pure_bind]
    rfl
  · intro m ok
    rw [syntax_eq] at ok
    simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rename_i l first _ r last
    obtain ⟨ds,sl,nl⟩ := left.scope l first
    obtain ⟨es,sr,nr⟩ := right.scope r last
    refine ⟨ds ++ es,?_,?_⟩
    · rw [scope_eq]
      unfold x y
      rw [sl,sr]
      rfl
    · have concat : namesOf (ds ++ es) = (do return (← namesOf ds) ++ (← namesOf es)) := by
        simp only [namesOf,List.mapM_append,bind_assoc,pure_bind,List.flatten_append]
      rw [concat,nl,nr]
      simp [importedLocalNames,ModuleSyntax.append]
      rfl

theorem Rows.isolated (rows : Rows b rs) (only : Only (b.node .ModuleItemList)) :
    Isolated (b.node .ModuleItemList) rs := by
  induction rows with
  | first item =>
    have ok := item.isolated (fun _ m => only _ (List.mem_append_left _ m))
    exact ⟨ok.entries,ok.scope⟩
  | more _ item ih =>
    exact combined (ih (fun _ m => only _ (List.mem_append_left _ m)))
      (item.isolated (fun _ m => only _ (List.mem_append_right _ (List.mem_append_left _ m)))) _ _

theorem Module.isolated (form : Module tree rs) (only : Only tree) : Isolated tree rs := by
  cases form with
  | empty => exact ⟨rfl,fun m ok => by cases ok; exact ⟨[],rfl,rfl⟩⟩
  | body items =>
    have ok := items.isolated (fun _ m => only _ (List.mem_append_left _ (List.mem_append_left _ m)))
    exact ⟨ok.entries,ok.scope⟩

/-- A failed check in any import propagates to the module header, even
when the declaration is not first. No parse failure is reclassified. -/
theorem Module.header_error (form : Module tree rs) (only : Only tree)
    (bad : records rs = .error e) : checkTopLevel .module tree = .error e := by
  have iso := form.isolated only
  rw [← iso.entries] at bad
  cases form with
  | empty => contradiction
  | body items =>
    simp only [Bind.bind,Except.bind,pure,Except.pure] at bad
    split at bad <;> try contradiction
    cases bad
    rename_i parsed
    simp only [checkTopLevel,parsed]
    rfl

/-- Distinctness is tested across declarations as well as within each
clause. Even a purely side-effect import in between contributes no name. -/
theorem Module.header_duplicate (form : Module tree rs) (only : Only tree)
    (read : records rs = .ok es) (dup : ¬(importedLocalNames es).Nodup) :
    checkTopLevel .module tree = .error .syntaxError := by
  have iso := form.isolated only
  rw [← iso.entries] at read
  cases form with
  | empty => cases read; exact (dup List.nodup_nil).elim
  | @body b rs ts ρ us σ items =>
    let body := Node.production .ModuleBody us σ [b.node .ModuleItemList]
    let root := Node.production .Module ts ρ [body]
    simp only [Bind.bind,Except.bind,pure,Except.pure] at read
    split at read <;> try contradiction
    cases read
    rename_i m parsed
    obtain ⟨ds,sc,nm⟩ := iso.scope m parsed
    have lexical : lexicallyDeclaredNames body = .ok (importedLocalNames m.imports) := by
      change lexicallyDeclaredNames root = _
      unfold lexicallyDeclaredNames root body
      rw [sc]; exact nm
    have vars : varDeclaredNames body = .ok [] := by
      change varDeclaredNames root = _
      unfold varDeclaredNames root body
      rw [sc]; rfl
    have invalid : m.validNames (importedLocalNames m.imports) [] = false := by
      simp [ModuleSyntax.validNames,dup]
    unfold body at lexical vars
    simp only [checkTopLevel,parsed,Bind.bind,Except.bind,lexical,vars,invalid]
    rfl

end Ecma262.Runtime.ImportAudit
