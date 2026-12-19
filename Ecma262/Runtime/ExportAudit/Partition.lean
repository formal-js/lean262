module

public import Ecma262.Grammar.ModuleSyntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar

/-- The four independent name restrictions in the ModuleBody early errors. -/
structure Names (m : ModuleSyntax) (lex vars : List JSString) : Prop where
  unique : lex.Nodup
  disjoint : ∀ name ∈ lex, name ∉ vars
  external : m.exportedNames.Nodup
  declared : ∀ name ∈ m.exportedBindings, name ∈ lex ∨ name ∈ vars

theorem validNames (m : ModuleSyntax) (lex vars : List JSString) :
    m.validNames lex vars = true ↔ Names m lex vars := by
  simp only [ModuleSyntax.validNames, Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.any_eq_false,List.all_eq_true,
    Bool.or_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

def defaultSyntax (x : JSString) : ModuleSyntax :=
  { exports := [.localBinding x moduleDefault], exportedBindings := addSyntheticDefault [x] }

/-- A named default declaration contributes two names to static scope,
but only the source name to environment instantiation. Using the latter
list as LexicallyDeclaredNames would reject a valid module. -/
theorem named_default (name : JSString) (ne : name ≠ syntheticDefault) :
    (defaultSyntax name).validNames [name,syntheticDefault] [] = true ∧
    (defaultSyntax name).validNames [name] [] = false ∧
    (defaultSyntax name).exportedNames = [moduleDefault] := by
  simp [defaultSyntax,ModuleSyntax.validNames,ModuleSyntax.exportedNames,
    ExportEntry.exportName,addSyntheticDefault,ne,Ne.symm ne]

theorem anonymous_default :
    (defaultSyntax syntheticDefault).validNames [syntheticDefault] [] = true ∧
    (defaultSyntax syntheticDefault).exportedNames = [moduleDefault] := ⟨rfl,rfl⟩

theorem duplicate_default (x y : JSString) (lex vars : List JSString) :
    ((defaultSyntax x).append (defaultSyntax y)).validNames lex vars = false := by
  simp [defaultSyntax,ModuleSyntax.append,ModuleSyntax.validNames,
    ModuleSyntax.exportedNames,ExportEntry.exportName]

variable {imports : List ImportEntry} {exports : List ExportEntry}
  {start finish : ExportPartition}

/-- There is a unique import entry for each imported local in a well-formed
module. This characterization does not depend on the implementation's
search order. -/
theorem imported_iff {name : JSString} {i : ImportEntry}
    (unique : (importedLocalNames imports).Nodup) :
    imports.find? (fun j => j.localName == name) = some i ↔
      i ∈ imports ∧ i.localName = name := by
  refine ⟨fun h => ⟨List.mem_of_find?_eq_some h,by have found := List.find?_some h; exact eq_of_beq found⟩,?_⟩
  rintro ⟨mem,rfl⟩
  induction imports with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : j.localName ≠ i.localName := fun e =>
        fresh (List.mem_map.mpr ⟨i,later,e.symm⟩)
      rw [List.find?_cons,show (j.localName == i.localName) = false from beq_eq_false_iff_ne.mpr ne]
      exact ih tail later

theorem unimported_iff {name : JSString} :
    imports.find? (fun j => j.localName == name) = none ↔
      name ∉ importedLocalNames imports := by
  simp only [List.find?_eq_none,importedLocalNames,List.mem_map,not_exists,not_and,beq_iff_eq]

/-- ParseModule's ordered scan. Local re-exports use the import from
the complete module, even when the import follows this export.
The imported case covers both a binding and a namespace object. -/
inductive Scan (imports : List ImportEntry) :
    List ExportEntry → ExportPartition → ExportPartition → Prop where
  | endOfList : Scan imports [] a a
  | keep (fresh : n ∉ importedLocalNames imports)
      (tail : Scan imports xs {a with localEntries := a.localEntries ++ [.localBinding n e]} b) :
      Scan imports (.localBinding n e :: xs) a b
  | rewrite (entry : i ∈ imports)
      (tail : Scan imports xs {a with indirectEntries := a.indirectEntries ++
        [.indirect i.request i.importName e]} b) :
      Scan imports (.localBinding i.localName e :: xs) a b
  | indirect (tail : Scan imports xs {a with indirectEntries := a.indirectEntries ++
        [.indirect req original e]} b) :
      Scan imports (.indirect req original e :: xs) a b
  | star (tail : Scan imports xs {a with starEntries := a.starEntries ++ [.star req]} b) :
      Scan imports (.star req :: xs) a b

private def step (imports : List ImportEntry) (acc : ExportPartition) (entry : ExportEntry) : ExportPartition :=
  match entry with
  | .star _ => {acc with starEntries := acc.starEntries ++ [entry]}
  | .indirect .. => {acc with indirectEntries := acc.indirectEntries ++ [entry]}
  | .localBinding name external =>
    match imports.find? (fun imp => imp.localName == name) with
    | none => {acc with localEntries := acc.localEntries ++ [entry]}
    | some i => {acc with indirectEntries :=
        acc.indirectEntries ++ [.indirect i.request i.importName external]}

private theorem scan_fold (imports : List ImportEntry) (xs : List ExportEntry)
    (a : ExportPartition) : Scan imports xs a (xs.foldl (step imports) a) := by
  induction xs generalizing a with
  | nil => exact .endOfList
  | cons x xs ih =>
    cases x with
    | star => exact .star (ih _)
    | indirect => exact .indirect (ih _)
    | localBinding n e =>
      rw [List.foldl_cons,step]
      cases f : imports.find? (fun i => i.localName == n) with
      | none => exact .keep (unimported_iff.mp f) (ih _)
      | some i =>
        have eq : i.localName = n := by have found := List.find?_some f; exact eq_of_beq found
        subst n
        exact .rewrite (List.mem_of_find?_eq_some f) (ih _)

theorem partition_scan (imports : List ImportEntry) (exports : List ExportEntry) :
    Scan imports exports {} (partitionExports imports exports) := scan_fold imports exports {}

private theorem Scan.fold (h : Scan imports exports start finish)
    (unique : (importedLocalNames imports).Nodup) :
    exports.foldl (step imports) start = finish := by
  induction h with
  | endOfList => rfl
  | star _ ih | indirect _ ih => exact ih
  | keep fresh _ ih =>
    rw [List.foldl_cons,step,unimported_iff.mpr fresh]
    exact ih
  | rewrite entry _ ih =>
    rw [List.foldl_cons,step,(imported_iff unique).mpr ⟨entry,rfl⟩]
    exact ih

theorem partition_iff (unique : (importedLocalNames imports).Nodup) :
    partitionExports imports exports = finish ↔ Scan imports exports {} finish :=
  ⟨fun h => h ▸ partition_scan _ _,fun h => h.fold unique⟩

end Ecma262.Runtime.ExportAudit
