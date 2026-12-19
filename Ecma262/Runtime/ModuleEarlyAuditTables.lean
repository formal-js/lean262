module

public import Ecma262.Grammar.ModuleEarlyAudit
public import Ecma262.Runtime.ImportAudit
public import Ecma262.Runtime.ExportAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleEarlyAudit
open Grammar SourceCode Grammar.ModuleEarlyAudit ImportAudit ExportAudit
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {m n : ModuleSyntax} {tree : Node} {p a : ExportPartition}

private theorem row (item : ImportAudit.Row b xs)
    (ok : moduleSyntax (b.node .ModuleItem) = .ok m) : Covered m := by
  cases item with
  | declaration decl _ =>
    obtain ⟨_,eq,_⟩ := decl.valid ok
    rw [eq]; exact fun _ h => nomatch h
  | statement => cases ok; exact fun _ h => nomatch h
  | exported b => exact export_covered (n := b.node .ExportDeclaration) ok

private theorem joined (l : Covered m) (r : Covered n)
    (lm : Requests m) (rn : Requests n) : Covered (m.append n) := by
  intro e mem
  rcases List.mem_append.mp mem with left|right
  · specialize l e left
    cases e with
    | localBinding => exact List.mem_append.mpr (.inl l)
    | _ => exact (lm.members rn _).mpr (.inl l)
  · specialize r e right
    cases e with
    | localBinding => exact List.mem_append.mpr (.inr r)
    | _ => exact (lm.members rn _).mpr (.inr r)

private theorem rows (layout : Rows b xs)
    (ok : moduleSyntax (b.node .ModuleItemList) = .ok m) : Covered m := by
  induction layout generalizing m with
  | first item => exact row item ok
  | @more prev xs b ys _ _ prior item ih =>
    change (do return (← moduleSyntax (prev.node .ModuleItemList)).append (← moduleSyntax (b.node .ModuleItem)) : ModuleResult ModuleSyntax) = .ok m at ok
    simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i left
    split at ok <;> try contradiction
    rename_i right
    cases ok
    exact joined (ih left) (row item right) (prior.requests left) (item.requests right)

theorem covered (layout : ImportAudit.Module tree xs) (ok : moduleSyntax tree = .ok m) :
    Covered m := by
  cases layout with
  | empty => cases ok; exact fun _ h => nomatch h
  | body items => exact rows items ok

def named (part : ExportPartition) :=
  part.localEntries.filterMap ExportEntry.exportName ++
    part.indirectEntries.filterMap ExportEntry.exportName

/-- Moving an imported local to IndirectExportEntries changes its binding
and request fields but retains its external name, with multiplicity. -/
theorem perm (scan : Scan imports rest a p) :
    (named p).Perm (named a ++ rest.filterMap ExportEntry.exportName) := by
  induction scan with
  | endOfList => simp
  | keep _ _ ih =>
    simp only [named,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
      ExportEntry.exportName,List.append_assoc,List.singleton_append] at ih ⊢
    exact ih.trans (List.Perm.append_left _ List.perm_middle.symm)
  | rewrite _ _ ih | indirect _ ih | star _ ih =>
    simpa only [named,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
      ExportEntry.exportName,List.append_assoc,List.singleton_append] using ih

/-- Precisely which domain each lookup key must belong to, including
namespace re-exports and star exports that have no external name. -/
structure Targets (m : ModuleSyntax) (part : ExportPartition) : Prop where
  bound : ∀ e ∈ part.localEntries, ∃ name dst, e = .localBinding name dst ∧
    name ∈ m.exportedBindings ∧ name ∉ importedLocalNames m.imports
  routed : ∀ e ∈ part.indirectEntries, ∃ q src dst, e = .indirect q src dst ∧ q ∈ m.requests
  stars : ∀ e ∈ part.starEntries, ∃ q, e = .star q ∧ q ∈ m.requests

theorem targets (req : Requests m) (scan : Scan m.imports rest a p)
    (cov : ∀ e ∈ rest, Supported m e) (start : Targets m a) : Targets m p := by
  induction scan with
  | endOfList => exact start
  | keep fresh _ ih =>
    refine ih (fun e h => cov e (.tail _ h)) ⟨?_,start.routed,start.stars⟩
    intro e mem
    rcases List.mem_append.mp mem with prev|last
    · exact start.bound _ prev
    · cases List.mem_singleton.mp last; exact ⟨_,_,rfl,cov _ (.head _),fresh⟩
  | rewrite entry _ ih =>
    refine ih (fun e h => cov e (.tail _ h)) ⟨start.bound,?_,start.stars⟩
    intro e mem
    rcases List.mem_append.mp mem with prev|last
    · exact start.routed _ prev
    · cases List.mem_singleton.mp last; exact ⟨_,_,_,rfl,req.present _ entry⟩
  | indirect _ ih =>
    refine ih (fun e h => cov e (.tail _ h)) ⟨start.bound,?_,start.stars⟩
    intro e mem
    rcases List.mem_append.mp mem with prev|last
    · exact start.routed _ prev
    · cases List.mem_singleton.mp last; exact ⟨_,_,_,rfl,cov _ (.head _)⟩
  | star _ ih =>
    refine ih (fun e h => cov e (.tail _ h)) ⟨start.bound,start.routed,?_⟩
    intro e mem
    rcases List.mem_append.mp mem with prev|last
    · exact start.stars _ prev
    · cases List.mem_singleton.mp last; exact ⟨_,rfl,cov _ (.head _)⟩

end Ecma262.Runtime.ModuleEarlyAudit
