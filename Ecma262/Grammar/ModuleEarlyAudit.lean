module

public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ModuleEarlyAudit
open ModuleNames

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Every local export uses one of the module's actual ExportedBindings.
The remote and star cases name actual entries of ModuleRequests. -/
def Supported (m : ModuleSyntax) : ExportEntry → Prop
  | .localBinding source _ => source ∈ m.exportedBindings
  | .indirect q _ _ | .star q => q ∈ m.requests

def Covered (m : ModuleSyntax) : Prop := ∀ e ∈ m.exports, Supported m e

private def entry (req : Option ModuleRequest) (pair : Node × Node) :
    ModuleResult ExportEntry := do
  let src ← exportName pair.1
  let dst ← exportName pair.2
  match req with
  | none => return .localBinding src dst
  | some q => return .indirect q (.named src) dst

variable {m : ModuleSyntax} {n : Node} {exports : List ExportEntry} {q : ModuleRequest}
  {pairs : List (Node × Node)} {names : List JSString}

private theorem cons_ok {α β : Type} {f : α → ModuleResult β} {ys : List β} {x : α} {xs : List α}
    (ok : (x::xs).mapM f = .ok ys) :
    ∃ v rest, f x = .ok v ∧ xs.mapM f = .ok rest ∧ ys = v :: rest := by
  rw [List.mapM_cons] at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,by assumption,by assumption,rfl⟩

private theorem one {p : Node × Node} {r : Option ModuleRequest} {e}
    (act : entry r p = .ok e) :
    ∃ s d, exportName p.1 = .ok s ∧ e = match r with
      | none => .localBinding s d
      | some req => .indirect req (.named s) d := by
  cases r <;> simp only [entry,Bind.bind,Except.bind,pure,Except.pure] at act
  repeat' split at act
  all_goals first | contradiction | cases act; exact ⟨_,_,by assumption,rfl⟩

private theorem pairs_local (read : pairs.mapM (entry none) = .ok exports)
    (declared : pairs.mapM (fun pair => exportName pair.1) = .ok names) :
    Covered {exports, exportedBindings := names} := by
  induction pairs generalizing exports names with
  | nil => cases read; exact fun _ h => nomatch h
  | cons pair rest ih =>
    obtain ⟨e,es,he,tail,rfl⟩ := cons_ok read
    obtain ⟨x,xs,hx,more,rfl⟩ := cons_ok declared
    obtain ⟨s,d,hs,rfl⟩ := one he
    cases hx.symm.trans hs
    have restOk := ih tail more
    intro y mem
    rcases List.mem_cons.mp mem with eq|later
    · subst y; exact List.Mem.head _
    · specialize restOk _ later
      cases y <;> first | exact List.Mem.tail _ restOk | exact restOk

private theorem pairs_remote (read : pairs.mapM (entry (some q)) = .ok exports) :
    Covered {exports,requests := [q]} := by
  induction pairs generalizing exports with
  | nil => cases read; exact fun _ h => nomatch h
  | cons pair rest ih =>
    obtain ⟨e,es,he,tail,rfl⟩ := cons_ok read
    obtain ⟨s,d,hs,rfl⟩ := one he
    have restOk := ih tail
    intro y mem
    rcases List.mem_cons.mp mem with eq|later
    · subst y; exact List.Mem.head _
    · cases y <;> exact restOk _ later

private theorem remote (read : exportEntriesForModule n (some q) = .ok exports) :
    Covered {exports,requests := [q]} := by
  unfold exportEntriesForModule at read
  split at read
  · cases read; simp [Covered,Supported]
  · simp only [Bind.bind,Except.bind,pure,Except.pure] at read
    split at read <;> try contradiction
    cases read; simp [Covered,Supported]
  · change (do
      let ps ← namedExportPairs n
      ps.mapM (entry (some q)) : ModuleResult _) = _ at read
    simp only [Bind.bind,Except.bind] at read
    split at read <;> try contradiction
    exact pairs_remote read

private theorem named {ts ρ xs}
    (read : exportEntriesForModule (.production .NamedExports ts ρ xs) none = .ok exports)
    (ps : namedExportPairs (.production .NamedExports ts ρ xs) = .ok pairs)
    (source : pairs.mapM (fun p => exportName p.1) = .ok names) :
    Covered {exports,exportedBindings := names} := by
  change (do
    let ps ← namedExportPairs (.production .NamedExports ts ρ xs)
    ps.mapM (entry none) : ModuleResult _) = _ at read
  rw [ps] at read
  exact pairs_local read source

theorem export_covered (ok : exportDeclarationSyntax n = .ok m) : Covered m := by
  unfold exportDeclarationSyntax at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals first
    | exact remote (by assumption)
    | exact named (by assumption) (by assumption) (by assumption)
    | intro e mem; obtain ⟨_,found,rfl⟩ := List.mem_map.mp mem; exact found
    | simp [Covered,Supported,addSyntheticDefault] <;> split <;> simp
end Ecma262.Grammar.ModuleEarlyAudit
