module

public import Ecma262.Runtime.ImportAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Raw.read (x : Raw) := request x.src x.attrs

private theorem Row.read (row : Row b rs) (ok : moduleSyntax (b.node .ModuleItem) = .ok m) :
    ∃ qs, rs.mapM Raw.read = .ok qs ∧ qs ⊆ m.requests ∧
      (Only (b.node .ModuleItem) → qs = m.requests ∧ qs.foldl addModuleRequest [] = qs ∧
        m.exports = [] ∧ m.exportedBindings = []) := by
  cases row with
  | @declaration b raw _ _ decl _ =>
    change moduleSyntax (b.node .ImportDeclaration) = .ok m at ok
    rw [decl.syntax] at ok
    cases read : raw.read with
    | error e =>
      change request raw.src raw.attrs = .error e at read
      simp only [check,read,Bind.bind,Except.bind] at ok
      contradiction
    | ok q =>
      have step := read
      unfold Raw.read at step
      simp only [check,step,Bind.bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases ok
      refine ⟨[q],?_,List.Subset.refl _,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
      simp only [List.mapM_cons,List.mapM_nil,read]
      rfl
  | exported b | statement b =>
    refine ⟨[],rfl,List.nil_subset _,fun only => ?_⟩
    obtain ⟨_,bad⟩ := only _ (.head _)
    cases bad

/-- Side-effect-only imports still contribute to the requests. Other
module items may add requests, while an import-only module has exactly
the list obtained by retaining first occurrences. -/
def Retained (tree : Node) (rs : List Raw) (m : ModuleSyntax) :=
  ∃ qs, rs.mapM Raw.read = .ok qs ∧ qs ⊆ m.requests ∧
    (Only tree → m.requests = qs.foldl addModuleRequest [] ∧
      m.exports = [] ∧ m.exportedBindings = [])

theorem Rows.retained (rows : Rows b rs)
    (ok : moduleSyntax (b.node .ModuleItemList) = .ok m) :
    Retained (b.node .ModuleItemList) rs m := by
  induction rows generalizing m with
  | first item =>
    obtain ⟨qs,read,sub,one⟩ := item.read ok
    refine ⟨qs,read,sub,fun only => ?_⟩
    obtain ⟨eq,id,none⟩ := one (fun _ m => only _ (List.mem_append_left _ m))
    exact ⟨eq.symm.trans id.symm,none⟩
  | @more prev rs b ss _ _ prior item ih =>
    change (do return (← moduleSyntax (prev.node .ModuleItemList)).append (← moduleSyntax (b.node .ModuleItem)) : ModuleResult ModuleSyntax) = .ok m at ok
    simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rename_i left l _ right r
    obtain ⟨qs,readL,subL,old⟩ := ih l
    obtain ⟨ps,readR,subR,one⟩ := item.read r
    refine ⟨qs ++ ps,?_,?_,fun only => ?_⟩
    · simp only [List.mapM_append,readL,readR]; rfl
    · intro q mem
      exact ((prior.requests l).members (item.requests r) _).mpr
        ((List.mem_append.mp mem).imp (fun m => subL m) (fun m => subR m))
    · obtain ⟨eqL,expL,bindL⟩ := old (fun _ m => only _ (List.mem_append_left _ m))
      obtain ⟨eqR,_,expR,bindR⟩ :=
        one (fun _ m => only _ (List.mem_append_right _ (List.mem_append_left _ m)))
      simp [ModuleSyntax.append,List.foldl_append,eqL,eqR,expL,expR,bindL,bindR]

theorem Module.retained (form : Module tree rs) (ok : moduleSyntax tree = .ok m) :
    Retained tree rs m := by
  cases form with
  | empty => cases ok; exact ⟨[],rfl,List.nil_subset _,fun _ => ⟨rfl,rfl,rfl⟩⟩
  | body items =>
    obtain ⟨qs,read,sub,old⟩ := items.retained ok
    exact ⟨qs,read,sub,fun only =>
      old (fun _ m => only _ (List.mem_append_left _ (List.mem_append_left _ m)))⟩

end Ecma262.Runtime.ImportAudit
