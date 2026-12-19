module

public import Ecma262.Runtime.ImportAudit.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ModuleNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

inductive SourceName where
  | defaultName
  | namespaceObject
  | same
  | alias (name : Branch)

structure Spec where
  source : SourceName
  bound : Branch

def entry (q : ModuleRequest) (s : Spec) : ModuleResult ImportEntry := do
  let b := s.bound.node .ImportedBinding
  match s.source with
  | .defaultName => return ⟨q,.named moduleDefault,← importedBinding b⟩
  | .namespaceObject => return ⟨q,.namespaceObject,← importedBinding b⟩
  | .same =>
    let x ← importedBinding b
    return ⟨q,.named x,x⟩
  | .alias name => return ⟨q,.named (← exportName (name.node .ModuleExportName)),← importedBinding b⟩

/-- Syntax witnesses keep the tag of each nonterminal, so only
ImportsList can repeat and only a default binding can precede another
named or namespace import group in an ImportClause. -/
inductive Clause : NT → Branch → List Spec → Prop where
  | defaultName (ok : BindingSyntax b) :
      Clause .ImportedDefaultBinding ⟨ts,ρ,[b.node .ImportedBinding]⟩ [⟨.defaultName,b⟩]
  | namespaceObject (ok : BindingSyntax b) :
      Clause .NameSpaceImport ⟨ts,ρ,[.terminal star,.terminal word,b.node .ImportedBinding]⟩
        [⟨.namespaceObject,b⟩]
  | same (ok : BindingSyntax b) :
      Clause .ImportSpecifier ⟨ts,ρ,[b.node .ImportedBinding]⟩ [⟨.same,b⟩]
  | alias (ok : BindingSyntax b) :
      Clause .ImportSpecifier ⟨ts,ρ,[name.node .ModuleExportName,.terminal word,
        b.node .ImportedBinding]⟩ [⟨.alias name,b⟩]
  | empty : Clause .NamedImports ⟨ts,ρ,[.terminal l,.terminal u]⟩ []
  | names (list : Clause .ImportsList child xs) :
      Clause .NamedImports ⟨ts,ρ,[.terminal l,child.node .ImportsList,.terminal u]⟩ xs
  | trailing (list : Clause .ImportsList child xs) :
      Clause .NamedImports ⟨ts,ρ,[.terminal l,child.node .ImportsList,.terminal c,.terminal u]⟩ xs
  | first (one : Clause .ImportSpecifier child xs) :
      Clause .ImportsList ⟨ts,ρ,[child.node .ImportSpecifier]⟩ xs
  | more (left : Clause .ImportsList prev xs) (right : Clause .ImportSpecifier child ys) :
      Clause .ImportsList ⟨ts,ρ,[prev.node .ImportsList,.terminal c,child.node .ImportSpecifier]⟩
        (xs ++ ys)
  | single (kind : nt = NT.ImportedDefaultBinding ∨ nt = .NameSpaceImport ∨ nt = .NamedImports)
      (item : Clause nt child xs) : Clause .ImportClause ⟨ts,ρ,[child.node nt]⟩ xs
  | pair (kind : nt = NT.NameSpaceImport ∨ nt = .NamedImports)
      (left : Clause .ImportedDefaultBinding prev xs) (right : Clause nt child ys) :
      Clause .ImportClause ⟨ts,ρ,[prev.node .ImportedDefaultBinding,.terminal c,child.node nt]⟩
        (xs ++ ys)

variable {q : ModuleRequest} {b : Branch} {xs : List Spec} {es : List ImportEntry}
  {nt : NT}

theorem Clause.entries (shape : Clause nt b xs) (q : ModuleRequest) :
    importEntriesForModule (b.node nt) q = xs.mapM (entry q) := by
  induction shape with
  | defaultName | namespaceObject | same | alias =>
    simp only [List.mapM_cons,List.mapM_nil,entry,bind_assoc,pure_bind]; rfl
  | empty => rfl
  | names _ ih | trailing _ ih | first _ ih | single _ _ ih => exact ih
  | @more prev xs child ys _ _ _ _ _ lh rh =>
    rw [List.mapM_append,← lh,← rh]; rfl
  | @pair nt prev xs child ys _ _ _ _ _ _ lh rh =>
    rw [List.mapM_append,← lh,← rh]; rfl

private theorem single_entry (ok : Consistent b)
    (decoded : [Spec.mk source b].mapM (entry q) = .ok es) :
    boundNames (b.node .ImportedBinding) = .ok (importedLocalNames es) := by
  cases source <;> simp only [List.mapM_cons,List.mapM_nil,entry,bind_assoc,pure_bind] at decoded
  all_goals simp only [Bind.bind,pure,
    Except.bind,Except.pure] at decoded
  all_goals
    repeat' split at decoded
    all_goals first | contradiction | cases decoded; exact ok _ (by assumption)

private theorem join {left right : Node}
    (lh : ∀ {es}, xs.mapM (entry q) = .ok es → boundNames left = .ok (importedLocalNames es))
    (rh : ∀ {es}, ys.mapM (entry q) = .ok es → boundNames right = .ok (importedLocalNames es))
    (decoded : (xs ++ ys).mapM (entry q) = .ok es) :
    (do return (← boundNames left) ++ (← boundNames right) : ModuleResult (List JSString)) =
      .ok (importedLocalNames es) := by
  simp only [List.mapM_append,Bind.bind,pure,Except.bind,Except.pure] at decoded
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  cases decoded
  rw [lh (by assumption),rh (by assumption)]
  simp only [importedLocalNames,List.map_append]; rfl

theorem Clause.bound (shape : Clause nt b xs) (decoded : xs.mapM (entry q) = .ok es) :
    boundNames (b.node nt) = .ok (importedLocalNames es) := by
  induction shape generalizing es with
  | defaultName ok | namespaceObject ok | same ok | alias ok => exact single_entry ok.consistent decoded
  | empty => cases decoded; rfl
  | names _ ih | trailing _ ih | first _ ih => exact ih decoded
  | single kind _ ih =>
    rcases kind with rfl|rfl|rfl <;> exact ih decoded
  | more _ _ lh rh => exact join lh rh decoded
  | pair kind _ _ lh rh =>
    rcases kind with rfl|rfl <;> exact join lh rh decoded

end Ecma262.Runtime.ImportAudit
