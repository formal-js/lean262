module

public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Ending

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
open Grammar Layouts Statements

theorem importPrefix : PrefixUnique .ImportDeclaration := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq _ _
  exact (Semi.direct p rfl rfl).unique (Semi.direct q rfl rfl) eq

theorem exportPrefix (fn : PrefixUnique .HoistableDeclaration)
    (cl : PrefixUnique .ClassDeclaration) : PrefixUnique .ExportDeclaration := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq a b
  obtain ⟨_,_,rfl,x⟩ := Export.classify p
  obtain ⟨_,_,rfl,y⟩ := Export.classify q
  obtain ⟨rfl,rest⟩ := List.cons.inj eq
  exact congrArg (List.cons _) (x.unique fn cl y rest a b)

private theorem witness (p : Licensed c .ModuleItem env ts rest xs) :
    ∃ nt args params sub, itemRow (ts ++ rest) = [Atom.call nt args] ∧
      Licensed c nt params ts rest sub ∧
      (nt = .ImportDeclaration ∨ nt = .ExportDeclaration ∨ nt = .StatementListItem) := by
  obtain ⟨r,m,_,_,d,_⟩ := p
  change r ∈ rulesModuleItem at m
  simp only [rulesModuleItem,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;>
    generalize eq : ts ++ rest = input at d <;>
    cases d with
    | call mem en sub check more =>
      cases more
      cases List.append_cancel_right eq
      have lic : Licensed c _ _ _ _ _ := ⟨_,mem,en,check,sub,rfl⟩
      first
      | exact ⟨_,_,_,_,importRow lic _,lic,.inl rfl⟩
      | exact ⟨_,_,_,_,exportRow lic _,lic,.inr (.inl rfl)⟩
      | exact ⟨_,_,_,_,statementRow lic _,lic,.inr (.inr rfl)⟩

/-- The same input selects the same kind of item, even when the
candidate parses end at different list boundaries. -/
theorem modulePrefix (stmt : PrefixUnique .StatementListItem)
    (fn : PrefixUnique .HoistableDeclaration) (cl : PrefixUnique .ClassDeclaration) :
    PrefixUnique .ModuleItem := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq a b
  obtain ⟨_,_,_,_,l,x,t⟩ := witness p
  obtain ⟨_,_,_,_,r,y,_⟩ := witness q
  rw [eq,r] at l
  obtain ⟨rfl,_⟩ := Atom.call.inj (List.cons.inj l).1
  rcases t with rfl|rfl|rfl
  · exact importPrefix x y eq a b
  · exact exportPrefix fn cl x y eq a b
  · exact stmt x y eq a b

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
